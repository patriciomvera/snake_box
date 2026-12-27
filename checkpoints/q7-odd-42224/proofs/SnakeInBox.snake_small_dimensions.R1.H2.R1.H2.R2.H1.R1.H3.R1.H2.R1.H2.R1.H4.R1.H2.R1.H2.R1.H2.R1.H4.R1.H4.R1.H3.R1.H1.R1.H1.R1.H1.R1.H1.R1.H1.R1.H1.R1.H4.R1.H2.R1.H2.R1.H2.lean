import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116559775957036) (lf 155653) (lf 155653)) (lf 25841275035683) (lf 12544200349672429617172) (lf 909407)) (node (node (lf 1302663) (lf 16912449603) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 9298167940976408625308) (lf 3195179)) (node (lf 100615985504407) (lf 12550840493) (lf 108203214782563847118569510) (lf 3391845)) (node (lf 53330676293649) (lf 12101532535098593296452) (lf 7449960551) (lf 15033491552))) (node (node (node (lf 1409392645) (lf 126455917625396) (lf 1409392645) (lf 1409392645)) (lf 100617059360931) (lf 5973385241) (lf 3326211)) (node (node (lf 7674638256168252833928) (lf 126458065109076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362477609) (lf 141302345490653) (lf 3359035)) (node (lf 720660063086346376) (lf 1135009372759752860) (lf 7047258153) (lf 3408241)) (node (lf 8264866511433774596240) (lf 1925315) (lf 974947) (lf 10201096216))) (node (node (node (lf 188423) (lf 12482797626) (lf 188423) (lf 188423)) (lf 97318121824393) (lf 53332555817045) (lf 3227927)) (node (lf 29139004497941) (lf 12148170915) (lf 15504023779) (lf 3424585)) (node (lf 15944730714125) (lf 17248559281) (lf 15906726059) (lf 3473789)) (node (lf 55528894275619) (lf 909391) (lf 7986798647) (lf 10469531676))) (node (node (node (lf 92919001325701) (lf 125357211287616) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064422562) (lf 123709890978005) (lf 3522845)) (node (lf 117108525703317) (lf 1499191) (lf 130307497681061) (lf 3539285)) (node (lf 10671579287) (lf 6778560517) (lf 68726792429645) (lf 11543085063)) (node (lf 99517413531813) (lf 6107603027) (lf 208915598770268) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 16644407340) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 120960574963908) (lf 141304224555201)) (node (node (lf 1187857) (lf 15033172047) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 12913153249393756454942) (lf 3375413)) (node (lf 12282159251) (lf 16980074669) (lf 1071984270166999206) (lf 3539301)) (node (lf 87046201075363972919787536) (lf 12101532535098593280008) (lf 909359) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 6241869907) (lf 3482023)) (node (node (lf 5570207763) (lf 126458870415456) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 1153045214564942032) (lf 3408193)) (node (lf 87971199107208) (lf 532535) (lf 128108608659625) (lf 3506545)) (node (lf 2617548835) (lf 7315497029) (lf 811059) (lf 116558433779736))) (node (node (node (lf 1237127) (lf 116560715481146) (lf 1237127) (lf 1237127)) (lf 1044928033423917192) (lf 51133398294557) (lf 3408153)) (node (lf 46732801155093) (lf 12282388627) (lf 15504007331) (lf 3195211)) (node (lf 10478164980977407000588) (lf 581699) (lf 7315742821) (lf 3383707)) (node (lf 55528894308389) (lf 1958095) (lf 2040040) (lf 116558702215196))) (node (node (node (lf 1155085) (lf 1695811) (lf 1155085) (lf 1155085)) (lf 11068262641749675245580) (lf 121510733455517) (lf 3326241)) (node (lf 117108525670533) (lf 12282380454) (lf 128108474179749) (lf 3277151)) (node (lf 18144022470681) (lf 125907840311429) (lf 139104127639781) (lf 12214919222)) (node (lf 125906229469349) (lf 14698586323) (lf 141304224768221) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 120960574849172) (lf 141304157438144)) (node (node (lf 3288473609) (lf 15435874383) (lf 3288473609) (lf 3288473609)) (lf 4362477615) (lf 1843297) (lf 3506485)) (node (lf 48930482233353) (lf 16980123829) (lf 1908841) (lf 3457383)) (node (lf 123708011454623) (lf 876623) (lf 7449976913) (lf 16912539772))) (node (node (node (lf 11074084997) (lf 13893025846) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 14967087323) (lf 3178765)) (node (node (lf 12013723795) (lf 16644866148) (lf 12013723795) (lf 12013723795)) (lf 3691421747) (lf 1153045214430625952) (lf 3522881)) (node (lf 50031738724379) (lf 483375) (lf 128108541542568) (lf 3252619)) (node (lf 15235113123) (lf 14832738501) (lf 2056403) (lf 16644243480))) (node (node (node (lf 1677795333) (lf 16644522042) (lf 1677795333) (lf 1677795333)) (lf 32438613270563) (lf 53332555767837) (lf 3522841)) (node (lf 83418980732527781374738436) (lf 169328347856932) (lf 57731139018789) (lf 3342667)) (node (lf 2214846487) (lf 1630403) (lf 59930565189677) (lf 3506559)) (node (lf 55528894275589) (lf 5436448785) (lf 16980598971) (lf 16644276252))) (node (node (node (lf 95118293049477) (lf 15033172035) (lf 95118293049477) (lf 95118293049477)) (lf 15906218155) (lf 139103322218701) (lf 3211559)) (node (lf 7822122132367603810436) (lf 100617260679318) (lf 1062975421309026468) (lf 3408225)) (node (lf 35736342732825) (lf 1026932878448541828) (lf 139104127590573) (lf 12886007872)) (node (lf 125905692565637) (lf 14698569875) (lf 16980599005) (lf 138549740404776)))) (node (node (node (node (lf 873787397950718084) (lf 13893009460) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774371) (lf 14899789974) (lf 3227907)) (node (node (lf 9731940489) (lf 16912449615) (lf 9731940489) (lf 9731940489)) (lf 35737416605713) (lf 12986944728738600517664) (lf 3424567)) (node (lf 10330573011789929414664) (lf 12148121757) (lf 860263) (lf 3391851)) (node (lf 106113677861009) (lf 1925325) (lf 1657385143260479536) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 126456051843126) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929608) (lf 16846151899) (lf 3260687)) (node (node (lf 46730922074131) (lf 16913465468) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 6778806307) (lf 3227975)) (node (lf 102815008792731) (lf 11732417493144888000542) (lf 13355938164705535475754) (lf 3375485)) (node (lf 29139809902627) (lf 1695823) (lf 1728691) (lf 98966515908636))) (node (node (node (lf 2751602697) (lf 12885549120) (lf 2751602697) (lf 2751602697)) (lf 102815948431523) (lf 68725718556749) (lf 3375389)) (node (lf 117108525670547) (lf 169328347742228) (lf 13134550210374361710628) (lf 3391829)) (node (lf 6375596055) (lf 5704884293) (lf 7315693613) (lf 10469212167)) (node (lf 125905424130211) (lf 6510223377) (lf 2072701) (lf 100066832859176))) (node (node (node (lf 647215) (lf 15435874371) (lf 647215) (lf 647215)) (lf 7449485359) (lf 121510330736797) (lf 3424553)) (node (lf 30238650343447) (lf 12953542837) (lf 61029808136231) (lf 3514795)) (node (lf 53330676293661) (lf 5436399685) (lf 1067481769849749676) (lf 1695879)) (node (lf 8412490009117514285188) (lf 12544200349672429731908) (lf 16980484317) (lf 105564659515436))))) (node (node (node (node (node (lf 286739) (lf 123156845821996) (lf 286739) (lf 286739)) (lf 30239321546787) (lf 121510330785989) (lf 210014640652382)) (node (node (lf 1433759) (lf 16913031292) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 1826911) (lf 3457325)) (node (lf 10671562903) (lf 12550840477) (lf 128108608643271) (lf 3424613)) (node (lf 87045020344130017658339344) (lf 12101532530699875680264) (lf 909419) (lf 15301640199))) (node (node (node (lf 2483134469) (lf 16644472884) (lf 2483134469) (lf 2483134469)) (lf 127005875298467) (lf 6510288921) (lf 3350935)) (node (node (lf 1204243) (lf 16644735060) (lf 1204243) (lf 1204243)) (lf 3288670225) (lf 123710025212065) (lf 3277119)) (node (lf 720660063086346376) (lf 1135012671294636188) (lf 7047258153) (lf 3441009)) (node (lf 8265006124671624773784) (lf 1925339) (lf 974931) (lf 13087473688))) (node (node (node (lf 319495) (lf 13087752250) (lf 319495) (lf 319495)) (lf 128104447402121) (lf 68725987057755) (lf 3277079)) (node (lf 46731190542357) (lf 12148170899) (lf 15772459235) (lf 3457353)) (node (lf 10477894764999764770828) (lf 17248559265) (lf 16846250155) (lf 3506557)) (node (lf 29140078370853) (lf 1712335) (lf 17181909224) (lf 13087506460))) (node (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 139103322218715) (lf 3178785)) (node (lf 99516071190661) (lf 3691307031) (lf 125909316706469) (lf 3359067)) (node (lf 14966579355) (lf 55531042086981) (lf 68726792429613) (lf 12080021511)) (node (lf 95119098552453) (lf 5704933395) (lf 208915598770268) (lf 11274936360)))) (node (node (node (node (lf 1335429) (lf 138550008840236) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 120960574963860) (lf 141303956119745)) (node (node (lf 2214731789) (lf 15034081376) (lf 2214731789) (lf 2214731789)) (lf 35737416622125) (lf 15101321435) (lf 3391797)) (node (lf 12282224791) (lf 16980074653) (lf 1044962122311188646) (lf 3359079)) (node (lf 123705863954589) (lf 647245) (lf 7449960551) (lf 2031623))) (node (node (node (lf 78582687194285503361908741) (lf 12214362166) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486322024707295297670) (lf 6376087635) (lf 3490053)) (node (node (lf 10134659219) (lf 16644833376) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 1013431976714698912) (lf 3440961)) (node (lf 87971199090824) (lf 532527) (lf 136904835915945) (lf 3539313)) (node (lf 87650737709102135901454371) (lf 5167947789) (lf 679987) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 123157785346106) (lf 1368199) (lf 1368199)) (lf 1044931881915957384) (lf 68725718605853) (lf 3424537)) (node (lf 29139004465157) (lf 12550824099) (lf 15772442787) (lf 3244363)) (node (lf 10478164982626875768844) (lf 680003) (lf 8389501035) (lf 3408255)) (node (lf 55528088969221) (lf 1712209) (lf 17181909224) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 1695939) (lf 24740957921293) (lf 24740957921293)) (lf 11068532859376786292772) (lf 123709890928845) (lf 3359011)) (node (lf 117110136348821) (lf 12282380438) (lf 1062977070778040516) (lf 3318163)) (node (lf 35736342749213) (lf 125908377182341) (lf 130307900350637) (lf 12482723847)) (node (lf 125905424130181) (lf 14295916691) (lf 17249050875) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 14899888326) (lf 141303889002688)) (node (node (lf 5435957257) (lf 15436734566) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 53332690051105) (lf 3522869)) (node (lf 10330320810210796666888) (lf 12953428125) (lf 7047274597) (lf 3506535)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 7449976881) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 14832853203) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 1859683) (lf 3547567)) (node (lf 10404224882845128286226) (lf 483359) (lf 136355080093864) (lf 3449251)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 2056371) (lf 138548666662936))) (node (node (node (lf 2751537157) (lf 138550948364346) (lf 2751537157) (lf 2751537157)) (lf 58827831877675) (lf 68725987057741) (lf 3195163)) (node (lf 86321931657363) (lf 169328347856916) (lf 59930162274341) (lf 3227987)) (node (lf 270367) (lf 1728707) (lf 68726792478765) (lf 3539327)) (node (lf 88255274378863047984037892) (lf 794705) (lf 16846250171) (lf 138548935098396))) (node (node (node (lf 918820095555379332) (lf 15033983072) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707655931444491223180) (lf 123709890863261) (lf 3227943)) (node (lf 7822230220957683957892) (lf 1531963) (lf 1062977070777794724) (lf 3440993)) (node (lf 53328528777241) (lf 1630279) (lf 130307497500845) (lf 1597447)) (node (lf 125906229436549) (lf 1744981) (lf 141304224653533) (lf 98967589650476)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 122059885166742) (lf 3252619)) (node (node (lf 10805715081) (lf 16913129596) (lf 10805715081) (lf 10805715081)) (lf 4362477613) (lf 12986944728738600452128) (lf 3473719)) (node (lf 10330573015638421454856) (lf 16980025517) (lf 7047274537) (lf 3457387)) (node (lf 123705863905425) (lf 1794255) (lf 1657385143260282928) (lf 100065759117336))) (node (node (node (lf 13221798021) (lf 16644489270) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 14967070875) (lf 3326223)) (node (lf 29139004465171) (lf 3959840803) (lf 7181492323) (lf 3342663)) (node (lf 837756402579759250) (lf 1581121) (lf 16040960235) (lf 3391869)) (node (lf 55528088969251) (lf 663631) (lf 137454121795762) (lf 100066027552796))) (node (node (node (lf 2751668233) (lf 13893107776) (lf 2751668233) (lf 2751668233)) (lf 129204227498147) (lf 68725718556701) (lf 3391773)) (node (lf 117110136283283) (lf 12148170917) (lf 13134568226422339960868) (lf 3424597)) (node (lf 778271) (lf 6778626117) (lf 8389501005) (lf 10470088732)) (node (lf 99517413499043) (lf 123709085556881) (lf 208915598770268) (lf 102265856147496))) (node (node (node (lf 9961593105864873607174) (lf 15436636262) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 385063) (lf 139103053717661) (lf 3457321)) (node (lf 10256632915856606773254) (lf 12953542829) (lf 108203214782563847118798918) (lf 3539297)) (node (lf 35736342700049) (lf 5436399625) (lf 1135037413930401964) (lf 14227767303)) (node (lf 8412526037914533249156) (lf 12544200349672429731860) (lf 1153060609606910172) (lf 11543273516))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125355869110316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 117112149942421) (lf 141304224751841)) (node (node (lf 1695919) (lf 14227767375) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 6510338139) (lf 3522861)) (node (lf 12282175639) (lf 16980074677) (lf 128108608413863) (lf 3457381)) (node (lf 87046200935750735069642768) (lf 12101532535097922191368) (lf 909415) (lf 15301927012))) (node (node (node (lf 4630618117) (lf 138550545711156) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 1794139) (lf 3416479)) (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (lf 4362477585) (lf 141302345490593) (lf 3350935)) (node (lf 87971199107220) (lf 4362559543) (lf 860201) (lf 3457393)) (node (lf 8265006124671490523280) (lf 1053962173398220994) (lf 974899) (lf 10201194520))) (node (node (node (lf 581639) (lf 12482895930) (lf 581639) (lf 581639)) (lf 792726454291169416) (lf 53332555816989) (lf 3326231)) (node (lf 29138736029701) (lf 12550856883) (lf 15369789603) (lf 3490121)) (node (lf 85837127537679366701088780) (lf 140750441808032) (lf 9224444023324234498218) (lf 3539325)) (node (lf 55528357437477) (lf 1695943) (lf 17181909224) (lf 10469629980))) (node (node (node (lf 684626317392527492) (lf 16644571200) (lf 684626317392527492) (lf 684626317392527492)) (lf 24741897609229) (lf 123709890977949) (lf 3211553)) (node (lf 117108257235077) (lf 11437512780695877238806) (lf 130307766132933) (lf 3277149)) (node (lf 14966579351) (lf 97926681115943859833552900) (lf 59930162339885) (lf 12080701492)) (node (lf 125905692598437) (lf 12470404363979179180050) (lf 208915598770268) (lf 13892911144)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 117112082825364) (lf 141304157634784)) (node (node (lf 5435957261) (lf 15301640271) (lf 5435957261) (lf 5435957261)) (lf 3288719405) (lf 15101321375) (lf 3424565)) (node (lf 6715326495144419672198) (lf 12953493677) (lf 1071984270166769830) (lf 3408231)) (node (lf 106113677910169) (lf 745549) (lf 131407344681134) (lf 2031751))) (node (node (node (lf 9463472261) (lf 13087719478) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 6376087579) (lf 3514795)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 106114751733905) (lf 1153045214564941984) (lf 3473729)) (node (lf 32437673631771) (lf 532511) (lf 136904835899561) (lf 3359091)) (node (lf 11208532131) (lf 7315628109) (lf 1666396739890462770) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 125356808634426) (lf 1630343) (lf 1630343)) (lf 1044931881915941000) (lf 53332555767885) (lf 3473689)) (node (lf 46732801187861) (lf 12550824083) (lf 1876069) (lf 3260747)) (node (lf 10805813397) (lf 811075) (lf 7315742765) (lf 3441023)) (node (lf 29140078338053) (lf 663629) (lf 16980599019) (lf 125354795368476))) (node (node (node (lf 42334217805837) (lf 14227767363) (lf 42334217805837) (lf 42334217805837)) (lf 11068532857727317475340) (lf 139103322218709) (lf 3457315)) (node (lf 117110136283269) (lf 100617260679318) (lf 1062977070778040484) (lf 3342687)) (node (lf 35736342749209) (lf 1026937276964839618) (lf 139104127639725) (lf 12483354682)) (node (lf 99517413499013) (lf 1794259) (lf 139105067180253) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 96218610196643) (lf 14899888278) (lf 3162371)) (node (node (lf 5436088337) (lf 2031695) (lf 5436088337) (lf 5436088337)) (lf 26941055115281) (lf 53332689952801) (lf 3359031)) (node (lf 84628054144109948558278664) (lf 16980123821) (lf 7047274597) (lf 3539303)) (node (lf 123705863938201) (lf 1695949) (lf 7315529777) (lf 92369177608216))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 89464347790445215167578120) (lf 16846135515) (lf 3211535)) (node (node (lf 1220629) (lf 16644882534) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 6913040483) (lf 3227973)) (node (lf 10404368998033204142098) (lf 450607) (lf 1925227) (lf 3187075)) (node (lf 1351717) (lf 13758931085) (lf 1859795) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 58827831861283) (lf 53332555702301) (lf 3244315)) (node (lf 99516071190675) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3342675)) (node (lf 253979) (lf 1859779) (lf 8389501029) (lf 10200743943)) (node (lf 95119098552483) (lf 6510223377) (lf 16846119099) (lf 94569274638376))) (node (node (node (lf 647185) (lf 15301640259) (lf 647185) (lf 647185)) (lf 3288719399) (lf 139103322218653) (lf 3375401)) (node (lf 1237015) (lf 1414162721943142426) (lf 1892455) (lf 3473761)) (node (lf 35736342732817) (lf 12027736546106338197510) (lf 139104127393965) (lf 1597575)) (node (lf 6641602578041397330052) (lf 46734814781461) (lf 17249050861) (lf 100067101294636)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 6510288981) (lf 3260675)) (node (node (lf 11879456905) (lf 123159530176596) (lf 11879456905) (lf 11879456905)) (lf 3288702993) (lf 12986944728738332016672) (lf 3506487)) (node (lf 10330573015638421438472) (lf 16980025501) (lf 7047274537) (lf 3285391)) (node (lf 123708011454617) (lf 1925327) (lf 1657385142991847472) (lf 102264782405656))) (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 92919941079177) (lf 9224371956933029675162) (lf 3178773)) (node (lf 46731190509587) (lf 12282405043) (lf 6913024035) (lf 3375433)) (node (lf 981886983952621714) (lf 4362477601) (lf 15906726115) (lf 3416479)) (node (lf 29140078338083) (lf 647239) (lf 974951) (lf 102265050841116))) (node (node (node (lf 84122371432581) (lf 116561118134336) (lf 84122371432581) (lf 84122371432581)) (lf 837765199746654370) (lf 68725718491165) (lf 3473693)) (node (lf 86321931657349) (lf 12148056213) (lf 130307766132963) (lf 3473749)) (node (lf 10805829783) (lf 6778691653) (lf 8389500973) (lf 11274616839)) (node (lf 125905692565667) (lf 114912791199888) (lf 25502392428) (lf 105564391079976))) (node (node (node (lf 1302673) (lf 2031683) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 9298167940976811344028) (lf 3506473)) (node (lf 100615582834835) (lf 12953542813) (lf 108203214782563847118798886) (lf 3309923)) (node (lf 53328528744465) (lf 5436383241) (lf 1135037413527748780) (lf 14228185172)) (node (lf 8412526040113757855876) (lf 12544182333624451366932) (lf 974959) (lf 11543371820))))) (node (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 121510330671253) (lf 141304224751809)) (node (node (lf 927837191354318982) (lf 14228774996) (lf 927837191354318982) (lf 927837191354318982)) (lf 1071953480082866342) (lf 6510338079) (lf 3178801)) (node (lf 100615985488019) (lf 12550774941) (lf 1071984270166999238) (lf 3506533)) (node (lf 87046201075363972919820304) (lf 12101532535098593296392) (lf 7449927727) (lf 15435874311))) (node (node (node (lf 2483200005) (lf 102266795671606) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 6376104027) (lf 3449251)) (node (node (lf 3422724115) (lf 125359358771296) (lf 3422724115) (lf 3422724115)) (lf 91880723694654925561987088) (lf 141302345474209) (lf 3375425)) (node (lf 84122707067016) (lf 532539) (lf 136904835916005) (lf 3482023)) (node (lf 1335331) (lf 7315529805) (lf 811091) (lf 13892780056))) (node (node (node (lf 1122439) (lf 13893058618) (lf 1122439) (lf 1122439)) (lf 1044931881915957412) (lf 68725718605909) (lf 3375385)) (node (lf 46730922074117) (lf 12282388643) (lf 15772475619) (lf 3539273)) (node (lf 10478164982626875818004) (lf 565315) (lf 1941613) (lf 3359103)) (node (lf 29139809902597) (lf 1827023) (lf 2097401) (lf 13892812828))) (node (node (node (lf 756683911430455428) (lf 138551351017536) (lf 756683911430455428) (lf 756683911430455428)) (lf 26941055082509) (lf 139103053766869) (lf 3277089)) (node (lf 117110136316053) (lf 100617327796375) (lf 130307766132901) (lf 3211615)) (node (lf 1318945) (lf 125908377247941) (lf 68726792233005) (lf 12214255623)) (node (lf 99517145063557) (lf 1745107) (lf 141304224768237) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 102266661453876) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 990909030104334484) (lf 141304157634752)) (node (node (lf 2214731785) (lf 15302516836) (lf 2214731785) (lf 2214731785)) (lf 3288719401) (lf 1008928926708908190) (lf 3473717)) (node (lf 1253401) (lf 12953493661) (lf 1071983720075411622) (lf 3424615)) (node (lf 123705863954585) (lf 745551) (lf 131407076245678) (lf 16912449543))) (node (node (node (lf 10000343173) (lf 12214460470) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 12765570287955625000986) (lf 3547567)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 1153045214564843680) (lf 3506497)) (node (lf 32437539397651) (lf 483383) (lf 136355080093924) (lf 3424627)) (node (lf 11476983971) (lf 14027432133) (lf 2056419) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 126456320278586) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 68725987057749) (lf 3490073)) (node (lf 46732801122309) (lf 1482805) (lf 55531981545509) (lf 3293515)) (node (lf 8117288054694580748428) (lf 1614019) (lf 68726792478821) (lf 3473791)) (node (lf 55528894341157) (lf 6510223437) (lf 16980599003) (lf 126454307012636))) (node (node (node (lf 9887797112474236461060) (lf 14228676692) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786243596) (lf 123709890928797) (lf 3178789)) (node (lf 6641530511650192507012) (lf 12282282134) (lf 1044961022799544484) (lf 3375457)) (node (lf 53328528793625) (lf 954875284410613892) (lf 139104127590605) (lf 12885426183)) (node (lf 125906229502117) (lf 1728659) (lf 16980599021) (lf 16644374568)))) (node (node (node (node (lf 1597603) (lf 12080242740) (lf 1597603) (lf 1597603)) (lf 100616656707747) (lf 14094483606) (lf 3195139)) (node (node (lf 5436219409) (lf 2031823) (lf 5436219409) (lf 5436219409)) (lf 3288703017) (lf 12986944728738600517712) (lf 3408183)) (node (lf 10330573015638421454868) (lf 16980123805) (lf 57731273498665) (lf 3359083)) (node (lf 123705863938193) (lf 1794253) (lf 1657385143260479568) (lf 94568200896536))) (node (node (node (lf 11074183301) (lf 125356540198966) (lf 11074183301) (lf 11074183301)) (lf 10920940888539839889416) (lf 14967070931) (lf 3244303)) (node (node (lf 29138736029715) (lf 138553901154406) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 7181475939) (lf 3211591)) (node (lf 10404369013426501148690) (lf 450591) (lf 7449976939) (lf 3219847)) (node (lf 24741763391523) (lf 15906611405) (lf 1859763) (lf 94568469331996))) (node (node (node (lf 1677860873) (lf 13087801408) (lf 1677860873) (lf 1677860873)) (lf 10994520702001000833058) (lf 68725987057693) (lf 3277083)) (node (lf 117108257235091) (lf 1387137825643986964) (lf 13134568226422340206628) (lf 3375445)) (node (lf 253975) (lf 1613893) (lf 7315693645) (lf 10201653272)) (node (lf 99517145063587) (lf 663569) (lf 1135045110511911098) (lf 98967321215016))) (node (node (node (lf 647199) (lf 15302418532) (lf 647199) (lf 647199)) (lf 401455) (lf 139103053717709) (lf 3408169)) (node (lf 30238247673875) (lf 1126002723126591642) (lf 61029808365639) (lf 3490145)) (node (lf 53328528777233) (lf 1035941177349128326) (lf 1135037413930598572) (lf 1695751)) (node (lf 8412526040113757855906) (lf 51132995510293) (lf 17249050845) (lf 102266124582956)))) (node (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 53332287332377) (lf 3285391)) (node (node (lf 14026940553) (lf 125358553464916) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 12986944727638820388896) (lf 3522871)) (node (lf 88520954929289) (lf 16979959965) (lf 860261) (lf 3375473)) (node (lf 123708011454609) (lf 1794243) (lf 1657384043480219696) (lf 105563317338136))) (node (node (node (lf 73735) (lf 105565599039546) (lf 73735) (lf 73735)) (lf 128104447402149) (lf 1810525) (lf 3211543)) (node (lf 46732801122323) (lf 12550840499) (lf 106993846205060452603936802) (lf 3408201)) (node (lf 1286173) (lf 175926222913568) (lf 16846266603) (lf 3441021)) (node (lf 55528357404707) (lf 778319) (lf 974903) (lf 105563585773596))) (node (node (node (lf 92918464454789) (lf 123158187999296) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064430763) (lf 105180088500219139439820828) (lf 3490077)) (node (lf 99516339658901) (lf 99517749035156) (lf 128108474425541) (lf 3490133)) (node (lf 14966595743) (lf 5704818693) (lf 7315497005) (lf 11275395112)) (node (lf 125906229436579) (lf 1728595) (lf 25502392412) (lf 11274838056))) (node (node (node (lf 1433745) (lf 2031811) (lf 1433745) (lf 1433745)) (lf 909359) (lf 9298167940976811278492) (lf 3522857)) (node (lf 10268893331) (lf 16980123835) (lf 108203214755541699262988326) (lf 3375461)) (node (lf 53330676293657) (lf 5973352457) (lf 1957999) (lf 15033171975)) (node (lf 1368103) (lf 12544200348022960848916) (lf 974943) (lf 13892943916))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186600286190ca929a63018a678906104a532c10b05d527f64fe82d294c7177c530c8d905b1297e4fc85de94bb041420c4a5b8f2a07243d64a5986ba1352523ca4707f1198e331807a94af01ec0c186638c661cd43314a5583ca13ca529c0cd0d1929461058a4f8b0a1402526c0f5024918e638e86389497072440248ff8e9223fa524c67b0465291e2d383f509b1291607f8414948700cc2774a4187920f142864a3f820a049251ec21b05d128ee0c9819d08f910ce2198431082528e607a82ee946f073c0e187ea91c30ac44704943855a250a51ac3d30b3d1206260850688fb12041cb847c946716942d188ec8d1b0b4c0d2c68d034a177a518c0f50906105212cc259036528be15982d6945b1cd430a80048d6b1cc435a4a2181822882515c41708320fb42474a2991a21ce2513c8d10ce923b616988ed07f528961f3840e9447115c2ef46d18da20e4a510c2d30d16044a50fc41f0192286250ec1c90a4208ea50dc11b13620cfa50cc11d0d160b4a50bc2b105c928561ea8386942728144be85de94230b7c507c5b908192836379849e941716a42f18a098e0a135a503c4bb097a22fa502c44f07f5280e15882d081f303e407b88ca940307244b749d386ba274a4ffc2d513fb16ac1fd494783fa19ee4a3867a93f7178c4fcc97d07f527de2ee89f5922a167a153c52d09dd065e153819700f527ce38284d493e305cc24f49578bb61c164ab87048c97192c39986f313df108c4ef49c18c16171a4a4c4231381193e4a4864e93db15542ee46518e66192a317c62f0ca118d631a807a93d71a1c35f49e9896a13ea4f3c5b109620ebc20446298c5219ea4f2c21f05d1278e2d980ab05d52336466823a8cf31ccc33c49e181862702466c8cd0cf1277e1e9849e93bb0dcc28549db82120bb2365c6cb072524de49b89c693b305fc150805b0476275e08e88ef8cf61c9c32646d991de1b624eac7010ced274e25a84d493a3041420b49cf86ba147c26d49cd83fe08ca4dac41f02fe045a057c0af1369272e0668451138d272626c85a707f9271e20e835d080127060b989c0938b0d5c20049c38842270602d811c937f041417549bd8a5213b24ddc0c907f9047e08f8244937315bc27649b7842e0ba2372c36709e11b36372861f8726187c3664261850606bc13049b582c204f24d9c6f90c9d26c6466864a8c4f1a3431389af8e7e178a0cdc99f03d6066a4d6c2bd05d9066e12484ed09de0ecc019836e831f063c0cd49ab8a4a0f4c1c349a9820a0bb24d3c529048d2696105851d046d268e0bf891f0bb907f606482d883ef07dc00581fc8c7b14b40f5824881a3001406886150e6a18f24d0c3670811267e0f5836b09dd267624583ed0825266e080808693330fa4204499781ca10324cac21f0a11264e15982d093231cdc30b498f87b2167a4c6c2b305ae262e46c85dc834b1ccc39f41a3834601f40d2498982c610ec2474987870a024c1c049858192108416985ab07f9260e26c8981918e0b424bfc823039222c24bec73f0db71ccc36d4977855625da4bdc3e1088e0ffa364c5850b2d197e36483928c5b18b432f497983d20b7a4bbc1d5048925d6070897388f625c61f3840a92df0ac416b496d8e8e1ce2495c44f093d1c2e495870a92d712d44a7496991da0ff24b3c935067d25962c284fc92c71304275465b8e7a196a4b0c33f126a0b624afc3b3076217ea4aec5630bb9256e2ea82f692b315744a2c26f128a17724abc7270e81255634982d492a71c14314868f05ad254616a894f918e13624a6c7050e4e1b724a5c21b05dd252637c8742928f18a434746618c5e19824a2c7410d071c9c34149438552021a4a0c59f09b624fe39087018e7a1c0249ec3e9081524ee22b814a926716d42628933081924e625a88628ca71cdc3294937893e246648c86d8926b1a1c35446818e6e1a02312c7010c4a1c842cf486f90de00622e5c6070b9524ce06b80188e071ccc381484390861db400c4931902220943038822925f180c3a386ee925b132c2dd492b8e921c7a34ac6950e92191a494c07b072618d439b86c8924f0d5c206492588de102a491c46d0815248629385c4923f235419f46f78df21bda48ec4e90819246e24c873b8e76246639e86f0922f0f9c20b491591a61c82489c6ad122318a439288fa921f1664486c60312171d1c38f470f8e661c3a34fc62f0d3d242629684ec920f0dac27849058a2217223a3c7490e8d240e15e82ea920317442dd48ff8e1613f247ec4c10a52142247dc5850b3123e60b8833e91ef120c30146998e661a6247ac3e90b7523ce16986938c5e1a4a478c3e708251a2e34588ef8e7a1922396c5ad0bbe1cb43a4873891db1b7c34848eb81ae0fac20548e988b6177a0cdc19b010d239e39685ac91cb06d427648e38b8213f42d482e48c771aec311c07b0c4618ea470c1c305a1237e0e782d091bb0d5c1fe48db83920b4246cc8bb0e7d1b7e31686de91af0acc16948d58d52234e39e873a87e30fc42dd48d18e921c2a467c7490d29233639986aa9197001403d86170e6e18d230dc0050c33186c30c48c989ae231e34788c58e4e1c12461c2b105a51ac631786b091831cf436c48bf800a0e4c30c87310d9522f623685fa9177189c34646878e7a1a2a0cbc6330e6a1a1a0c5c1970316021a1d0c3a100310836106858709f9) (q (ReplayFast.packedGroup 6 0x8e408c81ff1471271615986070192271450fc86103920b54347862900b628724e2c2b3105a107c06489c500b6287a3e1c82d083e181c18f87c30f7d2716159882d0c0e0b4c347849510c614941e98a96892b1a3c36786890e8e146c2c285bd0b3a125430147258c0a0c9c425817f054203244e28ac10e4a2132564c6c30d1d2b062888527109e21ee2c2887a938b0324150817f158e107c560884d0ae20c7c4b0833f0f7a06d4354845109e623044e24ac78fee2b160e1896095870cac196861c95830324392c1c90e49275e4eb8a1c957f12d428b84d6957b1c0435f4aa99552171a55dc17f067d2ae62b78569150720645414ab7838a135a55ac2bd047608e40da81ff05be0bb405a80f502312ace06189c2956305fc0b887ca90e721cc19f4aad9062005c00680150e212aa64d28aa90c0e1814556487b87a6167439587230e5218bc43d4aad907e212c43fc17f054221fc19f4aa9934a0c9c4988aa915592abe085848f08252ab630388630b0a146c416841f07a60c6c18e87f90f7e0a5c0b98451153b2a742ce4aab857a077c0f98a710df92aa65548607036a0c6c2fa87f9154a07144304aa9905a181c2928aa710c20d744a0831b0ff12a9e29385c8954b130429384ec8b1b141c28582850b192a8e05f80cf117d250614b855907a62502550c35d09b126964d285c6953f1c0439088fa953b1ca437b849e934b26943ce4a9b8d9e0f4c2ce4a998b06197a54bc4c10cda1b3c2cf859d0a8e15fc2758507152b0d5c1b98380934b181c193879e85c70b8c1978852840f032416a868f0c52016c4d280c905aa1a4434789b30d8a18a420f8a8b00b614944e18237135605bc103863a9527148c1ae89c89197030c18787d290d7030c3e942e386520cbc41f88490f3a0c5443587f7056203240e182d50d221a3c4d98629062a1fdc14b82e308422a4a171c2e311952a4e02d811890af003442b4a91862e1f42547c31510112a36242848712512a2e02a817d02392a2602d8525047506ae12884bd03550a5614a806b04dd2a1e1f183fa950b0b544f583889507005c00a800d0df12a0600b8015001a1bf253fc9d90239293606482d2945b0714506c559139d2786248861093b319b432648cb80b608c2441c0f5083521fe35586af02fe194443dc6c10dee107c02d852507a6270c1c483f7093d1e8e0b98451083e1e8c4f0487780b626aa371c017002a1b8a439c6ab0ca2270a437c05b084626aa337c0170cdd080e10382028dd31ba4244486b907e214c188880e90af005c00a8716905b181c302885e902b1fc43b287ee8407080c07c47e18eca1f4a3e1c0c30c0e181442f845102e625243d1c3d30ca228323c0c2970b3d1df62cf86790e4518ee1de863b06e91dd629384c10ee713bc27683b306dd1da64d8811c8ecb181c2e3475f838a08ea3adc7e30fbe232a3abc5b108151d2643888890efe232a39ec2910a9624a239bc1ff149a0b9239ac2c5136d1cce26185ba8e630b34165839e81430ad415b861a80bf017c050472f8aaa1faa393c5b9081d1c763da81c90f9919be00a871c80e70d3c2074035806a01ca0e9ca2d0c3619bc365856103a51c9621189d880331e0400c471b8f221c6a38cc7570e311c5e3c687168e231da438846fd8ee21bf237cc7650df11c763be886e8dd71e2437546e38eb61b8a36ac7850da91b4e3af86d2874b1de41d246a5807a1a921a8c04d06a10dde1e283768d731de435c4375877a0d241ba43a58eea0e9200bc0170749003600683a4802b00541d2401990e6006238dc88300311c663d180188e2f21fc00c4711905a006237ec85700311be640a80188dd721ec00c46e38f86006236ac87700311b4e3f080188d7321ac00c46a58ee600621cfc39f00310d461a8801886a70d4c00c434f869e00621aac3550031188635286208cd31a9433446458d4a19121c9c6eb0725001638e800487cb1cc41f246738e6219ca320c7310c811ace39886b88cbf1cdc32f46178e6e185a03dc73500f519fe359867e8d0b1acc34245ad8e6616b2360c7330d8118de39e863680571be401546c58df21b12335c7270cd518ae393862a8d9f1c9c39246c38e4e1c42336c7270d8514e63a48538885f1d2421741ab8e9206aa2d6c72f0b5914e638b85388cd71c6c29c46378e3214e225fc6fd097d10be371842e87cb1b4c1f246338daa0f921c9c6cf072506ae33581aa8c5719b40d5407b8c6601ea30ec63700f500ae315802a800b187400246218c4200124ecc52513b103e602080f8833700340cd4a07869a281a4f0c41d13c124ce1aa893293cf11ac4f34a7d858a0baa106c5c10419084e0218212841f010c1074211808608421f2c34b07c912fe1a684be89130efc2444365868e0d921bac04506e903ee02080fa86df0d3c1b74067808e019a032c04700c90f761e183dc821b01240864229809608a2113c04b044d08ae025822a891f0f1c247436d869e0db21b8c34f06e116361e4858c8b1f0f242c7437786a20dda4c4c3c7131126462c284b509f914de29b86028c7318e403d463f800a264431f4a5388b6294a53dc2b7056a071c30d46178c2e001253cc05f048929de2cb859f0b060a8c4944a758e7e1772350c7490d4129ce2d484d694e304241754615800a074c30a87350cdd29be2d482d491cf1d244734a6d826a0bd2535c25b0365) (ReplayFast.packedGroup 6 0x5cc20f80c3143d2e4616a8b8f8d222e364d986f7022e28c424c4b8b915a11440b9841f01862e2c3f88b8d13bd2e2e20f852d17152e3637d862f13852e2e50f88b28d371b0c34d4b898812102c59fc03906e1266e17482eb044a266a2a8c551167d2e1e0828916970b0b1c164834e970716d4206491f923e17925c0c9c110952dfe18787bc956b180c4858596940b1dac3b6860b1096107c227805b161a0f4c4268527109e0ddc2c285bd125e120c20c841312d603d41ef855d0fee0c3440780c90db2281243fc84910fe2ad44254b7d8bba24542cc4b7b8aaa07244c581fc956b0a842888b7b109a149c427805b084216142de81550cfe18bc34983290472209c55a81ff101e0ba41578a4c82ab1cac3a9859d0c060f2c0aa4b7b8a22072a5bcc6510de521fe43f884896d32da42b18b77918a1d042ee4b758bba2dce48a859696e315540e48b6f8bba23641684b6d883a1004567835912512d1e061845b168e23a25b5c1a515b92da62b18ab6844f142c2838285044d1b6636c811896cf0d742918b6589aa169c1fc4b6387c2111c5a2cb450bbd2d862ae829713ed24be497849696bf200c18987ca96bb27044544b5b9382200a5acc41f089e2d1c2ed4b57857a0b7a5aac66d0db923e615088f896a723a439d8b4c96a3107c1ec817d12552d3e0968169028d2d3621083d302e624aa586c41f0aaa148402d835d161925ae1e985250bb61cfc3a087430d821b3c37b89ab0b3e165c24b828f054616144b54b0d889e0f4c2ed83890d821cfa0e5c42100b615541ae85dd0e7e1d0436086db0e061b3c1c283890376136c59d84d5163601141a483cd0396169c1fc83fd088e2c325a5c41f14092d2646985de95c704c45714b478e7e1b6c2004b458e7e1b6c1fc4b2b91122caa5a1c3e307f92d065948b30967f12dc55b415982a2056424c4b3d879612c259dc4b709a92ce60ff82e8966f1b2c25c861a966b1d643e0892894db16ac1f18a6c9667197c57e4b3186562cbe196892882ab120c255413585ea055409a4b2d87c20fe2595c77f10e224a2594c29f164f05ec19f46cd8f960c64401445f8d9a117a592c30f061a1eda591c4591643156c2ed4b1f87760efc24b4b1d86960d1c1fc4b1b87760f042cb41bb897206ea58cc88d10ea1e0c4944b1782f6187258acacb02352c4e26284f0962308ec0d48238961f084c11c4acb959608e2586c0b9117d2c2e2ab854909a61b4431083e301720ff2584c89b002e003400a871a960f0f2c255466f910e19ba582c5cd0b9e2a02581cacb046d2c0607a82ea95ff0a5c15087f895fb0cdc19a863495f7028436541bb8376135a57cc1c715ef186c5614af5836a2a22579c177093d2a662cf8a9907b218d2578c80303de229a577c311063a1efa576c3bb07821672575c35306aa16ea574c3bb077e1272572c3e102621124572842e95cf1224572c3e1084e0fea571c3e108821214217463f87c618fc07d4ae18cc6061a56fc3c1077e180a563c34b069a239a54cc59f0b320f3c54c48cb85c61fc43f785c70fb6181c465496b890e18ea465c3270fb912561ae896b05ad0b8e17188b910a6229424a88cb0b8d2a760b9845107a62a72465c8cb052e0a84405830d10cd287e1e9893691972b1c3d988cb0c1622b420f8a1f11660c3c3e9817308a214941e9849f0dea1b3c2ce8585116e149c54b4a1f8f66182c456841f0a422b7c02d835d07a60e2435f88c10e02287a56fc1c5061a202a24ac4950b8d2b761598a4c892b214c24a8ac7864e219a24ac7b3114a182c4568495052e202c3d186bb86261f4a24ac60b115a214c41282b30f66229406482d3083e032444c878f0d221a3c4d986c50c522a2c02d8525138626ac11c8495158e1aec1ba4adb8a4a28d2547c67304250b8e171885115662a3a554c5bd11692a3e5478aa895b31b3c3474a8f8f62228c54788230566032418a82d315a6202256bc48315ab16142de860295a7070c5574a8f852e2a3a568c549096e135a567c3e108820fea563c16f04f6188a560c5830a92166213ec27d04252ace428831115530c9c432490f8a3616144874a4b82e22aca392c6ab0cf22a22171c2e30e49269649a82d08cdf003433747c385422a22392c8490b8e181c193885c85c70b8c3928aa88e0f136438487070d261b7c16a85ab13751c964d287c30e4a292c5608289052e0d143fc4ac18b8a14440648ac703861fdc3fa82b300b6108452686910d1e26cc3148ac0959b0a5c5634acb83fe03d41784ac783fa2abe347862915112a0642d8a8094971c9406485c314960c5441f88610566072452686910d1e1b7c4628a1e9497032429385710bf60c542d88771107e0ddc159805b0842293434889b3023203d420b4a1f88422a4a345c1fd0d16270a371c00d0dc521ce0e18a4a8f8721cc3e148e5808200fc08c48738a220a84064832700b6287c18f87bd02e221ca3e1c2a1019223943e18171064e21343de81c9063e1fdc0fe85590d1e23144e747c38f8621340e4896091cb0a8439280c911ca05c419387bd00b6149418f8a1f8fee070c0fe867b0475259e0e18a8891cb1f0c56385710bf625842d788e48f87259c46b47258c0e1c9441487c3107d271655784168f87181c4e282970f861fe24e2c2b3105a107c30380c9138a287c288852710c6016c1e985850b3a1cac33f862f1583))) (q (q (ReplayFast.packedGroup 6 0x152c2ae89290fee16240f2859d154a1464427499592da21344fb859b0a3215fc42784c1132925b62aa851f13ed1a8e28989d2867304445fa879d02aa20fc12b88530c16212c22785df0e861bdc5a882e10ed621141e9849f02de09dc31c86a30671251e1ac838089f3182c425825710a61d0c37b8b510e7e1b043a2867f0e82113c3b58841108a28141e9852500b62c3424b838912d621341ac854b09f20a3c546487f928e1f0a0aac1550b9113e6367852509f11cee5a486f083971cec2f2415584ae214c3b6815506ee149c2958505109a1f6c5f882e882ab2fd43ce825710a60cec30889ad0212055417482af0b720af41638413101e210c24184a50942072c3ed852b0a5a213c42685850b7a1554301896d0bb9072e12b885310fe2dc4204836b109905565fa879d04ae0cec30889ad021203d4288811103fe072c42488f107ce12942508409081602d401c8843042e088c3ed884f00b60a842c285bd023218bc0aa41cb8a22095c42981cb0fb614ac296884f109a15545fdc5dd0e0a274a0e5c25710a6144402d81cb054208e442686770cfa19fc29388d31366213c2ef811b0b0a16f421f816702a92fc615782bd17e128a651485dc97f3176c39d849697ef10fc22b840b01c21ef24f4c5130b7a16144f449918a262642088c1110f3a2fd62e48105135b26b420b8bf38b720baa4d6c25710a61db41bb85050a4e14ac17689ad109a1f6c1578bf196e2203a5f7c0e703de2e725f6c5551099044612b88530eda04442aa884d0b92144429685270fb6213c1bb842100b6108c424884b11e20f9c30584a5094220fc2058409054216f42c2803902aa2e1433f8bf097d72b0c11c8b11151d04465f58111107d2fae3058bee8223095c4298bed101e0af42e485dd0a221ce43a287470d6219fc5f587db05420cfc0888bf1967208e25f7c42310952fb612b88530ed6210442285dd0e722f8c3a387db0b922fae3b6852b06ee213c21085bd0b0a2fa6534884897cf120c4784be38e8a2f66358869316522f640e381b917a32f8c5e882d297c702dc57b4bd985b20b440628bd181422b0a5e7c58516f92f3620b841302ca02ac0864bbf882e28ac2dc8a64977b13041cc85690c632a9403dcbcf09d501be03d863100dd2cee01c887b872e0dc224ec3d309391a061c084fb11a21af229ccba90701134e15782e884af2ed43b2883f0b9214445ec884b07a621ec42785270a5621343ed82a104ae14e40c08059093a1bec37986f50cfe1b04367823b0712134c2cf45398eca20fc5da884b17b21724288887b109e149c426852b0fb6095c15083d30a72167c2ac87f70d021274359cbbf0df51a065da8765107e212c0bc8bcc8a731d9441f876b108a2b0c3598bb510962f642e4851110f6213c293884d0a561f6c12b83d30e461ca436086f7093a059c0bf81790f3a2f8c3de425785420cac196876b108221143008bc90e3e1cac39087230d621c04360825703020cfa12bc3d30c6a2f8434084b70aa2152429c81bb04ad21ee3b2883f06562f444138bb50b9214445ec884b108e1db43b58841108a13d42c285bd06ee2f9c24188f10832104c4248105021616e43ce82e910f607fc3ed852d043621340438bbd096a0d740448a8d09fa1524386870116752f9e2de858507a6144430187510e9e1bdc367849d067a16725f2c3e708112ef61e984b50aae0d6c5de49558d8e02d44aa4be386ea0e041c3835d009e2124070812a97c32a3431d835b07012f463b28bd097b32ed43b2883f17b217225efc4c70b752f76072840d0066049a5ecc84b0652209c5ec876d06ee108c20e879d170e21225edc76d06ed2f66211841d0f3a21240828bd7970e2f5628282ee8d1703243454bd38182252255fc1c9157d2f46194883e954711042268aa2979f00ec1b74bcd863e1ef25e5c52b0b892f261e985250b392f1e0bc80cd067e24d649a82d2978b1bdc5e0c3d317812f0e2ac859891b70ac446d4bc1883a127a27cc3d300b6167454b8239135613e44274bbf8d620cfa385c6c90e1613ea5dec4d517771c0c39186c8926f030c0b98451126d080e2888841108a149c4268a0103920f4c02d84230d221a3c4d986c50c5204645458389046e0d84101469585ca1a5408c4bb9852e2a224e6c62913992ede33f8a888e0f03243834bb58c0a171a5d9c0f502252ec6211817f0542016c1e98525023a193432886cf0de61674300849c8d37146c105858505ca1a6c27e4baf8c0a170a534c3e714d101961238249013a01925d6c173022d21ee28d82a102fe21ea5d5c52d0b892ea633686f4974f05942474ba583ba07c41d04b9d85be284416182c117392e8e260850a919b233419f4ba18b72102a5cfc05b07112e761b5834e8bc3178448a859a93f3030c22d89f911d12e6e46a85dc97330c643fc494d86ba148c4e3894d09b51da60628961067e00743b44b9783a20b525c5c5c7172e1fc429688b306ba14ac45b84b51716144430588670b7a16140b8842101862e6c14d880b064e214c180882517321c3432484fd022e0ca40ff80f505de20f25cdc5bd0b0a05c421080c3067e0dee35386ab0d5a234432886cf09f604741bd859c97331a1c4608984972f2e2c2e3860b12d2219a5cac2bd05d125a652586510d5623e2383c1c90e0e16a42d3896905a92e4e46889648e0f07243834a1f88a2) (ReplayFast.packedGroup 6 0x10342058c9786ae10fc4ab84d48763103420583b106e13256024804b05d9072e0b984570396127a649c1b505bd092e1238031049526de16389b699230fac055840e991f21742e588a4991b151c2754c7d98fa297a645c55d0bb932262de85850aaa144c2cc871f190f0ba446881ff18c5245648a85da990b15545be4c8390ba0a6c4004c8190c20a6c4024c718aaa2ddc6384c7d8b5631f263fc2c705921bf263ec1a505ad31ee42e8607114931e6205840901b60d3a63bc73f12b931d641688ac98e71a4c5174c718aaa31be25a851309ad31ae2aa8c6a98db16f44c84c6b8bb631962de8c6498d3193c08a4c678b0a2282632c5850e7223446314a298b0a28a4631c4b50a2613f2630c34b068e0ffa559c3051565317e0bf8c4498bb0b1c11182ec98b7019c0944c5981c225c262bc4a518ab0494017812898a714141bb4a738e0629cc16b4c518e7e177a627c2c706a11c1e21085230e0d07ee004801303f5313606680c10f51312e22b891a93b70b244ed47c7898207ac0ec83510a151b8e3e386e298930f9c2368b88988f225c2b4856f10ad311602d84230239310e2e885d51611310600a800d01dd30fe3fa81c30fb130f60e482b7016e0b5261dc3fd1873169c26a4c1583fe0912608c3d3092d2cde25b8b3685530ab4154808702020bba5fdca0912b92fde3658bed8896177a2a7c2d905a202ec06582b50bbe186c2ee844b08ba153a222c445090a125a537c40908160d5c05a8a6f09b12fa60808128929f102c20480b506ae253c16c4bdb84ee127c24c809702b618725c9c6730c392e0613c827509f92dfe05d82d2961b070430d4a4f8176185a4b5c1c909b52146088885081270244049859e908306f460547f783520b423b6c5530bb9095e227841f180104463b681110fb6095c42985c9184e14442958bed109a2fec427476d909204443ed825710a60f9c2e4852b17da2f6c3b5c7390bb91cf6152855b0e791c4e5bf883e89ef0594086420385a630442ef411197ee13dc427805b182a20fc4e0884b0e260444413825710a61dac55385c9109a2c342aa884912d60f9c21f845708161ef405a80eb0406203a389c42317ed1a7e0da84ee89ef04444138bf70416147402d84f50eda0ddc60a883f0d3e19d436b8239046e0a8c14b828f0fee210427b82b10e25210660a883f01ea105c1ef8b8103721c4e186880e89ef044441384f70d37170434d469f89ee0444413820b0a3a17045c944f78d3e04444138bf70416147402d84f50eda0ddc2e085a909ee210411c8675119e1d1c38948418222209c27a876d06ee082c2d4869f09ee293c46084bd0b4e1704151828f17020b9434c874d17d2044441385a904162fdc2e084bd00b61dac420884508421a546188afc97032fdc08888271082211407a80f9122e212421080c706be0ff2527c20b0b821a5c3a5871385ca03d447b84188d3f0444413820b0a3a17045278111104e2fdc105851d00b6305441f87150cfe08e434f82b1101e0c3414b87f68d3f14745fb8111104e082c38a87130d8a1a7c27a876d06ee170417280f51702108448b884897032fdc02d8c15107e2e041c34c3787ce23c448b8bcd02ca102c61ac431091d30ce0758924986302e40638616985f111c4944c2d81c21042615c8d30ced305e29585c897ef1e7460b8bf70fb530a626a8abd957a0e025f6c25717da214a5fbcc1517ee20fa5f6c52d17d92fde2e4825710a61444295852d109e21342aa85c70c16212c1e98bf70d91309e29685c8984b064c07081249847113c2ef4c218886177a60fc5df0bba0eb422186ca983b08bc1684c1b8a8e2a9260cc8c107f1305e3ce8c171096172412b885317ee306c42685110222209c1e9855513ea0a8414b883f0fee0c3460c880e9837095c4298c1710962fdc2e485110222209c3b58841108a149c60d884e8d93176c48a86c8983716141e985c10bbe2dd439c87410a96156c3a386cf0c062f2419a82a315192fde227884907ce2fda60bcc170b8d30661588b70982f182c41f8c1582220ca44134b8187a62e02609c29713e9304605a8c0f887e102a606c2d905a203140504c0b8c6a187430b8c09814202dc1694c078e02301653982d09807113c60049f593ea17924d7c6db135d300606485df0e8a1cfc34986db13f9153e2a786ca8e0f0d743834bff887e177a088c1110b8d2f6e3a3884f0b7a16143018bdb14cd2ff60e48bf596ee136a5f8c521039208ca5aac51b0b0e167253dc54b0bb9284e39e85dc940b16242c1892893a70b6453d82d2935b113c509491b9236177a4cac69305a1092601780370491243629681e5048d210e1e985190d911436295850c8673153c2ee411182220ce4424475196aa0e220aac58516e9044612b885302aa20fc305884b0eda172428883d3022214b4295884d109e0ddc2aa85850b7a23c43648483121904460aa883f0c16212c2e483d30a220f9c12b8bf50f3a04443b687db00b6210c293884f06ee16142de88f1138a120c218860308121d441ab86c50711210e3ed83e710a61db43b5884d0a6215544b5843f08ae102420587bd01d203641b88b85108613e61cb83990992175c2dd433984ae214c0aa883f0c16212c2278bf50f3a04443b58841108a177c3a087430d9e1bdc5a884f90fb60ce41e9849f092e25b40b78485109a14b44ca85470ab6)) (q (ReplayFast.packedGroup 6 0xa841ca839b073a1b8c46d889b10d21ddc1dc83290b0a0c9c4188b7d10a20b142a5855b137e1e9c47c80c10d520b4c46980a117ed0f0e150839507360e7437188db11360f0c1e3891089a70a841ca839b073a1b8c46d889b07860f1c26989118d561cfc19f816702f2222c5ff84aa89a708d440c854f111e120444986791176339c50184d28a9f08d440c839507360e7437188db113621a43bb83b90a4207242aa898b0a9e348c16848db872a0e6c1ce86e3046a20642e386050c0e222c42d817905420cfc35486ab0d0e19e448888930902223c0e488db17e2134e168883103fe134a488c39507360e7437185c70c0a222c303885b02f20a8419f86ad0d9e16145e442359a92216c11a889b060a143e1938846846b08d4449851b1a92216c150877907360e741ca850f111e34cc18183010dc61ffc2ae891311f21e9c48e888708b617944888740923b039c2e48b9d123a077c0f98d3787d60d4a699c8471a920c9c42d450f846a224c28d8d4910b60a8468f42359a92216c1cd839d072a120444782350ffe0c6418d86e3113615546a785dd10621d1435888f90f4e2b245ab890301fa34da11ac481111e171c1e283c7046a226c3028d33111508d6240888f038a15642908d4910b60a841e283c90bba2da45b087450e7e12cc33f87030a1e136c0ff837d0469353e6a4832910b5353619488309a6733dc6994d4b8a4233e26a4c5c70c0e226c305888b0a4a0f4c5b0830d0ffd351e2c2851b052e35162ae8b7c9a8706d446643f986ba15544d783f89a8333fc5e44d3f983e02dc3314d3d8612214269dc71f0e421d1c4698603084e177a240c527090134e60e182d89a6f076c0f686b89a6b1c043514d3391e2221a115c299125102161e28085079216dc15e82c10a0e08aa240c3c50792120215cc2b901ee0b92484c4c51211189628f83d30c4934c665b81cf130124260ec89089a5f32dc38187230a26156414d88fa9a4f273c28f87030e46349a0abc157022d2a7e54f8c6e9a5b227c06487ac9a5726c40894d29915e072441048ef80b6108411c88ef0231349e1e985969a4b0324227841f0bb61d1439f86930db627fa691c73f0b521c0c26b4d21887e255a533c8d10e8e27a456a837314cd2c7658e80bf0c2d2a3e06487b084b32a3c56142198432096268fc5851909347645885551171346e2f287450d260b441588a0b106d346615087d69a2f14c42e446e583ba15cc3724d1587a625b2689c2a10fd13446292851f0fd5343e2b58573002d343668685210a3622ba686c7eb0a261fb2685c55509b53426060817112c1341e02c8a14955b119c23b8aac9a0b032c050415f891e01f40af80670245340e06483fa9a0302e45434cff85460a3c54645918b22162424f849702fa2a3267ec4850c06164424b4cfb8ce2084a67cc3d316c133de1ae863e96d7113c5b54cf5839a028263bc8bb18ed33ce1598ca099e3158c0e2894499df158c1ae8b6499db19fc11d4ceb918227fa674c2cd0e2131863138a2e948b0fbc5224c538c72190e32180fa97b70ca441b4b338c22171a58dc6931819158619c85dd0bbe158422189289593038c06a82bd15910e8657583a1073e175a564cc9514da0d4c1a889d094db088c1744663838e06e430d41858cc60612500c3291079096616584c903aa09623afc5230ebd04361f388f1179a05941d880090219170628b84b50b82082c5008ac909fd25062df8b1a8ea30f84536463f838a25022bec41d0ea10d2e1a5863e8aef0f9c49143998aee0e642be4a13854a284a1bdc51906f52c6e56f8b3294ef2c6c53b4b6d98c22db2103c2b1040d2d565748bda953b108454e49418a4a25023a8c51f0ea128161e08a04921f16f44874a8d877e2a3249bc421126d18fe020863e966b1f1459a475b8eba1d6a3e3c5290f8d0aee1478b5483570aec0d5463b808a18ea42bc89710ad310e0258c52876b174c6214035876a00d21bbc04d06ed06be0d7822899cf146c15082328463046c477823099cb19ec1684ce381c6079c16f4c1998321afa670c9d90235249e05a892699bf0f4c28c838099bb1184235801699b70d840e884d899b30494093809b00cd2ff62aa8bfc99af0f9c4514cd581b21f42669c2c90e2d29e61568a7899a303241ae83fc999f0b141744ccd8496091c0ea8716974714a45d14ccb91e2332c21889c4999717241f388f1138a102421c84df06d62f865c288f49197176417f88ca9677147c1e984230aaa176c5fc873f0e821d0c24386c10d9e1bdc2cb849f0b0616240be8be0952b0f9c59d8a9508112cee1f38971138a2cec20448dd8966169c46e84ee99930c544004cc58a323312663c5b905ce106a5ddc559177632da662c585198715545ba4cc182e6312a318c4c10a0e16341cc853b0c6132fe5328086997b0b1451e4cbb85d232e62dc8412996f073c2ac8c6e996b17241f3852d0a560ddc659c8f1138a0e5c2188b889963155441b85470aba2a940f287f48503002c0178249007209342778281098208aa284c4c904321422657c39906e132b61f78109083532ae0f38b57005e09321eac3d50302127a3a8c35d07a61d444e34ca9863e1fe2653c033048932962ac81cf12a631ba651c42307a6072a5b2c5e30e7e1b6c3818b649943073c16b4c9f87d632742dc82de993b075c0f383529937234c21f85e49933) (ReplayFast.packedGroup 6 0x11d62d08474830f228c0c388b906da0c5443246698a42135a269c1c305aa0a5c56944758ab2148455b43c990120c5445c4187946616f445a84c10b4a293445d873f0bbe111c2ee83ad0a8e294c2d180c90d221b7c5a586c513660db402d8421138604644dd815106ae13ac43e88950a2229ec368865f0cd21adc0c38375012a0e1a1b6c475112a21f43c5836d0792228a1b6c4d308ea22ac1b685a5112610fc23788f38bbe1f443a280c111e524d62d2893505a5224e1f3805b112624d605a840a912716941698691136616fc23a883b11260c9c089891190a203d453e489386da11d42df883b0b7a22d40b887d1112620c4458489387ce2f94205836b01b22c9a23ac08506da134c2df85bd08ea0fcc449883911520ddc1f3899d122e01240848911126a222c5f2803906ce0d3c5c284c5002e16ec2e98b7a926b16f4449878710f222441b6843f17c6177a488c5bd07ce0b3c2d085a51a5222bc16885231176253c39f8bfe91270db426985c90a4e224c41888a6912711d408785a5112622ec2ff82d108de2442449c52500b60db42df85bd021e1aac39f832b1652177c21f85ff0d1e18a4418888d0f060a845f5488784b208e223ac475110e22343c188750792227a443c88700b60db4260852707fa22143bd886d0542149444d81b5154a151c5f185dc87fb168c2d280c9149a108434888bb0dbe1cfc1fe85dd06ae3232443c5bd112221e43c388a107930db42d28a4d11761aac39f85df14f62c8c1e4447590620db21e4c44716810db62de847506da22dc4438bf7016a03241e448879172072449a436d88ea16f44d2836d110e2fdc44981c30f9e0c7c4034887816a0324445436d89a60db45f28887113a03245de8707114d2ef6260852709de06d45fb4887821e18142e189210a222ef444388930f9a2fdc18f887297ef169416a867b0f852ef60e4805b0542226a4f3c5270c6127563708693149916364ea87c286db134c2df836d176a20d21b6c35709a6279c1b683f30b46016c38384210a4a229c4dd84c10a4e2ef436e858d0cda0dcc1c2436d87e61814490836d12be17445bdc32710a1279e1ab84d3021e0b3c2d08b7b17ee18142e189210a22053444f82a100b6072450e89d509b105362bb8c490072257c4f3814d01dd2fde44e83e712e200e400c82c7099216ec2e88bb1864e212a5bdc4d3166a22744b8889301b21f2a59ac3ef0212105c16486050b8614141784b278e2e2bce1638a6c94671c1c45849a59126225e19387d10616214223ac5bd112e11d445c88b711261f4c23788a5127f1c1c49acaa7116511d621f846d08ea16f449a893f114524d6302805b134a0a8449a49a5914224fe0648421146524d62e185111242226c488c22d11261c7244dc5a519ca08ea44bc43f09a6168c2d288ad11261f2c23d889d0192108447648938b4a030449a88f88db3168c06484210db2340a269c42309a5223e1d184670d7117fe2d282d105a6072444344d38bfe134a445c9711141221e05a89711a59220e3438a4c90b720f4419847b0f75211e2d289a5067d20c62d28b708fff228c3e8847b11711b8e2428487151a2cd43c7847b0ef51ae645287d308f211a4584469f88f6119c23b86e2879325c445243c7858a0bb21e2c9bb05aa0d5c34f4085912e0f2442d808511361ae41e283c711e2221c2e38c270b92181444785110a56222c44983d30b0a0c9c42388190ab20c243ff48198d4624fc2cb43c9810a226c35c86071796224c4e08bab0b96222c447851107a60c543ff83c9177620623bcc67315851dde1528b268d930b144df450f8b0619aa286c1810a0f0a9419f448187b22bca1e4c0850622226a1dcc0b7018a1882042c085112d08d61e98519089e1b22042c6b9078a0f1c1e48085103208d44498481122214342958507111e20c40ff85b50aaa0ac42df85dd0e72233c44182e4846b1ae411a8c27111d08d604288190a2612d42aa850f046a1ddc1dc85dd0b7a16146388d1f0e722dd40e788d10e8e025c5c08ad502b6065a042c085111e155435c850f10b61724288852b112616145ba83d31382222a042c6b90a5a02145d586b90a1e216c17c88470bb21de41978831120626dc15e80ab068232ac1d047e58a26347a35cc2350fc9021611a87e503d214b416f85b705820b0c042819b0d7129062ae829b179d244e14d8d448a1f143c1948831058a244c44985bd0b0a290444785550bba321c39c4a41846a1f9461388969227225c488c2350fca087c2958a40846b08d444b48db8ab611742f248698b2608ea3d3c20b13211ace68282d887372e4c10943958cc6028405f82d2846b0e6c42d8395046a20c4197854f85fa21421cdcd4d046b0e5411a88190b8e0f141e388f10736221c3d3854f11161814305889b10b60a845bd888f0902224c28d8585064e2df4428855d060e1ffa2a7c2351032171c2a7885b0c0e226c1cd87a7078a0f1c4788257110d153e1cd87a7078a0f1c4788887046a20640648bb089a705fc15086b309390f0e5f881bb04250e7650582d687370f141e38a5c872b08d440c88db1136171c1e1885b072a0e6c1ce86e30c16222c22b85df0e8a1a4c39c88d1078a0f1c2a7888f0902224c28d85850b7a23c444380cd14a6230c46b85a91062214427e81ff199d0f0e1e188bb046a206426981c70a9e223c24088930a36)))) (q (q (ReplayFast.packedGroup 6 0x5341fe88390fb220cc29585ff175e20f452688bb0e7e32c42ee45ff8b7e05341fe88330192168c41a841f0bfe26b441e45ff8b7e05341fe8833106a16f441c81510fb214ac2e588290d1a0c9c228885106161eea1fec14d02a216f41fe88a108ea17fc5da88b70aaa16942ee88d914991f6e12b88b68dc726bc5a545ff810a16f41fe88a9029a228420f80c902a211d42d185a10b92171c288837706ba33445df86e10dba03d431788c5136a135443185550c0e22da1fec1510bfe053460b87e70fb605440a68c170fce032437187f10b2a1fac26083fc8fb710842d185a50c0a24843f589d519a11a3620f85a31a061b6c379817f13bd17fe0a88c170fd205343f3841f0192168c2d085a50b921444293859519a20d7437086dd0d26231416a84d5146e1cbc3ea87f1062a17fc3ee83270fb517fe1e987eb126e0c2c3da414d8b7a16fc0a886d9029a0f9c2ff837711e2171c21884a1138917fe0a6843f02a2169460b85ff08da11bc3f8868d0f6917fe60b8151029a17fc21f83e702a216f42d287e30fbe1d743f4842316761fc423d87b5018205cc5c6869105a505362de85bf02a2053436cc8390c63305c3ec4503815a0b2c388414d8b7a05444b880b50b4a140c0a684750b8e181436c88b6829b140c087815112e202d41678631099a0534371c5a50b9214ac371414d87ce1024302814c8dc71fc436cc5550d73262c16945038b7a054428187ed06ee245c0248cb48a0705444b883e7081200e431884cd06e20e5c4e2804d170a0dcc28f8357016a16842e4852b0a061fa42dd842307a60e0461486c70e5e1a4c3f885d111ae1f6a318c1510bff17242cac52b0a4e1faa23ac7ed0397309c4574187887216ea0a8c1cb030e22c42d28b7102a2061c45c81cb11621484167897f07e6335c2d2836d087e1ffc23680c111560b542118173171d0e6e2d281a505a10e0e1f3836d8b4216944b88409016a0d5c4a8418782a2072c0c3822d0b7e1684688836d106e07241c1436d845a043c0a881cb030e0db41cd8d11138220c43c18875114e108c1e988f30ab6152c23a843f0bbe1d043a186cf0dee125c2c88d4088eb2a544f585fe8737168443081c90a420e0e4498555016a135c6908970830f16f42df836d02a2061c0e5810f059e0e0c1cd89c1078b31d42e3439b9052219c42f83e70c0a11b4204814d966a05321c1c10f0b7e054402d81cb07e6124421183d307060e6c1e28c3710b60dcc060894913b221da1e2c151045a016c211838303960f4c1cd8d110b4a171c30388b303920f1444083e7087e0f4c211849107e6168444786b9138a14d41b988770d8e1afc360867f0e021bcc54484d9092e0a8c147835b0dc50f160608474873708b468885a512e22f9405a835707121b1c34982d5039221cc18a88b2870716fc116836d02a20f4c2118491039634442d2882910c2219c1f381c9070610fc23d87bf018205cc5c843838b4a2a544aa8970830f061c43141cb839610fc36c8851105a16f41e2878b10fa05442d285df0e8a1cfc34986c111ae0b4406280c1016e06e43e8861708de1adc455842306ea21da0e5c3c502a20fcc66b86d910a220b40e588ab126a22ec39f868f0c521a443628be506ce0dac1ab805b0b7a22d426085bf10761e2c44a85250bba1574404863109d216541b9839b0705165648b899d0092042442b8b850e2e088c535439b8a4a0f5c2ca8b1104720ccc198839a8c63151c29284c109da06d444d82370b2a07fc4ee838283970f140a883f319ae016c36c8851105a16f445a84c10f1621f444a85a50846072c28883d316c2202447985470a9618c41ab83890d8e1afc34988d311ae34fc1684631881e13c405a81dd03e218c466a871691e70f4c2fe8b74839720b42de83c5116a13041b6886500b6108c29283d316c220244798547039523ce2d284eb09da0d5c0da838913d60b420e5c1cb11970c4c3e8482d878a20b445c48c98b9a173c42b482d878a0db4432805b0a4a0c5440481c3052e226a36cc5bd078a22d4260815107e6335c2df883b0b4a0b142dd85d10ba6175445c8857134210fc23c88f28d1b030434646318b4a11d60b98a18878b0db42de83c5154e218a1e2c15107e616f41e2847513822a9c45483e70b920ddc211891711e227140248483087210c4660888b08121f3c07484df17c111d62de85bf154e20e21e2caa7030f1d9445b41518b7e16f40c38151078a20e44508b5d0f461b643e78317116d0f160a88187078a11d44e0889c88eb05441e28631113e20c4452882d0e1211d4664482d839216944ca4631878a061c211836d0b4a149c3188c8f06e621dc36386bf0d26234c16885dd036a306a1e2c187154e0f1441648938b4216940e485210aaa232416a482d8e0e05440c389c1114d0f1606485a5078a0b4a36cc05b089e2dac36c43c5883e03240a885a30d2226cc36f8b4b1a0610fc064822d021e0f144e1816711950f1638388b282a3061c1b685bd10c621740a8870710c1054642e80c90ede21642d284c10a4e0f142e1882d0c62219c02d84210a4a0dcc52988930d221a3c4d986c50c52270c08c8385070e05441ab83d715c213bc1478af49127169416943c58a4e130442e80c90b46169420f863100b60dcc4d586c70d7e1a4c46083c48db3244436c44d3960604620c3c5a5114603240c384d31011) (q (ReplayFast.packedGroup 6 0x29c15a80cf15ed2cf616f81e707612cbe2e68bde95eb04145c38bdd06a111962db821f08ca2d0235dc6bb1015211e0068017108d2bce2a3857115fe167a55eca5b044a0bba554c21f05dd265e1b5899693eb15744fa44738abe01b4137409f88e6027c554414d86d607c4278409f88e6027c0a687b10b7e20ec082878d05d60bbc519822518aa296e0cc818d010d11ce2e3809f029a182c2398ba3177a184a4c1c5bd116d11ce04f8aa70c0e182c2e485110a56260c52d8abd08e616fc41a447388e6296a55ec60b154304144aa8c4305dd296e0a687ad14b61e52239c5bf08e521de01983b088e720dc23987d90aaa255c43b49838b9214ac288814d0fe21ecc45988ad0b7e07241e9883d17ae04144528955130610741ae83731579296e43b89818aaa2dda44dc1eb03b21c5a42dc5730ad6215a423c0150e310496092812b0206018c043483188d22b4a36ac47b1859169623588568737023c11c438380ba04aa091c2a11791027e04f81230b7e20ea091c613182e184c30783830b7e1f6409185bf0b4a14442938837039220c441e8af5106626044c141238b7e1f64309860f070605340918baf107a0a8441888370a4a2f5429282a10b7e20bc41587670b4a0e6c59782d1113610fc41988bb00b225c439f80e10656177453d87bb065a156c5f689288c2716f42df88388c1f16fc41443838b7e1f642e485bf106a14442938837039220c4150860f107a1eec1c18cf7063e1fd21c1c83310b60e0a307c179108d11ce21f844f08ae20cc62c87ba824716fc3cd409f829a027c09187b10b7a22d410f810505dd1196294819a824711940918243982e04142e485c706ee274420c85b9094a26a4121812888cb048c0828955078f17241b6c52b06ed080e0488a8c8247053460b8ba2813f0b3c2d286d510ca1fbc30988b9013e22c44bf839b05a210fc34788c51306228c1f3852306d9027e36a88650fde080c30988b90c1e0f1c0e18809036a0a842de88b5098205343d881050b4a296c4518a530fa206542928aa105a602d4091809f096211cc23288570ad613c4019836e813f0f2c04f89f707ba151c1d784f095430a8434788bb0d9e1cfc2ef85fd087e2cf42ce4a5b854216f445a84c107ce149419385fd10a22df41628547111e13c21e3c14d0f62041429283c6930716844c14613829a1ec40828525078e070c40483271a790f1e15085a505a21a3c3148233064e07fc1e38850898f2f942e685cf15a5080e36a88650fde131c45c88ab0c26234c2ef844f1146335c101461385421c845f044c78daa219426386d50c25131e3f782a111561e2c43e8895098e228c5f18b90898f16f445a83e7098e2dea4c1c52315411b562e38bbf17d6041436a837717e6274236aca5b177e2fac5eb8aa7020a16844c186d50fce1fac39789f386ba147c4f989ec8dab296c5df8beb020a2a9c4c1883114b62efc5f58aa7020a260c5eb85a5113e294c3e68195024a31540698af30da92f5e0828bd70b91260e3f888b3130614940e483e70706128420a4beb829a1e545d187b3154e20c43d64bd5836a2a942a385fd16f92cbe15085a507360b44423889b088e116445d808f0e7e0cac53d8b2e977f2ed452d49838b42169445288b303920d74291898294b72efc68b8bbf14b604142e48bd512a9296e0a685a50f2a1eac3cf8a5b05420b443478be38d9e2f862fe8bc8977f05345538ba3177b04141bb8954974716f43d74b918b4a1ab4347850d05a60b4456180bf0cc529c65198a710e2d0ff610f82e905920ff24cdc46113352e3e2b484f0971b151c2ae84ed03ca20225b5cbcd08192d2e29484c1133e16ec5a0c21f17462cfe1648c4e933711ac4cd800d002a0d444784b3595a62f92581c35712c52bd6236838295c300340fa4ad386d60d9c1d28015002e0d3a43bc5a110ed2a5626285ba947302ac0774a33858e334a371c44f0dc528c6024804d082d012e024804b05dd28ae1ab838893bb0a6c55d49d9884233424e1c477150117fe23685fe8407169434388d3040526ee07a8916821b0f9c0868416935f28dc43987d4935b104427285fa89ef13dc20949438a8606ca042c085128526960428d0e9337021466e42a9810a0aa24cac0851881257e0428cbe92ab02145df4935810a266a006c085001900560428014802f021400b4911810a28aa0c7c085031d021e0428086831702140c548f3851e18ea43bc1c90aaa135a370c3570821054606489b4829b0534370887710a20c9c43285bf107616f445a81510fde087c4ed810f11e61d1434988d701821f4418988090b4a237c1fe88b091e716fc41d85bd116a087c4ed88b90bba0ff468e489380660dc2447c4c106ce16ec2e985d510ad1b862d1888f029a05443f785bd116a16fc41d8421021e087c4ed83fd1162334437086930b4a29321fec52907f9223e2df814d107616f445a81510fde087c4518cd7111e11b43e389db0e2e0b1c4f2488f829a21dc428832710ca223c0608a90911f0534455887710a20c9c43285bf107616f40a887ef0b4a0b4c34889b3111e05cc548488f884622d410f8a39022d21de0a685bf107616f445a81510fde087c667482d822e28c424e47c7881200e420544c7858a17442dd84c1098e17fc346c46708ee215a2ffc4090816257c59f43fd89821f1c0cd8064829b05442df85bd0b4a) (ReplayFast.packedGroup 6 0x14ac10f82469547225c002832702220c2c3c98c4d02f2114420e8bdc9543309c3d64a93982e1eba543c4c309d926263438cea912f228c44b800511561ec412b88b8912f22ac451898908a2225a506c30b0fa1262600287b11156228c20f80c902fe1e2c14186a90c921bc4196833f136a0ca45aa86410d3b03ec15b869c8c43188437649758cc6253e05082d0925b01043bd81510ea924662d885d50ba62a4a479c45b0f950b962db82de800b001417248ed984e229a388c2c301aa0b7a25bc4c3171d001625b80050d2f2ccc432420398ee237a002c203000a0bdc43284b7998212dc599462585be07a459e44b78406001466082f7878e0f9c4788917184e0594247839708ce2e22101c4b705ee080c194885c84070bdc312820310220c142bec32f107d080e31280050d2e305c43185850ede215417b85c9184e144443083d3103212d45dd85490aae1fe418f87bf08a203344e5857d0dae1b7436d88d10d9e1bcc106859d04062a1a382c51f09a91a7605f88ec8d2f2194312c32905ed170605f8b428a2f1b3c2ce42f7954220a457c8cb1000a2a84414883305ee1fd46138837039e156414d862514190bde6588005154220cc4148c27106e0c7c3dd817908a2272c48c8bc0800b0014172c85f15420ca441a41b18aaa14842ed870512d500160028b330d2d060646c88c282bf25c41bb88f1082e059461a4005800a1a5c17287dd154220a41f3851710220cbc41f85d102be02d406b80e50dfa0b2c0c084d9098a06c4431886105ee17044c4837311e1057e1f387dd12e21034233847715021a740af886106ae0c2431f87f882bf0f9c4cb86fd01fe057c522469d8996060234bc2e510c919b62ae85e485cb33041728b328cbb13d41bb42e59542251c660800505ca145e07385c70bee25c2172caa105ca140e194880c85cb2a84002832905c91366264818085cb25d43dd8179105e20ac3b383e718521c2464782e5106e072426c883905420cfc4b086a9016a1a1c4b882d1155a0abc59744d98392174425a851709b2253c1ab8aad081a035c0728503125a1c42172c5d107ce265c1728aad12e2035c2818a950e210b962e884c30e660604674422786ee23c20c0c2cb120105de194883a800b12dc0028177154220a4197883f060a204419a833711e61214241885d107e1f74414876f10aa216420e83d305ca218c0c088610a4e089c1b9866d0dea197434786dd15450b9620e82b1107e1dbc42a885909ea082c1bb841901ea0b9434b869d0cb61a1c46086f71547051457948f3800a21740bb8aa110520cbc41f830510222a8c4318b0310ba1f743b7885510b2107429283d3150e1bc437a839511e62182551caa316071144579c30b0f7d2a8e1e9841d0b0a24ba543c41d182123ce293822706e619b6292866d0d9e0e045798b0283030f4c292841d090e0e541ae81810d7e0e0415188f2800b2a84002894786521f6248dc63b128d195e28f835d18320e02053c0bf150d001619480a702ee2a84419891b090a121c5998af908a220ac3b38179019a0c9c1508bc712c20cfc15a82b7038e1aa4002865b0cae04dc0a3491b9542246c41e841d1545246e48d8af9901a27fe1828c8e92371144417882b0ece05e40668c290df6126c15083d9178e258415a82b715f112de599817687e30b341f84395883a12da053c329014d060620e891a814f05dc55088330f76060455080a71665048e22785df0e8a0cac349861d072a2bda053c31d101a1804417882b0ece0c7c3fa8c3f014e1cac091491b8a4212dc1ae83d30d7e1c841c4859d070201642c485850c75060620e8180878714842ac8cb7078506065508c8f13fe0604181880c830320f4227832b065a20bc41587670bbe246c39f81810db62b0c31a8af70372071c33180a1163a23b61f188ec93ff0c2c6474177998221920a2c451019a27fc1fd86550c3a0f8c0bb8137093e02340a24cc1865232c24ffc0cd13fe0fec1f18662997f0c140884cb5819a230a658caa1107532760ef8c9c95272b4c20742278a4e089a053c6b10d262a4c16882d90302029a655c51d1169142e04a8184844f1304113850b001606b43ba4c9d83e61c42647c329064e209a643c1f303be1c5a0ebc3b100761032093c1cf05b1011e15e8047190e049a023c061008e039c16f81d703d234dc1d8412781ce049c16f8ce30092075c64e834f081932363a38ad4990f035407e812698eb039438b49ad8eae26b2627c45b18521d142ef4a27944e1402624c4c30a89310618487f298370a8468a4aa198362a842e44c1b983621924e1c467138530b615e89be98531ac43498b7e98371b245bd4bff81ea31725fbc30110151a7e1f98b2f0d3e102a5bfc16b0d671acc15b8b7e82d70cac0b58a47067d2fce22b8b4897d704141bb891697c7288c405469f8d3e1f225f0c5b9167e27425efc45117bb277c14186f083cf075c0f3801897ab185c338820e977f2efc16f4b7781c60b7a039c35300e527f622d8b7685071a1c46089fc835f0a0c0d74aa382f2312a549c293067d291e14f8ac282d705ac0ba861c8d67198c35982d0896f0d7438088c1039213645238a93096e12e45514a4786ba1c044608a47138d2efe06a80e30e2d2ef638284da97232024562c29315892dde0668a530b56297a5a0c30710a12bde22785df0e8a1a4c16882d9014f))) (q (q (ReplayFast.packedGroup 6 0x177439f86db0e0630ea581c421154e1fac3978d1106ba27542ee81b50e7e2d5c36d8703016a30ea580c301154507e61128223031e07e4018812a9593147c5644af9865e203a57bc73f0db61c0c61c83fe959306d44ea4a9f92ba158c514c73f0e061a8a4efc9df0ab234d439049df85362f0a4ecc95d0ac607145de49d586ba15545fa49c795922d5a4dac48314b926c61a4834d09f524e622385de910702ac0784853816a25ea3a8c3010aba1e5a329c59d090610fc58345618aba2f3a24fc04b057a240c1748bb501fa17240d6823f0e36038c0f980310256063c112853084cf07142ac8a9e84630c145fb422b91061e7202fc05f06760fcc07d881d000a1eac1938329109620d415f8305060622b43e58ab108b6030c2ef87450c5e0bac07a8421022d017e19d800507e603ec02f8939104a1e641938329101e1584406405f8676001402f893904560c9c4288305117108ae194832702220afc0da82df016a0c1418083030f6620f44058ab10fa6240c22880f5136a1924328865b0d56052c133833e83470c1c3e8405f86760fcc115865301f61d4402f82bf057a323a02fc33b07e6194c02f8aa280d3305c45b405f86760fcc11589390ca603ec3a883030fa6114449c833b07e608ac11887f101f6194c3a880050f66107c0bf8791065220f465e82eb136e03d418181a30fa6030c4da86490ca2196c35586f302960cfc24f8a65021201a414483cb010e017c38d423186760fcc1158939000a1ecc32980fb0ea20c9c42982bf065220f417481ff05d603d420f817f00b608c41498bf693130af464a82df03e6077c1d08109120501060208c529273113c19d83f30ca603ec1158751000a0c9c42889390606177c3c9874302f22f1249cc939083e05fc22789de9273113c39d488386021e5a3a8c825089e00141948327101a044416286110ea22eac174881f03fe087c63588208ea31e6419381110652203416282eb01ea1f5c412844f02fe107c2ef87450c5e016c08d468b87de042420a4653800a03ec11588230c7a1ec445c844f0bbe1d1435889dc8c7b0c9c220c80906022142115c22b06962acc115c22b01f620742208329064e20340888561858a0c2c18482eb0f721fcc07a80c3053626d44d88aba889b305c410444181f6208a1f2c0ab120508ae00280fb0f3208ac1a5c327197d08ae00287b081f7001407d879f10be217420f822b1806219a141c55b1409095613d84fc845708ac00280fb10be21743cf841f01920a0c329863d107e0cbc19985610fba0acc3cf885d04aa21841f28883088211340e881c10fba20a420f80c90ede2154324874b0ea2045c34580f506961b5c17788e7043e24e23a8c17d09262814301468b8c9207440e0841f0192045c1a589d887cb0acc06489d5138d095609f883f065e20a420f80c915ba1a2434886a10e8e26cc36f86f707ca09522b0c83f056621743cf841f019215843df817300b62862329c85f0f3e217420f80c9061618f63df846582e62f7a171c575150108ae00280fb10be21743cf841f019208ac22887bf10ca07f434486910d1e1d1c4d988c505c61f74185883f065e20a41f28861139e156465443e5936e20fc15983e510c60ddc56a84830926286408b8cad009e03d437e863d198e0baa1f2c46513c90b8e00280fb0f3e217442f822b08a21efc21f85d906160b8c0b3868a845703ec42f800510ba1e7c20f80c913121bc40fe86890d221a8436f83e5027e08ac12ac41f1a0210041fd876f10aa2164198833307a60d7c24f817d0c6a2db4329861704aa1d4244bccb710c515860e18ca887cb1efc0b989de850703ec432422b861620fa0a8c76d0455048e05083e511cd03ee0918897050600143d4889d114a0ca4419832702220b14442886d0ef6184407d81510fce2eac174889f179607fc2aa8a291141054615081c71576268c354854b0d0e234c60f8c090cc503ee195832d110a21b43bd80fb05420a943f38ac31756303444f88bb0e7e158207dcabb13461aa42a5868711a6303460f4003800603ea091c89715460a0c44b8329065a0cac0a881230c2222b441a82c515ee2eac5e588a705d222a42aa81ff14512bde3bf887111121fa46898ae98a1a06e40e38aad0bba1d1435886931652302a556c0c90ab6152c49686a91652302c49488bb088e3142496c68716920b4c2238afa8a1b03240fe8961117605ec39f85df164629ec6174151912e0a0c194832d0656048c064861104ae107c440878f113220f4162850d0fe22eac5e588b305d60ba40a888b68a1b05fc1508abb12c21da435486ab03721a1c3288a8b1815054607a81ff0b0a054463186c30c99048e30880050f4a1e843aa87ab0f661e6c22782c50bbe1d14358892d0f2a14340918af6925b2eac5e587ad05d21ebc0ff8c6a8247071c0914283850600143d48897125a2a8e1938110925b0c24185880119061f2468481cf0386227c61387e68507225c00282830f5624b41848bb0925b0324401829b064e044418587cb1562342456281cf11da1fa234eca4d19ea07f2320c6230dda1222141c897000a2a8c193811106120c2c196832902fe107c06482830d521924378850d13ba24b44da8ae915861edc320869c8507107c06486870506293422882af0f761edc4ee86ab0ca22ab234ec4510d392ab658089b4879f11341e7849e848f) (ReplayFast.packedGroup 6 0x17441282a1064e0ca4088883d057e240c17480f503fe0c0c292886b11dd017601e87f101a61ecc04a805f05421e4444c88810f1e0c9c1948111107a0b141748aa705d607fc11282231166040407e8bf1031e1c6c04386770cf2017434386ab02562dfc06e87d2812b017c01e80d3104a0ca441e849f138d00f6069803d012a04e43eb8aa7065a0cac39787eb0bba1d143588693149a07f415a82b703a21ddc3ad413986522c0c3ec4095807a034c150809507760f0456f833d0ea61d2c3a785110a421a4c46986cf111a322c2cd84c10ffa151c27681b503de07f440b4095807a034c04a84f500e22a9c09c87830ca507e63a2867f0719062e1a3834d09a9025601e80d309ea01c4193811111aa2a9c04a40718aaa0a842ee87450d622ca439f87030cfe0cac19485210376016c11c804304b100f6069803d0fc60a8419e8521154e2232025c329105d00f6069805f007a1e543ef875d064e0ca408887d9058a012c17582e9020203f411282230da6021c0c7801b01120174561812b01c603743eb87b50142294a01ec2a101a6017c1938329022201c401f8043007a1d543b382c505d60ba4553810101fa089411187830d4a021c0c7852100ba08e4095867701ba234c4748758820f15542ed87450e7e1d0433f86db0e061b3c11c859f06fe2d9a04acbbd103d01c619482a101a613d4038882b0316203408385270982149404a41338d0e234c1688a7b15f50256627832d06560a8402f8491012a11642ad891f0a1627da04ac095073604ca083c80d106e15540e481070a420fdc68d418b865220ac1938111065a0afc1818aa70b921eec41b851111d2155464289f713aa0d7439f83d7079a06d436d8a0510a60b7a038c0d300be01c40fc41338bbe1d1439f86930db60b6416981b50b5613bc1ab83fe812b033c05f8095088e062c34388d314f625d4365409580be12441158c4f065a0c9c15085df0e721d1446986b10cfe062c04a833f07c21804047842f16221864099439b888e062c3438bc5038e0b620c5c05f092208ac195832905421aa433b839b012a0cfc2c1808f0cbe2c4467d4071864e0444162832d06560a84248804b05d60ba4112822300e22a9c0808087011204e4627822b030a11642ad891e82730d1c43a81078a422ff2038c32702220b1417481ff065a0cac15084910f42313c03884590ab62c8c48f88d309120612038c04b0f42313c3c9818b064e044416282e903fe0bac150849104560224043810702721c6403884898a4a0e6a038c01b0f42234c5e28c8b0bbe02d43cb843f00e2053a1cdc6a90cee0e6c19f422b989e2e3c35488d30bbe29ec2238b3083f30c9c08882c501a6017c02582eb03f204143cc41f982220b1417481ff060608ac4e38aa705ba0c040fc422b85421e4c47485250e8a19fc119822b038a2a9c3d6438d80b608e20bdc17b1652015435586510cf22b2c089400186560cb400082a51586188c376838d0e7a177439c874707a3122456a438d8192111c4858a6280030cb4195858500020e3422c855b169217843a583d10c822b52000c32d06561434064892d02f60cfc35486ab11a62f145a4865114f6000400e84470c3e190c089492d865a0cac28685851586242c598854b0a322df2485c0c9088e177c3a2873f0d261b6c526897b00520282443c33f12c21aa40e3892c8ca70a84195832d15d10cf656f890b15d90656022803f0086289c11c40d381a62804069894701a60cf443f82a10652146c2c28767105e20ac4068b7d06560cb45568329105e1d9c4158c4f0f76161428d82a100be1e6c0ca80950d4e1aa4356874711a61b3c56a86530bbd02561508b7d0ab6152c627805f09220cfc5c78095011e167439587211a7619fc365823b038e198c05f8bc4867b0cf443fc32910710cf6194851b0b0a244c58087f481a7034c43f875d0fbe1f8c3f887ed110e1f5c064842118021164223832702220b1417580f512d20cb419e8a130c9f193c08b49698a3216145be854b166205ec02b8a1a910f1614193811106021f5428c891290ff034c17089690f0e224443c88b7054223544e6882101921084292805b10fe30040e381b908b22f14354867706562ca44434bc591a629ec49649cd8f9e0c0c551496981a6146c1938111058a2f145e38825019227344b487d2978f17245c583030fa5099e28d8266978b0b142c2851b054223544898bc3178a2f1c06482eb05d203d40ff88ee978f146c2c28913060e1fca5e2c8d505421ee43ac87c50f822df4195832d155b14340e381b915592f0e18083030f6d2ef618187cc91ab23e446a88e881a7034c3ca87f10fda16142e4851106ee244c3ea832702222ef418387b4977b116c5a4874b15ae2972069c0d30f660c9c3648110971f0a84195833f065a06124e6c307139a202a069cb8f00be2ef43d78787112221e44108c4f0b921f3c288819501a628fa5e0c2a11916070c676874481a702d406e80d30dd60b1c4e68807060e2a8a4e6c29303860b6417489cd0d1d2ef65c7851b0b0a0c9c08886c905421d543d087a50f32313c3c98b7d0aba0c1c3cb47798ef2083a1fbc98b07ee0b625d8c2a10fc92e3e5c78c2d0f292e3e61687b30f5e1d46150851b064e16143ce875116f92d560178244968726dc5384b3d8a3e0b7c05a8b06849309240324b1d8a3e2752583c55506ba)) (q (ReplayFast.packedGroup 6 0x16ae0738bb50f221fc464f8c270b5517860738591191e0ca415f89790fb116ae20585a30256129c2e345a380c20ec22c8c32917b61f641158c1710711436112850d0b210df62ac81c50d521aac35687010cf21b3c26d823b06fa167a2c8c9ff14011436112850d0b22166e553887e8b23323c1948bdb0a42155415085dd13ee0c043a287f50cfe27641be875e8a1b127c285822501ce323c19482bf05be0a8428d858506021f943fa88370aba32742cc88eb19361c82285c001044a0ca4419449f81a6089615e89bf044a00043d487b10f2a127c3d984ff976a0bda24fc795184e1eb4224ca93045716f41154225985a08921fccbd7116d0bc648e8d16844b08943d8834b0f65089615e89bf044a00043d487b10f5e0af455382f105be0bce1f381d685e30af407680db14da1c62112cc2d0ea1052e28d8a408287038c0f982de812b011402184fe80e304143d9400180022dea014c21f05e10006014800100e2050c04f809482870894014c07107f21434014850b0d521a1c32d809f007a225443e878b00020bcc24f832d030a030c0b8869d0caa2b0c03581430296112409b450d904600f42de844c8a170fe4038850b013e16f422688228a1700a40b8833f007a000414d849f861220221fcc07100520fe43558651093e00a452587ee893f00f404f8a4b0fad0fe6014807102e20fe401e809f1a320cfa1fcc8f90fdd0a2e4118b910fdd063e2df86310c2504ce006801715d501c6000830516f50006000809f0b7a04cc411882100e2305c3eb40b98aaa10841fc8459017101c6000809f026600a440b85bd1042208c4128aa700e2207a099c0010b7e04cc309883b0c6204cc6478029000216fc099883d11aa0c0c3dd4133800216f415e818f116a04cc4f287ee831f00a4099818f182e2c0c3f8418f82660af400085bd0052260c3f6818f039504ce5bd83030052000415e82eb01ea0ba40ff81330bfa1f4c292891306021eda099c2a10186149447740298052168c04f85bd0b7e0a2c099849f10462034410850b020a2ed45538955103a207c1b9841d07a633dc32b87f308a20c7c3dc449f8266127c4ff4133851600a42df809f0a1a04cc411450d851600a42df809f067614344068105137e16e45f08b330b8e315c20a450d805216fc2d0849f107a184c55388370aaa27ca24fcc2d051700a404f828b16f600a404f87990f621ecc5d185a10606127a285c09f1046141e22687d6893f1e4c60b87950a4a23a439f8703154e1eb42aa8a5885171ec41a5879882a30a2c0a84267852e099a244c5830b210e56291839488830b1c17443c38a3220621cdc34d166d0dfe1f38af4850307ac140437b8a262eea172c5bd0f4d0a4626286e4844b000401e8a0c83fb0c146204185817e041e15b82d280bf01240858086805300f411287b0800300f445c832d06560ca40c28107007a017c248887d0f16225411287b1000222d401485dd1a3a14a42608b8c805322543c5887d0e8a1cfc35886930db629340fe824900522612124c2b5073508961938851007a07e619486c9107506160c28327007a208c42881f904270c0c3e841f982e223a43a286b1067e0a6c1808808830b0ca401e88230f6204ce616883a820f00f445c8107007a1fbc01e813310fa1e2c44a865282670a84196832b064e00f402f849110fa1e2c44a8851189e1f44099818501160c1c40481c312b104ce150833f0d52234c53d85df1646221c22380cf017e1b2c331813283370c1c4044107807a22e401e87ef020e066c01e88950f160a8419383290656089464587450d622ca456186730a4a1d1433f81f900b62c441094107807a1fbc0cd8107007a208c3d888b5064e0ca4428883b057e0bac17480fd0446321c5df4107807a017c24888231162347429088950f160a8464283290bba27dc2c4883b0e8a0af4358833f065a0ba428581ff08b6041a112c4411045066e01e88b9007a1fbc2c2803d0a36244c31e8822818f0c045bd40698b0a3214150822a80cb14b40f4806504920b940cd403d807a309c0348bb500bd02e6210835d0a3e30ec26a80b9018e2cda034caa3044a00f402f80691166207c148888d10ea1e0c248832900020dea148c7ad007a017c1218bda80d300f41bf8291104a01a4697880b0b922e2c18387d285230dfc1488555007a177439c87450e8e1ac43498adf07850fde1588a4c87870cac1968c170f0e21e441081fd149a07440e0839b8142302c080850685230a4401e437f86fe1ecc01e805f0652090c41e437f807a0a4401e8c17007a017c3d78329048620e2148c22d0457144c2c285550bba31c43f28b750e720a9414883bb11a2264402181a906521de2112c225007a2a8c19d8301045622cc4028c8119161d14358833f02e22ef2115c22b00d20afc0c7c421031d08ae18083030455089601e822515450dee60b88ae844b0c041128303182e08ac616887e845708ac3e987cd153e1eda115c5850a3208ac4598913100908ae2c2822b101623a42aa8a28845714644ef42258f661eb43cb8a9f1525063e5648b3c82db16141bd416b8526070c119804306522bb4195816b0ce60f0a09cc2a10d6219fc6148b8f00b22872069c3290f35025618587b8807b017c5da803c80bb05c4061864f11d100f6069803d0fe2017449f8094820305b458b40dd96222c3a04ac03d0fe2) (ReplayFast.packedGroup 6 0x22dc697880b060e1f4c06082d90d120ba4468865783fe31b22c6c0c7031622cc025858d00b6195c456817f0cd1137e26f840a8cd322cc29181c90542233232bc5230392012c1f382a10f86342433b87d30d0e1c042378a6e86730c9c5a0418b8096031c04f82cf0b1a043c19d83e70652062c41b83390fd6305c2e48b330b8e22bc1bb8511122e23c42c2810909061284489860312e21f1c4028753016a03bc349830711ae2142329c42302fe016c34888bb13661aac62f811b165214de05b80408673031c2c6818b00960ca441b888d10ea1e0c1f3809f059e043c1938851067221cc18387cd18521d143a985dd0bbe2fb41d6843f12e21f1c07780a30d16198c24185370d950ce6195805b111a21d43c18525054208c20c5c0c70892062c02542a592ba0a643a28b1b0c39062e32181c103a2062a0e9c1c103a2073c0e9422b86ae2f92050c6cb1662028430d8057016e28620e9c68711a60b4c2ee833917da0adc0e9403f808a00fc1c3418b86560cb404f85550456147c2ee87390e8a1cfc3a386930e062b7c0c582a518161e1c60b875c854b0a941eb896c8c871554320c51f09f317746918b6e8463233411d81010cee1a1c60640c780961634063882514020f9c19d82bd166630cc3e982310fe2189407680db136e1c6a118c5c90a2222cc116805b1a2e0a840b882bd0f22233447c81b5038a1aac5ab8651046202d407680db02262ffc1d042ed85262332063c58d0096043c19d80c7103e1e141f382ed0fd62ccc2e485c706da23c408684a1136e13e2176c58d00962f6c02d83e706760af459985c9186614443e6817111f20a8435588cd0ca219e40da823916ae07fc05a8bb305d913e63e38c7889bf10243e380d9069d031e2c6804b018e137c087810d06ee305c4a344df818e163419d822b1666137c60b87d70b8e172415e83e712060ba4084822318861b4c47884a10f8d137e1f387ed06ee208448b82bd0212189407689b70dd50dc664f8624818f012c06386130652137c40687bb038a0c643fa40c780962ec42c68613018e1ee44108641038a1fcc1b88c1b10390dc61f38a3108de24945f287c701b20d3c1b88b85060e13e2320c4df0095031e2c683e700960cec5998c3309be071406387b68c2715542c845a587ce32ca2c6c58d013e00f4452889f0c261f9c11585a48c27027c01e859b8892227a2c6c58d0b3616f400085a5982e22822cdc59b0b1916862b18bfa8b3700f444f851f007a229460b806911411636025858d0002206c452889f0fce07142aa880106321f242c8cb9b11f116362c885a10002229444f87e70aaa16343344591807a229444f87e709bf155424f87c284b311842d2424381ae31d20fcc36b01ca1042025c04b064e21440fc87b0844b223c1bb418f80760d3a0b5c0011145034e1958258809705ac613816b044a034c025859b154e2faa025c18f01a608940b58243013e0cec0028bb501a60894025837d1401012e069822500960df44a3404b831e034c112816b04860df404f804b0b0a0a84194851b032a244c4158c8f0fea17f418387ba889b102426f85ba87f316c42e985d515a610221bec4f517d5090e1218aa71041090e27a832917d620320b5c2250676063c069844d013e00142c8816b176a22ca0b5c591031e034c112844d013e0cec002816b176a090c500416b831e034c112844d0b22027c19d80050c620fe40b58bb50fe105ae193885106521484150882f10561d9c41e830b0f760c2461487f50e121cac1be816a87f3027c19d80050b8e18141fc4591831e034c112844d0c2608b42c88243813e0cec12180048c7b02d4370461381a608943098631115e2f5c5ed463189ea345a309c18f01a6089430986310fda2f5c2c84631889211321c1c0e50705184e0c780d3044a13d4226809f1a1a01a2226c81f089a209419d86130c332ed400246138b7a16fc4108bd710191136309822d04561132309c5031a321f94285cbd7104108960698225013e00f443688850ef60cec0028bb5114a142c44f8c27154e17243f388a10a220c9c2c28849122617f440085e1860e1f22285c09f007a0cec0028bb5114a178460b850a8bc3027c01e833b000a2ed445288a10bc208b411545e1813e00f419d8005176a2294285c7e7089307242f04225831e04e6000881a81a7063c09c87b301a61e543cc809f007a13fc3d4413981a61e5455080d308921e52069c7990a161ecc069822502721eac3098aa70f5d184e1508585064e1e745e4872b0d620cfc0bc8612844b1eb409c83270f3a0894309c30b0f250a0e39587210d26301a112c7ab0a420a840bc833f06fa0c243cb4139813e00f43d4860508da170c2888139064e1e7416285d10bf613742b7856911ea211a09cc4910f4a1e843aa87ad02720c9c384872b0f3a0c2c18487930f2e08940b5c16b0cf62dfa0bac525065a0a8461485fd0e8a2fb42ee82830a8e05d402c8d43154917f61508b7d0a96156c614872b0e8a16745f683d7166117862908b710aaa16a42d5ca090bb9142e06985d90676171c3088799013e00f43d485c90a22171c193879d058a0ba417581ff0a161eb455387af06ee29043cb850d87ce23c408484a112e21f1c18380ee8a170a842aa8bf1093f30ac2ee42258a420a841be418f831e08940bb418f893e089419d850b0a1a17842d5818f0009))))) (q (q (q (ReplayFast.packedGroup 6 0x20b20b8c55d0536268a0b6c1cf18dd05660e88b0c80830564020416b934a13c20abc55508420d7428f8b6309aa169c4f6897d017105460e789ce82730ac41598826826733841c24101874a005409940fb836e08140d540a582a6055a03dc85b101101a603d84ec80bb111c596404b84a6162c335403d94460304530400396f600f408088ab00d203ec02e88230096000c18587d1018205c418488090ba202941f3809f065220ec1628b4b120222d4259842313ba0a6c0b6410180d2012c01e8003061602941f3805d021e11b42bb87c701de0b3410c4069807a0174411804b00060c2c3e88309101201a445840fb807a0174411804b00060c2c3e880c102e20c2414540a5807a05aa02ec03d1566000a028c4d901f500f6001804b021e0c9c4288051007a14b41a5805d175e0f9c0528c3706ee130426c899f01f724041668350807b012c001832710a20144087834b007a02945da8aa7018f0ddc61b40a587ce1744162890109820ddc0bd846d0a0500f601e809f02710286302846d117a170c2b7856909ba26b447a8994807b00f43f3881b06160c243e4880102e2030456240518ba201441a5805d07ce029417b40698536073c684405d867604e404f8bb501f501461a5832b06520174185805100d217441f380a501420c243ea40a19a220a8405040a58c0a17fa050c05b15620cfc46686ab03921c7432888a70182317a034c30b07ce28dc688829b1a121ed43e687590f821f143dd805b04ce1f0c16282ed0f9e19dc34f81010d0e02d44e9405180a207f202ec139013e00f4185889f0fce1f240e4824880a31f5c40f852300b60bb418581710f71000e063800302ed00a607680db0e2d000e05282e100ba031c45c88950f1621f4025832710a20b1400088a319ae0864455817f084601a441180290fa2066c211817f06560cb402882250e8a17742ef876d03a60eb4221864502a21da450d8003014108960bf86b10c5e2aec08e811b053214da028c32b065a014402b8ac30c46074c3a28693108230320e9c5dd0bbe110c0d1406983d201a45a140a5814a2dea0d1c5670aa61b42052c2c5018e012c3f7805b05c2017445c88950f1621f4196832b034602944118bd90e8a177c21f81d305d622ac07a817f0846194c50d85e1148d029602e832b065a0b14063804b00b60b8444a830110120a4c11288ab02fe108c55d8a1b0d561abc32886790dee317c05a80a507ce010458a83d5195610fc4478a24844b031c02e82c504330f9c0e982590427174c39941d387ce2f94112850c8347031c0b540eb888e0f8452f40d381d60dc2014cc4b0672120c07a841b00520dda034c0ed05bd01765bd80c702ee031c45880d300ba208c16288b9112a1e2c43e804b0426202403488b50052086407a81090e2e068c00d804b10fa1e2c44a822d02e2030432181c103a61924089805717a222ec11bc55514e901a606388b91162034c02e8823013e14540344231839e1682109c32b065a25740e78745054a1ac4349833f181a040202ec2c5018e22e45a182eb01ea01744518cd701da189202ec04b0842017410940d3818e05dc16280c700961fbc02d88b10a4622543c5887d0656034c411897f05d208c40ff829f046e2b0c33b86870bc1034e06387ef1162034c45c42ed838a0bb20c5cc2b0ebd034e02586130425031e0c580d31402034c00088a5018e0c9c42882c5076a0ddc26083f912410ed61f3899d0a1a11ac58483b50e650ce6060864f1445034e069818a832b0f9c5188cca82f70f9c51882c506ee057c48b88f1138a02ac21885d517ca1f1c2dd84c5069d05d62ea85ba8297175456940d3818e309c5bd8175018e012c069817b154e11741bb849106521f6441c814b032a0ce43fa417b954e05ea1fcc3e70b76174c1fc84a1133505ee22e8377058a1244025817b08de14361fc850387ce26743998b3488bb146429287ec82f70ddc17081950fda224443c87870f9e0a8406088f902f61aa456186870d650656195809f07e616140ca86a70d5223443a3868711a626c456f8ad50bba177c53d855b084e1b2c22f867301820b4c2d482b509fa0254359820e832b0cb40ca87e30eba1f7c3da8171067e23c42418ad50e96234c5a48bed08ba284a0cac585013e0a8447c8b29032a0cf45be87c10ab6152c5ec8b310e8a1d4c2ef842715a9034e0638c2716f6012c28685030bfa251c18080d306521fd2069c4f50aba0a84194882f0ece016c29283030f7605c447c88cd0d561ab40db86790d9e08e42cf83d701a517f64a3814b06520c043fa414b829621fa286c175018e012c2fe87d7058a043c2e38aa706ee20840a587f30a1a0baa2fec2c50b922a9c18085110bfa2ce4025805b054208e433c86ab11f22f0c0a583030f9d17f63f68a410fa9163604f80fa82eb031c0258b7b0b1a309c0ba45e1981a198c05b89d282eb027c01e87e700b614945e088010bc2149404f803d10da22143bd817518ce17f22c6c3290b1a0004419458d984e163400087e68b1b16340b88249036a000440d805b12062d5c47c80f5016a34aa2c6c00110360c0c3e4424985421c9447c418b86762cca063cb7b0316031c459858d0fe219a40e7880b03a21e3c440889900960ca4196832b067220f43e98c17058a030445b82e903fe31b438a86b10d260924169466980962dec50082c5182e) (q (ReplayFast.packedGroup 6 0x22dc2ae80b50671060617f83f882f3129c40380b5008e208407087cf02f220e40c084d9116d06060c0838c89b3011c4108491013e0bfc002417981ca035c37580e10f9e02d40bc87350fd905e60238821052e070c16c88bb0d561cfc1c688b7116a171c303817910c5129e17d83f885e70bcc1684123813e048a023c04707f112862ae8780808f0be44278047065e20e2178c45113e105ae45b86071169034e1f4840502d5011e45a8047115227041fc4047808e22841fc830f06220c343e788b7100e1144069822d0b9211d4288841d19dd034e3f6845d19f1011e023831107f1011e45b82f1008e1ebc11682bd0f1211d40d580d30f9d0bc645b87890006218c187830d0f9e201c22382f10f5d111e2ae8ca287f3000c431432b8c0e0caa1f7c9a5162505ae2da83eb02d60d4a15bc8d312b909f62aa87048467219c2ae85dd0e8a19fc34981c3052e2514131876f10aa0b4416c8a03056a0adc01086170ce214945be82330b0a09f21eac491013e001416ac5590a420b5455b87090cfe070c5dc879e85ab15640e185a905aa2dbc43342d5852e1e7c0e18aaf0b521e7c0e182d5016a02b4064897110b9041e05b8106876b13044de43ab813e267400243a584a6143a07fc3ef01fe105a1c6c4570cd90d3e62a8c5a85c70b8c3fc428f874a005c0068015069e0d4c204428b8aca09bc1d584da84b30b4416c82b301822bcc41f423b935216e44e840c780b20a8c11c40418b9201042368605098e17ec2b7856909ca17e44cc8a8080831724293852d0476031c02087dc818f0a2c063423b86ee0652020c85f05161e7c21183e700b60104170832f186e20fc1b989ab0d8e1b0431786f304761efc1858b32847725240b980b5181e27ba020c3e71052010443089210982149c0ca838d0c2216ec59f87c706d617cc275404190520a2c3cf805b10be108c1f384f50ee213342d2837313561b1c35f86c10d2618bc33f87010de6010440885c704b22ccc2e480ed0bee310c2208c7880831e7c02d852508461dbc42c8855039230f411d8a6f051e0a8c21f8041167604640568866875b15cc2b58a8084671fe457f81c304650e36145838d12420ddc0ca8c36871b18442f484c6870b116c2ed874301861b7c200435181ea0f7c20b42038562080a08dc05702fa046a171c56d05c50d2e28e838c867f027c00243399316230a181c8c305e722ec19c429f96a61efa149c3030f7d0a2e06a829e8297174c0a5425996ae0bcc12c8771173a2a9c0ef81f30dfa0fac0af42598ee209646138bb5182e327c430886710c6102c2068555096a144c64b42598ee209645ce81df03e61bf41f5840d09d2172212cc3e70fba2184291840b081a248c21f835710ce15542ed873f0e06342c0da829316ae0c041a540d5867e035442e80e70516171c4b883e708d6129c206889304b10a2e145886701aa21743b88bef184e2a9c3fc87dd1a8e218a145cbb5067d035661680d50c1e001206ac35101aa2a9c2e48c2710c614443ee85850516116c3df83190ff22bfc6a2428b81aa2a9c1bb88630b0a309c3ee85c90a2216f42ef87390e7e23443a386db0c06120c1c2877114ba29142098cb910520f7c14582df041602d4280837907fd0e1606a8aa710c616142de85df0e721d1c301815b0e821b3c39f86db184e1f742e485110bb21dbc42c8855075a2dd42ce830103de151c2ad854b107e0e141b8832f06ae25ec41480b513110eb63fc8aff13e90e163888b1309e21bf42db8b7686e30a8c147892881ab0cfc06a8351976a219a06ac86101aa2c740da82df16ae0afc1a5c57d10510cfe0028c2d0c1d035606a80e30dfa0b0419f80050b7a183c431822313510cfe06f87bf016a21841ae8bb510ce116c2e485110bbe155457b43398e7e288a196c1c30562082c52482d086470acc46f417982f20cfa18fc2bd12f108de2968a5483f716bc2d885cd160a270c2b7840f014213c20fbc7f915fe259a0eac6050b1902b606480c110ba11ec3df40a190ca07dc43082dd006e028405680d701c21bf40ee8322815b028443382dd102207dc43081d50fba027c05a81b50ede216442a879f05b21a2434788bb0e8e18a439f8a89065a17742ef8a7b05460a3c3df855b0b26112c494815b0c0502860fb886103aa1f7416e8811006e02d40da81fb0f3e0b64348868f136618a419687bf01de2524056885f014211b426341fb85ba204404f861883ef07543ee82dd1022027c01b80b5036a13340fb81fb046e186443385230aaa27b44c58a730e7d08de40880b501de0b6418f88bb046e219a0eac34b067207543fc81d910c20b7440880b5036a0b6434788c510ca14ac44b434b8b92219219cc0370dfa036416e8811016a06d416c88bb0e7e0ce4433832303ca27b4430433989fe2192196c037036a038406c879f0dfa2a240ee8afe865718140024329976e1caa176c8d10e8e31b44f48ad503fe0dcc2418cba854b234446785850a36082c47142a18562294a14fc005013e204214dc0031012181c3fc429990c2219c4ae87f8852721843fc81c50fb90a2e0f981df06a50966073812a8477072411d40a98152239a124c5b70592267c1cf4225881a20c420542198ad62a1a0fec5c9184e0db408641e183c22d5a0e9c555113d06de06088c283571554651419b8bbe05fe46c88d682f70edc2bd41778846) (ReplayFast.packedGroup 6 0x229c2aa89570d450b6e30783c50a360c34308880282bf04c40a340e38bba0f1200cc1570f56057c388801901c62d5c2c8415f8b22055c3d5831f05b60b740af80310006217c26081990255057e0af88a705ba06d41e28019163a22741f581d6863f057c45383c5036a31c20afc1e909921fa42668af10a3a18441e2415782ae229c26483c50006217c18688031a8e057a133c297179d057e3f484e502be000c42f87e9061e043c13388a70a5a07a42c88bab057a0c7c1a0824d05d600bc44145918006217c17c8111065e20d215bc52d0ee5099e0af889d0006217c18787cb01860f1422d84b508420d7420086dd118a09f20abc15f113a055c1e2415f856e057c453800310be1644133830d100516461e285550006217c3bf888905f20c343f285dd18e20444401829d051a1ce40df88d10e8e31b41978ad5041e056c5c942b789ca1fa41e2815f114e155415b88030d9a0c342c8885e856f13943f4829702be229c02d83c5056e19dc3af4611852e15820afc4c90cba057a307c00310bd050e15e8142878b0f14455456b81ca15aa2ffc18f194d17de2fb83448bfb0fe416385ba878b000c1e245f9843a021a0abc77f111221c44c081568be720444e0881c8bd327bc5d4886e8bcb015c50a41958b920db448b415f87ce06540af800717990c0e06083028bc30f9c2dd45c3918e136a003c0071239034e00380d2831f001c0c74249800e092226fc00709bd01ce00380728b4b001c52d4125800e0492286c0070a19021600380848743001c1d042a9800e0aa22cac00712bd163e0038b848afb001c5d244c1800e13022bbc007173915ce0038aea8adb001c3984355800e0d521cfc007073d0d4e00383528ad7001c4994087800e021a2b3cbe10acb041462a455381020ddc2774499890e054c24c453781822eb227bc4f7082d14ce31382d68807113c28f835d0aaa100a298c91510850ed617c8850865b0a5c196401d876a0072028c05100391426284801c89eb279400e4247848e00720afc4f502bd14be4f3801c8a57317400e4529965e0072293c8fd00390ff61fe801c8a1f2aa400e450d957a0072282cb270039140e5eb801c89ff165400e41af89ea06ba274c7750039139660b801c89b3258c00e44cf97960072264caa70039130649a801c89372a9400e447d952e0072234c9a70039087610e801c88bb141400e4223844600721fcc4c90039087e10f801c87eb13d429843778a4e007219cc52900390c9e295801c845313d4114418189ea163a040c4c10039013627a852e809313d4299401192420072007c5850785001e0088007001e06043c68081009a01244e08910844f0f5c2ce41cb818a2e5a0c0c0030df905ae5f68a7b11b61a1c0b5401d803a22d20b8c63d071105ae35986ca808f1084600401d87f22d7400e843f0922011c410809f02d61ebc0b887ed0396060445b845d07a611d419c880682bf0f9c0af41cb909e0cbc0b587af10722fac0b587af008e20840c088b7109e007421f819b016a0c9c4318a3b147d05c645a8047039622dc0b581710f5d072e11380471042007421f81cb109e177c39f88af0e8a1a4c159855513261c0c0cd851f07ea133c20183771141100e20e8b6486ef00740b587af008e208421f81cb109e066c05a85df07a60ddc3a186f707b2100c2d1812b02ce2f9c24d43f5816a011c410801d087e027c396827d07be0fd41ab840d1141089e61388b48397136423e801d087e201c2ae85e50e7e1c0c0b587af008e208445a8227114205440e5422787f200742348491044e2e9c612447d803a1764248847d044e0ddc218848f02ca245a26cc16b0f5e12440238821013e0ce617d8004830305ac3d788b5008e05c6410809f092206020b5c3f9084605ac450801d087e0ce40b888b70bbe1d0c37b801d087e0ddc5f38c1086730ce400e843f008e208445a8607116e2d240cd85df0c92213c3a28693118620e453e80f5022e05cc17e87ce82d70ce402388210006095c0b5886287b30f9c206433f87b20a8c2cf4171808e208406080c9114211ec3e7401d82e20cfc3d7801d116e011c41082571115129e0be816f1409007645a801d0c0e0fe200ec1711116129c0238821067e1ebc06488b50006218c17f884f15ba1a4436f8acf0d1e231436289b307a600743f68949062e1f3a00ec00310c6011c41080c9112221e43c38bab0b9622bc288835d139230ec1c4801d03822c2a19fc33f02e2222a19fc8b50922011c410809f067e22dc0c0c1810b8d0cfe19f8839089e129c1bb83d318461d0c37b89b5092d0cfe0238821089e0cfc26c87cf065e0bf4427433f808e2084248833e89b3069465a44a782e2107444541798c3a05e4494417182e222d20bcc15915a105c62e38171114205e40238821013e12440c088b7016a113c20e83d316921bc424b848306ee297c1ef841288eb15746094179808e05c445088210f5e000c43186070fb505c60b8817908461eba19cc5c711690606303800482e322d4023882102e2213c15980b502f20b4c34888bb13661b1439f87af09220cc419981810fda11d417b89ed116d0606545863b10dd05e60b8884f0006218c45a80b5008e208407085c70f9e181c45b8457033505c619c8839008e129c4038181116e05e43d7817110c629f405582fd01de00e45f24339808e208425388070302))) (q (q (ReplayFast.packedGroup 6 0x134a00ac1ad045100363f780110ba207ac0ec8851065e29c441d40018b9a173c00884e70ade00540068017057e19bc00086fd06d22ae42e58c8686d300442e785cd0ade003400b85710bce0b3c0fa8bab188d075630381d4802300442f585c680230e442e785af188e13b402485d110a20cbc41d88c90b5e173c62384f106d20e443f7800310ca0afc45180110b660c5c3e88315019a202416d87b1077b0bac07e85048723174442885cf0b5e0e4415b8c47119213c41b48b4307770cbc41d43b18842033423243918006173c2e685af10ca2a0429689b8864b24c45d588228023000c2ec8011064a0c442e88851071f000c0b5401180060e3c1888865072217ac00843918b7a000c15f85cf0b9a16bc5ab85ef06220c744f184f10c322a041b480f0871f000c2ec83259262171c41142c1935211744e842bf8b9e17342d78ad3064a0afc23b84c6857f17342e78ad3071e0b0400a801700061bf415f831115050e3e2e785cd0b6200dc0068477081d0e2e0018a80858317342e78ad30b5e0b0427585ed098d03be09f80ee864b17bc27842c18a5a0c9215fc5cd0b9e2b4c16782bf05820c962e6868d098d0b06167852d05820dda17bc54710850b6e14b81c3155e34e2160c7650b9a173c5698049057f173c2e685af09d613bc2b78571044f005c57041878632055a0bbc437030d055e00187f880f3161c146859c80eb01d444a40778322021a03ac0750582171a03ac2f7113201d4442844f083a1cec58f4075912a055c40b822707ce01d421187a501ce171c003840d0762075c0198b5716ee04ac41782bf06862114192885880eb22541f38157102e089c1de83bb00ea039c2e48971081a144421f83570a722c7a03ac89500ea0bdc44c87a500ee1f8c16d85c880ef225403a805b120a0ef41dd8177070d01d644a8391071e0e2c03c807700ea0f0458c85bd06ee13a21e0c3c109d3172444a43c185ee22641e083bb0a22330a113c227058322541df82c0896310c421b8408895f0f9c5c442f785ee205c001831110b112b628f8b068957146447d439585ee0e52021c04317a90b6e16d83268953108c2f240c78a4a031a08dc423023505462ac81508923124430641a18922068223fc49108fd123e248848e801712bc00544a58956002a251c4ad0015127e254800a891b12c4005419f833e002a0c8c1910015122e245800a88c7118c005446188c2002a0cec19d00150f6e1ed800a88e3128c005446f891a002a236c4a5001511ae235800a87ff11c400543d588de002a1e2c46d00150efe305800a867b1814005431f8c12002a17bc1571129099e0f2801c82ef0efc1e082f682af055c44c8bb504cd055e0bb87e302ae027c264888d0aaa14841df83c107762ad2002c5cb0b8a1814002417789ca055e44a81570fc605dc613888c82ef05dc1e083bd0776027c25a85550a261c2a0abc51d013e2b7c3a9874f0d261b0c0ab833c85ef1af43a3860285b70f041de83bb0a2214b44468555096a1c2a0fdcbb5001505de0bb81fb113105de44a889902ee171a160c00310b10ade3038baa84cf05dc113c5c7112907ee5da889482ef181c002415787820ef404f81570a0216a460e4157877a0f0427d400580061a5c432809f000a16340ab85d110a205dc0fd886106460b5434787dd118a32dc27241fb8b9e173456981fa82ef002c04f80050b1a055c2e88851195205da0abc00b10ca027c002858d02ae2144159817708f60f9c4b984df008202d443082d30d1205ac53385fc82ef1efc3cf817301820acc169869113661bdc1f381770f3d05ae197882882af0c243fc800b10ca1634020886107aa0bdc3ee40278dee27ba005c00b02ad00660e48c708017000c42f800b056e212a005c3c500161fa444488710efe0acc5b888a700321a2434788bb0e8e1b3c39f8a7b0bbe17742ad88ab0a4a13242c2833115aa0ccc2138371044e2caa00cc8ab00161fa41e282b316e2229c264800b0fd20f144c981b911ae009c44488710efe146c00c816b01761c842c2833106661d24151822680330064131800316be217a0b5c8d302d509864e98663019e253a10cca0b0a65047e2d2821b023e252a01ac35d07fe169c13e400b84ce1f2c160884b045a21c43bf800b103a00d439c874511a21a4c197833111ae264c06580bb0432229c0e08bd518da13944554219984e22aa01ac3c504ce1f2c160884b0032000c42f82ab0bba2fb446d8a7b13da151c45381e506660cc45958089115608dc296890d006a086413042c18006217c15bc2fb0031099e00c80030626217a130c26104e5006600c8157903a002e00588aa81c7088c0d940199156200c00c88a7078a15742e48c270992144407140199006006441a8157039e0f146388b1d0a0622720abc3c5100615740ab88a7039e19020abc3c50aba22ac3d581570a5a1fa40f3c1c3052e127c54441578b9222aa071c2670fd1037e2ae898a803322ac1e288030aba00643f4898b11c1006640188ed039e0f1463884e48017055c3d580190016037c44e80e7000e0f9c1d840df83ce006400583f301be229c0ef84e881bf0f140ab87ab00320b042aa835d0a3e038c39f86db0e06273c26a81b50b4e0b7c05a80df11e60ffa0f3c1570f560064160801305b61fa40f382df01ce22741e280df0f96116c005831f098a0ada18fc89d078a) (ReplayFast.packedGroup 6 0x1444210808705de00ec026889b048a13c4027802f005a017c1318115188e0c5c2fa834502ba068409d848b087904562a380f5117217743a2862f022a059c190814f02c204f41cb83a30af5017e3f7818f098e0b241638a330bfe00845ca8823006e228c154800d058a214412587b108421444043804d0b6e226c2788547099a0bbc00d809f0f1621f440485711172057c63085e313f61ce42d383e311a2185402f81a909fa15fc138828682bf116c465408794660abc0cf8a79116206d424a403b887e1ec4451800d0842197416482c7146617fc125801b058a21442db878b10fa00ec45c804d113613c42a38c610bc627ec39f83e107c61b6c2008359010e20240bd81bd0a6a1232043c43310b500ee177865d0b7217dc0ae803b0866123c209403b88e219742094037972a1fbc263818f00420aa404388b905de00ec0dd82c9058e28cc08585ff006e17dc23d81a1078900ee41188b901120fcc3d8878b10fa0d0445884b50a2a333c1748851055e28cc53c803b036a00dc21f85f70d1a1ffc0b3853501820b5c4a8869106b60cc4199862d02be0f021a0c2e9033f0b24519889b14f105b60cf831f0689021e5ca87ef098e063c01082a9010e202417485b91466078c122802f0066103209ac7c71472102a043c1351162098c2ec89db07ce226c12282ef16860ba4085802f06d629e42db808709e2103c0bd85410a760a1a09ac82307e6027c3d8878b10fa12d42b18ccf10a20acc0b686ff0e121c0c35088e70d261cfc67985e30182031405b8429024618cc32a83b904a204d20b6c16d10450b9e26589430b750afe0b98c691445063e01087ef098e02140c7808514ca16e4173865d082d087e0148b568043131c3f782a90f62143c40483fd004222c41cc853307ce087c34685790766102210fc3410896087c2e6853d0a520afc1578a330a3a00dc01d8ca68a3b22c441181cf0a3900de5198727006e2d521a0c21f010a063e08582ee80431fbc15483fd116214cc0c78021057a13d2010c50f10120ff422587b10682214441188b1039e0acc0104341843e208c17780f509ea16cc2258851056615442fd831706820c7c12287d102e6013c51045519162208c0e7844b10a20acc28e418f8fde0aa41fe88b10a66143c404844b043e1ec40da8b9509ea26dc15785b9059228cc0c78037081e147642888b1004210fc1f985d90aa20f143ff869102e6009a010c851104622c428f85590f1622e428e898b19420cc4199829d018200822a8c32310451476458882310a21e2c43e85510a3a12e406280b70c360cc42c3c333033114ce15487b1114610843f7850f1012112c4288587104614cc061830f0fa114ce411858d0e0614ca2c8c311117116361ae851f0ab230ec36d853386221cfc299458791460acc0e7800d12a60542287c21f0f62143c19c8b9509ea208c1578315062622e468e87d101821ae22a8c8b1117234742d5450f8556087c4ed8ccc85531fbc08f84c6835b04144df850f0b7206b2120c2b31949047e082894b023e1694094423d877e171a08fc11f047a0bba08fc9bf04820aa4122811f05ce04a229cc45b169100e601c858e855302140c68be9048314e412082a88a73047c2b3453393da22e228ec82310a222e468e898c86a70fac1a94505878a23aa26ac66303310a4e38982f905250c161828311107d12fe129824f07810da61b486e886f3158c1bc446f87561412225c21f199d10be0e485551a490de60e784f88587027c50b428b8b720b0c27b41bb947a16520c8c3c50bf501be451800310ba01bc2e284bf10022eac3f3829706ee144418885611149002e0c8846f001502361ff85fa80df000c42e806f06222292037c8a3113e12fc40085590ef621b428e884919161ce43a2873f11a21a1438180250fce133c25a85130b0a27a426a837916e900962ac81c5052e14845b08b6919e215440dd828b09b62df42d3808d066200941998a0500de04bc2258601085d147600182f910b904c60428344825f04bc098848c897f000c186885c8723000c42e40218ab2073c4c6896d128a00841e683d700dd02a61c8848d097e02a204dc09b010d1416081848e8a03039c0eb812b10ee284227dc43b091d13a606082da857f0af42dd40118d6a0762000c0010006004415f84e90ba204441978aab105113a618882be89cf042465680b302c6123a15fc0010006176415f84d39262171a15fc2bf000207560ea85c680030004263c00310c901d603a8c1e82f301d40bc437180ea0dc20d1c0750345123603a88be817301d405c439b80ea0e6a23bc07514ad051603a8144832f01d40cb446580ea2cea22fc075181501be03a806e88bb01d45b6443780ea2a621edc07515f90f0603a8928872701d422f439180ea0e4a1b4c0750c3d0b0603a865e845301d4311422780ea18e20f5c0750c69076603a86ca833301d430e40f980ea281a00bc07501f1003654788a28003174442883bb057e0c4441185d110a20acc00881b5062e1f4445180cd05ae1a4436f8315101217342e7800d045a089c2f885eb000216c42d985af002e066416d87b083330334260819903b21074228840106ae0b0427541d987b6123200bc5b1002e06b632e89d0802f0afc18888230ba221441598011036a0c5c3e888a3019a0b5c34786290d2226cc00685b30f62033428e842100b6)) (q (ReplayFast.packedGroup 6 0x207c13885c7048208c4201881b0aaa08fc28542718b8e09c4118c3bf046109c640f85c70482100c40d85550bb2278411f84e50fae2034201881b07a6155428f832f10a209c421f85db0e821b3c250825c84e32f941ab863f04bb0bec01242558492092e2478397086212ba124c07d031a05941a74241800624c211fc8430e3e0f9c533423180062042114c559044b0c24012421f986207aa10ec555067608b425a8513043a27b439c874111a21b3c2c285bd066202541998086843b144c25a85550b0a08c42d087e5009a2dd43b1827b065e0ccc0df8097041f057c10742178b0a021a021c217043a1f4c3e689ed0e72234419787bb057a010a10ec33b15dd085e3e887cd042e1f8210dc3150049085e3dc851f0aaa17743a086cf0eb20cec116837906660cc4043858509c900461a3801106c9081e0c885cd0b9e0e2a0ddc4850c0506a613f8254834722e427287f0833f0a744c7419983320c5c42e4199804a0c5c18e8811061620fc0cc88651022067c0d0c04110c1067e1598d3105aa1f7419380048333219436a804106ae218428f81cf0ab2170c19141978ab21df4544418f843a09120bfc00d107505ee1eb859e82c7115c4f8416182c613ea00bc057002d057e339819882af131416585ba810f16640438596813727b4533873881130ea41d38388810f025c0cb405f858e2a52021c4f50cae0ba2016c8db17da1acc53d81d8804f041c02182b50fed0096043809b005a017c4f08b250112009402f8173010e202c22b80270e85022602f808717c500b60ab87f5010e202c02f80250fe600b418187b68077146c528402d82ae00943f9810f01121f540af8801007600b432e810c82bf017c043880b04ae0092044c7f3011220240ab87f5004a0cd40af880100be108c02d83e702c2132405a865d044a245c47883a302cf059424741618562027c264820b0cba26ec34a415f82ae1fd401280871016017c40487fb0ec2107c064842f100a0f4c10381b9038e057c00b8a8b16f22d420afc05b0a4a0ac404f81190d2a1934105822f06ee11f20abc09b010e017c4f080871016055c400815f061e1fcc02f880907a6058440285550a3e11244b684f916ea1f5414481b50b0a091a0b0c80900be132432e83e70b92245c478810b091e0e8c21c84b10866089401c844c82bf20240ab8801010e202c02f80250f6e115c0b9842307a606ac4f78ca3100a1bbc37985470e8e1b040af84e506ee13643ea83570a4a2e7a0afc65d02bb2f9c56a4157810e202c02f844f0bbe1d0c37b8157010e202c02f8025169a2c920abc0871016017c01282570fe504f6102896481131fcc04380891015039e10582c2810f20242ec80870b8d017e4048b5b02ad012e2c08b7c804b202404d80250136021c02f880100961f5440480e7100a132422787fb0ec216f42c285310ab6152c20e83d3125e04ee67f8bc916921c8208ac7410d9e210a073c09b010e017c201880080bf017c04dc5c71011017e3cb808700be202402580030ff2026c3f98343000e0f9c280409b81360efc32e88f1122e25c40b28433091d026e3ea84c90113112440240878536202a02fc0e10f6e039c3f980b51012012c00187f9077e115c51187450d26230c3fa85c90a220df42648805135e15541ce404b805a2024025852d100a0db428880030ff208f42c285bd07a61d944058555080620045f38ab480971724404403b984e2022016c4e5101100961df8156804327b439c87450e7e1a143818024801b1fbc01084c7005a00340da81e9116231c42c8400d898e1fbc006802d042e008415487b10076214418888b9057a06ec044821f11461e2c43e830d061e20243e880c308b623a43a287410cc22d3c21089f9168e03ac2d38359066208a41e081a3009500ee01682f9098d00b63f782a90042063c263800d0076085c0ff805f11720c540ff821b042e00ec02f88b9030200b418b88090076228c41182170f621f4406082ff10a2021c12085b507d60fa445887171136311c48340879012208c3e887b10182085c10d885104ba090445880010076228c411809f042e086c0438343022a026c2fd8c490d19026e0008c47049216ec17584e102ba026c126411580021614288823f0cba0f4c5a1836b096e1a342fd854709ba2ad42dd8483198d021e00087d10f6200ec45185851046027c0ff85f7068a17d40438511047e108c5a1836b09e212cc2db84fd05d61c5407a862f0a6d021e043889b059216ec17584e31921021e279836b168500b610d802c80bf021c17d88090aba177439c865d00bd021e411809f0f62214404387d1018205fc2ee8c8b144629ec46d8bed0a8e202443e82c10dce013445885851146146408a870f0e9a0ccc1e841158cba13f4259814d0e2e042448b40878cba017c39c8c8b0626202202fcc8d0906335c209404d98ca27b201dc82303fe1ec401d88b9009a1084064878b10fa03ac02f87d1062620242a7855d0b0a032464583310666263439c873f0e8207340de87470db61b3c56a807708b2021c1e0829d0a321662043c4bb074901de680862115cd017e2c2809f0a7227e438685a70a3213f2026c8b904ae208a01dc823043600b401bc7b107622a42016c31f02da01dc1a2400d85d22e5401b88230552003445187ef098e063c01087b10b6e16cc2dc82c9058a0b1c519824b0bfe) (ReplayFast.packedGroup 6 0x132409a80030f7e171c32e83bf02d203d407381050f75039e2c2809f05620a94073869b0e3e1ce434c84bb1792007c3a68cff0c0505a620b841907da09242474135822608f426481690f9216143c9809f059e19741e9842311e20f9c48b8483026a10fc497416984ae1e4a021c113047a309c02187bd02d20bfc3e94169984e1f3420187c90aaa08fc272414b877e2eaa089c0030f7d03c6211864b023903b60cb82ae802b005413940bd8996096c2a2409b87c602f41fd401b85aa000c04d801b0122217415482e9053e219a06dc9ef16f2311204dc2a901b6026c0f782dd03ad036e16382d501da000c00d816b0122219c06a845702e6036c15e828b03fa0dcc2f487dc81b7036c16f40ed8006006c17482d510ce278404887bf01da1f745d580f081db024407680f1835608e2076c4c508ae02440b9842300b627bc2928ca307a61bcc13d86c11455036e07680db0741026e0f681db06a5006e00d85c680ef0cbc428401b82d2000c0a580b5077e0cf406a809110aa1dbc433832f10522e643df809b07e623a422d87390e8a1cfc46887470cc21b6c3818b4f0b92144401a82390992309c1f285bd15aa1f7407881330842006c03b409b857a0efc19e83910226036c07683e70ae6017c04d85fc82d7061c3df414b877e0e3c1df81e116ae06d40f781ed03b608e400187dd077e148419e886713da1cfc3818d0b06ae2c741c883530819044e2d885b30b5e0efc00187bf10ba044c27287dd099208e42aa8521029610fc230846b0bb62a0439f85d30a861c0c4288231081a0b7406d80ed0dfa06cc111816a846316cc1ab84071926136a0a5c5b108121f1c43d8caf058e175a089c3bf000616c40a587dd022614fc1188a8108721974478423187660edc204414b8b62309c04dc09b0471044e00185b3022608e40a58829065e05a6163885082973224638822f0099044e001876f10aa02442d985af03de13c40a6814b0cba21442bb805b016a036c37e832f105211040ff891711e203d42418177191a2b4c32386750e7214d4089834b11b605a45f68370804b08c4012419984c606620a6c14d0049099e133802481a7034c0124237846e0092184c3ad004907de13181f6831b0634012429984c60a620f0c1e100490a461488024860f15f4012430384c62bfa180c9770049096e12d802485f7098c2bd42ab855600920fac26303e9097e131825e84e709cc01242f38aea00920f1c1e30049076e0ed802483db07b401241f183e20092177c30700490ba618c802485ab0c3401242c7860200920c6c4cb14d5020e041818d02490abe1f78024818f2f240638cff08ee0f3a016c8d3005902261e98d07054602242cf42a98636009214dc7b100061d943cf42878ab21e02113c3d3044e2a341e08667093a11140c1427f83f61ec213dc5470aba13c40f7c1ef004909e6213839284e3167c13c85968313089c333818881130dd431d86b700b20224160423980062182118c32f05f621420f2c46307fe215a0eec2b105e506962ae8b6e832f07740124171834a264a0b7c3f906a905860e28523052e0f4c0cb413d83ca009209dcc2708061eb2048c0d50f3d023e0858822803f114c590401187a60b041e086b706ea261c1c38091003e023c118892b002104ce25e813c821705c4085879904e2309c085879902c209c432e80ff000620443eb8133103623c41f38b870492265c406848f0df210e40ab8af8826705842c285bd02660f4c4098763083a113c49782350ab6152c09d41338006134a085c003102204cc3dc828702661ee4085881b0006204422782390bb6234c085881b04f6000c408810f02661ee40b787d70806207c11c872110860cbc1fe880c84731574102c313004905be13d810b1036108c1e988130ec6016c292829b089e100c40f816f06e614bc2de8585125e0aa41c4835906be0814378872116a2210c15d827e840b113c1e984230b7a16144978485090e23044698d010bb6152c1b8848d040a08e2154c44f0d7e1b0446986f306622c8c2ed8b5104fd05be227842310de17a435f86c102de234c37987231646176c608854b091212141b88bc8853704cc3dc800310220a1e18b882484f709ec428427f8a962a3211cc44f0a4a016c21182390cee19f433c88d30dee1c8c59185db09122f2213dc003102209ec099c10b1036108c1e9800308a21e8c17889370fae1bc440f8b490649042e211810f07a60f9c13f810b101e171c099832f101a132432e85bd0b0a23c448b848302ca24bc247843f087204d402f84de84ff03d448b865d02c3171c26481328217171c13f8133101a29f466782c50b921324613810b188606bc478816112b6123a13fc27f0d7a04cc2648c27054a1f5a13fc423021e0b84143886f0fae139432e827f19bd0a1e08782e106e60a1c3eb8c2702190a1e1e98423021e0b8402d8525071209fe1ab83e716d509ee17e87b88483113c2ed42318aaa28d20b8c0030be504ce118881f0482155428f82710f32204c3b18403103608fc2328453088609ec40685bf0a0e10fc1e988130ec6016c0998171094e2ad213dc81f048209c43cc88130ec61554201881b047e119422b87b9087e0f9c4b88be509be00e411182e882e3016c21183d3093a1bec379862f0d8205c46224133887e108c241849307ce23c420a8be506e603d41ab813284e3)))) (q (q (q (ReplayFast.packedGroup 6 0x1a02cc035000e0044033800310ce22043c78035000e0044043810b013e016427284b50a2616142e4836d083a0f4c1ae83c301fe15242ab8089009e01841c4871b0d7a1afc0d3874711821c040dd85c119b61232044c2ab013e0fcc04481e3048a07fc631870d0d7623044e540898e360c0410a85a5024a081407940598fe222043c78035000e0044043810b072a1c34044883d05ca0162044c035000e0044043810b0f1e22043f883950d7e14841ae841d07a60e041b9800310ce04140b44059872a1afc290841d06ba0f4c1c4805907021bc404485890c7602fe0ad809982a61272044c3950e961c840e4809f1a4e2f240dd85490aae0cdc1b840358006022404c80070022021c08580bf002215542ee873f0e061b6c00381ef019a116c01a40bf800e004404380e7021502f622487dc8133004404c8007010e042c04ec1cf163902660018089847a219a043c003021e024411e84030036019e2ac83d319ee003c0d140158aba08d2008c0150022132411c4011802208f200ac0670022000c00a8071847a218200ac65d0bb2001c001823d01aa204461387dd046601c42e3801508da2972038c0711051005661380d5102219741d5810504760c24094834f035e01fc04c809d002901c6150832f00860bbc41f4011800e019c227810f00e21324272878310ea34443f5841d010e16242c180890aba006c085809f0bbe1d04367855b0e721cfc3a187470d821bdc24c8cfd0021022620e83d3089e176c5fc873f0e82121c24286c10d9e29dc044891a810f0f4c227808716e6176a043c41d07a6113c001855d0ab6152c00d808f013e24bc243848519fe0b042ce86b70cca1c84391872906ea234c36086f71a0e288c0c1892a80e3001c033865d0b0a03fc2de844f083a08d41e985470aba156c497801b090612140858413197229742da83df0b620fb40388783106e0ac42de8b4514be1cb41af80bf01f101c62278b4506ae13c407681f10ae5019e033876500ce001c1f9800301aa075440840678006219c459823d0006219c00384c90b0a19742de88810f1e043c20e83d3184e05a43f880f500e220f4105803b02160ac419782a505861a6c32c86750d121b5c377871f0d3212ec15d874d15aa06ec19b8145018d00ee19783b4800f000c087803b017a019c08580910622021c00388b2810f133408780030122053c2e340678076060405e8087045a000c433823d0206133412a810f01c221441f3841500e2019a070c03b0302021c0018867047a0f4c08185230d9220f4070825c830306042e340e181c20a1a081c0bd007606343b280bd0076063411e88b3099219741f388f1122e03fc4e88103132e123c21c871b107a055c03b418d800606844334181813e0caa070cad911c102f601d80af800602ba043c03b0006021c057cc7b0b8d021e01d8003010e02bc43387dd078e07ec0ca846f04e502be3b2803b0fe2171c1df8c27032a09cc081824a810f000c087810b01220be418888510fe2047c033c32f107900ee2ec800300ce02bc06a885d102200ec1ea80e111d6102c208893d17421d5c1ab8087047207e45698c2706a61f741198309060e063405e849b050a0602043c00301aa20442aa89ed0e721cfc3a088d10e8e1c0c36780870a4225aa01dc00301aa204401d886101cf15544f687390e7e1d0446887470e061b3c224808780060354408809f0ede1f742728585096a144c56a8cb70352056c043403b800600ec61387dc8077000c06a881100861dbc42a802d0e1a1d2c2648ad50906000c06a8811013e0f9c478841506e6041401d8828815f08f4033c5c70bb2278403380e710a202bc6138003043a047c419822d0ef6227c0e989ed0e721cfc3a088d10e8e1c0c36784e50b0a144c25a8ad5196e08342438086815f17644f0806701ce214410e80af0fce132444f89ed0e821b3c0ed825c843b0be408540e780ce21b43bd85d913c2039c085801b043a1f9c14b8021113e1324187827b071a010a10ec11f065e20ca073c0670bb2278416780e704920874613889e84931394073c0670fce112444f84c9015f019c3f3886d0ef617644f0865d02d203d408280e71065019e03382610a0617644f08263099a053c08585c90a2202bc2aa85db0e7e1c0c1f38555049207244b58927043109263ec83790049053e1f3814e80cf17644f085c90a22098c05780670fd60fd41e98503106e11d4012414f86861402033c26309921974478848304922b54247874b0866234c0338a230085019e0708067082102be21f825b00ce115c021406781c2064c612812b127a00cc0338099029e0bf4057427b8a36161454d874084c713942de858504c6177c39c87470c06120c139c3c711e1098e21f845718b2010a130c4b50aaa210c390870111a609f42ed835704b710fc22b84110463038402141ef840a010a049c17d012604720f6c3d50085078615981a48227234c08941db852e157456d418787a611d20c2c45b019a0862016c687005905ae14b81c308e5010e02187d0826b05341a94113830a24e45918a7b04c20762021c5c700861f4c3038112808705ac3e684c90b8e010c1df8112808704d4085801b0aba010c3da8297121e120c32e823511e21f220b5c113026a042c00d80430f6a1f043ac833b00420a4a09ac0430f6a04d422487cc826b010c3da87c10eb2) (ReplayFast.packedGroup 6 0x2e0c21f83e9150211ac1db84eb0a2214b41e987dd08ea0a4409a404b80260064430805d07222b4c32e893d086223c2017c65d000e004c00c886100ba0e441f38417081a1ccc058836b18fe13da009c00700c21f7428c8013084a02d4048800510ce010440888550ede1e7c01786890d1e22ec3a386290d9e1cfc53d858515aa056c1b8813e805f027c16c82d313a616a40ec8a7b0096160439c822f11fd004e02e8391014202d400c886100822044002886710aa1dbc00985350986025c11880d900861e7c37e802f00ce0d5c28c83d3015601d43ee40ab8032218400288671212151c0aa40758846016c1c486c70d7e1a4c46989d300e9019e3cf80411022001415380ed0fba019c0e18303065100be02e8391012e010c06c86fd0032218400984c30142001443380ab054e00bc07640ab8032218402e8391012e010c06c8231002614d405a809100822044002886710aa1014055882918fe084c41f88d70d12323413c819a8157197417084f6812f00644308013098601741c880a1012e0dac003865d008203bc055805d122e0e4204bc01910c2001443384f1054e0c24017cd470fb9004e02e8391014202d400c886115022b4c017801306120514278823701e615ac002886708ae1f74089879e802700bc02e83910142004c04b80e50f3d025e00288670aba00644308041102201741c884e919461f7407985b5054d004e00288670aba00bc00c886100ba0e4400983530dfa03cc06b8ca30f3d004e01780410026001c077402f80ba0e44050801910c20104408823101b2010c0c6879f0dfa131414882a70fba00bc33d8180812301843ee851b079a0014433855b02a9018600c8c2710c100be020881100ba0e442088409016a028402185b5054e034c69c87dc803300144338041102200bc00c87dc805f1974266805d072200bc003810c805f08b400288670aaa12d428980411022027c02e83910ede00bc2dc8c7f058a1f1c41f843f0bba326463887390e8a1d0405a804301ca073c46886610d9e1e7c5a784ab1702085a017c05d072200144338555096a144c01783e7193100be02e8391005e0184055819480c326dc37e402f80ba0e44050800510ce00bc644804d05123052020c00510ce006c2ae80410fba13940308c2710c21774176873880c301043ee805d072203540fe40418082146c00d8303000a025a020c01b0606024400288670b920ddc43089ed00b6062a002c00500ba0e44020816503f500160b3881100c20012032c42300b6072429080c102e62f4c4eb80db0c92194422a87010de62b4467f849c80c306840b3881100ba0e4419387dd000e1e7c032806105c60bcc08c406180ba0e44003879f02ce20440d08861064e1f740e48511013e02b41e2833d0322081c2d8806108121a243478357075e1d1c31488c5093e2a244b584830b26180a056c3270fba01741c880070f3e016c0b38811034221840e4851107a6108c0568225107e0acc4b88be5016a0d5c54240ad887e069c05681128343059c40883770009059e02e83910082171c19e816702cb059431841678122171c19e8861003613940b087dc82cb01741c88273032a059424783970233119c257411382e6036a05cc167082d01960e181810cf6018202ec3f300ba20440ea80b90fba0174408886710aa1dbc08980070f3e02e43ee805b0842017440880c90c92046407a874b00ca197404f84190b0a23da09fc51b0696012c2ce820907ae0f02032c06509922182032c06501721f7402e8707102102e6032805d1022309c43083f303aa108406484ad10cd0196003879e80bb017403284c880bb171c4308091003621543b7813f15de219c14c873f0db61c0c210835d04fa01742d380b8827f2184048842106ba287c5a3833d10cd019600d806510c2156435187030e7e1c8c42185c7067a17744334065834220a409f8bab00ca278419783048343068409f406580360cf4433855d00ca17720d0c01b184e21842ac86a305da1bfa09fc7dd00360c0c2c285190122171c09f833d153a068209fc519012f158443340658122006c06a87410d9e1cfc36d87390e8e234442a876f0b0a351c2de8ad50fba056c29681e900ca108428c84ab03fe165c27e8097051a237425e821e81532b1c05440e9827e11fa021c0e90085064e0c98042834f11ec02141a385fa010a0d0c31d0085066618b804281b30364021418d88f2010a07ec2c901f9012e2a5804a80c3000c12c4009801201820c0c00303ed0226000808882eb148414341338b7a04ca0b4c41f05e1054e2ea83f0815b000c056414f800631ea081c01b0205018606b806082271a1c08941458b6a1014278412988a2107427480cd052e070c51786890d221a3c57186f70d061b3c1998331086e12040b5854d044d049e00388b0824b030406481990085040e00182d510c903fe187804281fb05dc345406d84de09ac03684be81f30b140ba4089832215bc2b48088806703941c1812b098200cc50740f388d62682073c0b5018207b44b840e18916128a063c25104a61232044c3c5051d021e0e181a480cf076c43340318b6e00c4521405980b21fbc00d83110fe215741878043047a328c003879480c303f466c405980061f72008c0cd024d001e00380110006043c02c810b0622024202cc3f303a900d613b8598802300d400880590806)) (q (ReplayFast.packedGroup 6 0x8a44a6404b80961eca056c02300720fcc04e8045001e01d400d87070215029603a809d000e1eca02ec05d117102760118403007101c615e859504422e52002c00300e2001203ac00f0006001412e800f000600140f7800f0206214406b808f00060014011821b00ea22e2019c00300650256007810280bb000c10d80048073019c007803905aa023a01cc02300721124007805c81270a8c0bd40398072001c2638039000e05fc03b8071801e097201cc003001e00e4002805d843608f445c4039801e001416a803880af036406940398072003c01189ed0e8a1a4c12e808f001e04e442882d3065e1e6c06081ee807308f40064035974200e45f2402f8866005e05c84128023008c0088045002e01643ef875d0fce1e542aa808f0482107c06487450e8234945ac86e30c5e1b3c0e881c109a20d8c1f083e3014a024c246875b04ee2b0200bc0450022000c002800f00460aac017801b011e155401a80171066147c02e8247036a13e200bc02f001e006c0088045011e00d43d4886d0ef6008c2aa851f07a60174232844308a6005c06280b70736330c2c181d902b2135c09186fe802f1dec011886d08ca114c221851f002e160c16086b706ea0f6c211805702fa29fc254401788460f4c011851f0562027c2aa8ab50b2e124c39586930c5e072c4b78117023a0cd40e0801680bb0f4c6628022806b008c2aa813b0482107c06487450e7e1d046928b590dc618bc38186cf09a20d1c1b183e107c623940528093140a00d40bc402f805e011600180110046004c45287b3143e00ce00781ef000900460038011005f008c20188a28023000c0028815002213940174013800600cc00240118022008c28a84b500060014009800f0206023c04f835d07a616141e186810aae152402283490162017422889cb0dae1b6c46886f3041a1204546849680bb003c0f74033801e086a017c003000a003c1e44013883a004605788a2801f000c0028011047a004c0118d4b001d004e0088003000a004c11e402183462142009c00f0022000c0028013011e001c01083110f6500860b080228027008c0078521038a15641e9828302e9003e0088003000a008c0098059001e00841df84cf096a144c2de80e111a21d1c04a8c6d15aa06a40ad82f910a231c43f2832f037e0a741074021801e008c00980590022156464587410d9e210c272400f8022000c002823d0026016400884e5001e008c2ac823e801f004c00880e30026016400883d309ca008c2ac800e8027008c009808f0a3e0de2009c0130022023c01180210fe20f4c1bd84e48043000c00287650021004e0018005047a0046011801100261e2c43e802110a200bc047800305f20012017c01100461124009c003000a05fc01d80bb0023000c00288b90622000c00280111172004c0cc809d045a1e2c43e80230ab2023c0558071033a141417f8851015a0cbc41d803314661c5c11189a88027000c00288b90026008c2ac83d300ba027414b859f0e460714017409d802222e402e8003000a008c2ac817f0622023c04e81cf05620f14168868f118a08ac26d409d87a605fc3f78011117201743c5887d0046156404781cf06f602743d880d710a2174405f84d7096602f412182cb0bc102fe0bf82b10fde1c2434980bf05ad035e197817e817f02d405ec3f30006001466b80bc813b008c1e9837b0562073c2df855908460b4401786890d221a3c3798723119e26cc462819f04e202fc26d84d707b60d8425c80d70c2d004601188a3002202740e28b1c813b008c4518011013a023c001800501cb00ec0bf40118006001445c80130046228c0728a2d0e121a4c45c80110006066400240e59172000c0028311000600140bf88a30046023c0e7815105621c2434982d7019a0662071c14f00dd038601185590ed5036e02180d9146605bc071871681af0ae407b82110236057a06ac58b0c6d02ee011808f040605fa056c023039e2afc0568c730e1102b605d80cb0566008c0e78abf0dfe1c2435080fb0d0a02b430d8295049e161a069c0430e2d02f60eb85a3010604ac042818f0b4902c6003817e815b09b40a082f481571fbc274808e80eb07242908555030901c613f87b280cf000c002c00510c9018628f8023815601c44598061103e019c51187450cc21a4c03a822d10ea1e0c09387ad007a05cc060810712760b4c01182b5088e185203ac8b1015601c44598061103e019c51187450c5e1fac5e98074808f116c02340ab80ce02c41168071116602ac458855d015a1d04367884309fe1722033c067116102c60558061103e28dc11c80ab00c2207c03888b303c2068c42640ad80e2322c45940ab83de08e2038c071047102862748198812f19245e9409188c6067407040718eca22c2030c8b100e222cc030886101fe006c2ae8067194601d600387ac80e30184188886080cf01c4030c33b0471017628f88b08097001c45c404186620ccc22f402f91761c0c6024019845a0032009c311011d001602e8391000a219c02088110026006401780a10aa6218405e801309c900be00c805d07b20e4200cc01910c20d5c00288670a3e27b400288670aaa004c02088110e7e1c0c4b584e50fb900662648013800a219c02e8391002600640178757087e177c32e87390e8e057200cc01300322184002886700ba0e440258411081a) (ReplayFast.packedGroup 6 0x28bc34486910d1e107435086df0d062b9404d83fb080205ac2d3835f018e09ac13482f50a9a01ac096812f08ba0804315403183320012004c4c7043600162638009011e0014031803d001a070c00188a3159a1ec2004c4c7011e22e400280510f6200f400e800311461074227800d038631f405a80cd032600f40068009020a00c44df4005898e001402a8063807a06742b2801c80ab1ec400188a30842023c45c89fd03dd00162638005007a097442888b9011e000c451844f0bbe0ccc19887430dee1d04367873f0db60414286841d001a21f43c584910a4a0f4c0f78345088a03342408289086e152c22e40518006095c451400f835a000c082852b18aa003a018c031024100f601e84c7009b20ec020c2ff00ed00f641d803d0076131a01ec8b9107600f403b808f10761fbc15884c7010e097201ec8b9007a004404784c7008209742ae85dd0e8a1a4c0d180e110760ac400188a30102033416b81b5009a020c05b80c0809b0384042824d01b2018c2fc40419076023c00188a30f6201042ae85dd11b20fda020c07b01f500f6263801107460e5c07080030102097417d80688047000404a808c801f0dbc0fa80be8013000c451844f0a22061a002c08f1172000c45182570f61000e0018007001200140008022800b000c004800f098e0c7c0488004801f002441d800f00ed008e0018081170e0f9c2f080bd167d003e001808107ce003c05e808100a2005a00eca330779003e1f4815300fe02f41cf4009898e003c00480028027288c0f7400f90fa028a001c02710fa0074170800f053605fc00184c70622023c10d812505b5003e00e801311721ec400782e102fe15740f3400f803a0b840bf852500261ec43c588b90102003c2a3807b004621442ee87450e821a4c36789930126071c0dc8040801f22e400984c7003a1ec400782e102fe149404f808101f228cc02d80e70bc200f40da80f70e2e097434588510906235c4c686890d1e1d1c31488690c0500f626382e102fe14943c58081009a097442888d703361a3c45d843f0c521cfc3ab83310666177453d80550ab60b042128bed0176150c06d400f85c205fc292878b0102003c2a3807b004621442ee87450e821a4c36783310666264c083833f09a9003e170817f0a4a131c04080f91466108c02d83d3001e06d407b83530b7600f402b8065081e034c1ab8851071227ac4c94065887e10d40c6817110ae174c428400f87a60b840bf85250f16027c040804d06ae0e2435e86c70d7e1a4c469801f04ba2144159899311ae29ec61081c70372003a02ec2c907ce0174273404380ca010c512405d81fa0e7a00ec87d01462acc05184c7107601740008081015a007407985e1065e0b3442840ad8f6202ac0cc401d80020204070801d015e02e404085e10ada01da02ec05d10fa1764051c0671172035c41d80a3033a004c158809f010200942ae8087034a17743f781b50e721d14070801d119e1a4c05688c300ea02d417d87370a760372051c83b01ae004c15880a3036a07740d281ee8147004c158878b021e02041f980250aba021c0d285dd0fde06f40e6874501c202bc00e8693015a230c03a80b505f60e8c29d85090e2e028c06880e912e1035e45c8089002620ec3d880a901be06da054c83b00430cbc0104089804a20ea03fc5d50151004e009802781ae1722009c0670026023c15e82d501020f9c013809d044606cc173807105f201fc12f40058112001202fc05f000900c60188004821b052c0024103827a001203dc07b000903ee133800481f3053400240f7832e0012079c89b000902a60ab800480030004002400f801e02a2077c143000903b615b800481c30ce400240dd8a4e001200ec01d00090206040800481b311a400240d786ee0012069c919000901a60348004818b113400240c18ee6001205fc4b7000902f64cb800481772b4c00240b9988e001205bc281000902c65d58004815f267c00240ad89de0012052c1f3000902760ef8004812b15bc002407586ce0012032c36b000901862768004809b13c4002404b89e60012022c4c5000900e62618004806707a40024027800a00a45ab81f314e1008e1f480f88027019c04782f900230eec428400f899a0016007806704360014022886d10fa001c3d0800f0036042c440804d0046004a002c045000a019c007801104362292008c00f008a0014451801b021600e42cd80108047008c0e48033007a00e2002c00f00ce086c033800500c2008c00782d5011e004c0e480330072009c025855508ae086405a809c804f008c0078067000a0b540478013039200cc01c803d0f1e0192009c013007219741f3802f002e0e5c257401380ce0034003800f09ca1e54009821b0fe1004e01980390356008a002c023012a023c052800500ea004c41e8449004600cc01c8a23004e00f2052c095011e00cc01c8023000a1d9c03a80650db220ea002c00500ed002608f8105001214ac1bf404d801e006c085882b0562008c04f834d068e220456386ff04f9009e02687e50e8a074413a8693004d02761f38971081a10fc1ab81b080eb20ec003879a80ab19c40f5805505460372022c0ad001e01d400d810b0066033401c83f3013a011401181c9014a214451786910dbe272a052c3f300ea0294007801b021600cc066803908a2008c04e80450392))) (q (q (ReplayFast.packedGroup 5 0x7ba00bc8f107ce172400b802f087200d4062400b8006197400540198006007c2ad8114801b000c2c288d10e8e04cc0dd848c80170f9c0178bcd08150006000800d00160674082856705d5002e001808f10761464044832d00020cec006819d107602a4044801911720c7c01187ef00420f7418f819d001604c2010c2ad02d90066001808f0a321614087878b0aba009c5be83d7079a0a3419b818900320a84451401980061e2c64587390e8e0f6c04f85850c061d14330873f056221f400c843f08d6118442b8535128210ac21685ad028e12f40658a4e801b023c3d88021001a009445c80a10435009604787b100420034012802d1146011c0f7402d80061614006809f10fa1e2c32e81ef005a1d2c53440259a8e000a010c83b0042010445c4021800220ec3d8808f10fa008400181b70d1222ec3a3873f15aa056c5f68a7b11b60da200cc0030b0a157401385dd07961ce4252874715ad003e5f986f102c50006001833b0002003c3c5887d011e146400c821b004a0034364885102520662012c00310fa107410d801311821a1c32d83d30b0a1e2c2de883b05620664066845105ae026c20083fb159e07340de83590b4e24bc197861b091a121c32a854d01aa04dc13281488027000c28c86bf0de21c843a58012803300040478037001d004e00185bd0b0a06ec1e98843007e167403c855f0a9a0a741e08a8d0131003e00180010b7a1e2c43e88b9089e10742c2851907a608d4013892f0ab6152c24384850112004c006874106e2145a000c8a30006009432e8b870032000401282e10f6205fc116821b19ae02ac02f81a7001d00664518003004a19745c380030032012428c802505c2023c45c87b102fe335c01c80030b0a0f4c01380310a8e2dd2018c0030cba00c4017800f80ae003a01ccbf3012d00c602280f700c1003e00183e70cba010c512807300ea163c02e8109195a003c21d80b280330064012c04d0006161445c883b07a6146401280278aba2dd200ec0031a8e0392007c5af0b6e00e40804003804e000a002c8a5088e1ea2001c0051566131c002803d000603bc00e40039172003c4288005007a0b5407f80031146003443e878b0f62030c210855d052e14941c28b6116fa03ac1ac83d706662812007c2f90009002604e80a514e100162638009000a00c401e800d00060144451808f019a0a5c0e1800110fa1e2c18f82ff10a228bc3478683001e17ec2a380b9052a1094199806c801f00f40068009000a00c4028822d01561ec418f8023033a003c0f240518332131a018c4c7011e00f400680090386001400188a310fa1e2c14b82ff10a20acc01880cd08a2) (ReplayFast.packedGroup 4 0x108c00980171182038c0058b8b08a22a740618169052e100437a805906ae1b3c01982f7009500160018009001e197400b80030016176400082d5002a0012004c0010b22000c0008019001e1ec407f845708460b840bf805b0cba00245ab80b5003600440374009801e0024000401b80060f9c007842305c205fc02d800101fe0af432e80b500520114038807d057e03d420d8177091d006600085910bb21242008ca5f06a20afa007c00f00020044188883c801f000c007851b0002004441d86110035004601d8000801f0034000805905f20434008400d8006002c22b800d0cda157408a400d85aa0002005c0ff0003002c00380008017000411e800307a61464006800f00160a6c3d9400b801a002c000810b00320ec4274800501da1f9a00cc003084600041e98519001e066444088a500261a1c0d1810b15ba0442007c0030b0a009a006c0030a320f4c2c2800b0002042c04f833b0436003c3d087550f661ea400c841d089e08d409d892f0a961e54243848519fe0b040ec8bc90cca1c7c39087291182234c37b80a7144624ac00686630306014c1af80cf011600aa007c00b00060004085821b0a32161400788a5019207bc0b984510f462a745c580f10fe20a2402781030499003e21183d3001d002e00180010cba005c005400f801e)) (q (ReplayFast.packedGroup 1 0xb5400383bf0162351c02c40078002007416a4005800a001c00685910001001600485c7000600140048001001e0b5432e86070f6622042c2851907a6) (ReplayFast.packedGroup 0 0x6700060014000823d0b21000e00180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h36 h43 h56 h58 h60 h61 h63 h64 h92 h94 h100 h107 h108 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,(R u1 Z5 1),(R u1 Z5 1)⟩,Z918,(R Z2143 u58 58),(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u71 Z327 71),Z4099,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1161 71),Z2381,Z3519⟩,⟨Z525,(R u94 Z1531 94),Z2619,Z3776⟩,⟨Z778,(R u36 Z1839 36),(R u56 Z2807 56),Z3926⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4029,(R u1 Z40 1),(R u1 Z40 1)⟩,Z954,(R u36 Z2238 36),Z3327⟩,⟨⟨Z386,Z4135,Z386,Z386⟩,(R u56 Z1200 56),Z2464,Z3589⟩,⟨(R Z593 u92 92),(R u94 Z1551 94),(R u56 Z2660 56),Z3827⟩,⟨Z806,(R u101 Z1899 101),(R u57 Z2920 57),Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4051,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,Z2330,Z3425⟩,⟨Z452,(R u121 Z1270 121),(R u121 Z2516 121),Z3654⟩,⟨Z657,(R u94 Z1647 94),(R u101 Z2736 101),Z3877⟩,⟨Z873,(R u37 (R u7 Z1974 7) 37),(R u57 Z3014 57),Z3966⟩⟩,⟨⟨⟨Z181,Z4073,Z181,Z181⟩,(R Z1075 u69 69),Z2356,Z3458⟩,⟨Z479,Z1341,Z2574,Z3715⟩,⟨(R u71 Z742 71),(R u36 Z1728 36),Z2770,Z3901⟩,⟨Z901,(R u57 Z2070 57),(R (R (R Z3182 u30 30) u61 61) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4014 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R (R Z2164 u108 108) u122 122),Z3306⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,Z1182,(R Z2404 u43 43),Z3563⟩,⟨(R u107 Z535 107),(R u94 Z1535 94),(R Z2642 u123 123),Z3783⟩,⟨Z783,(R u36 Z1844 36),(R u63 (R u56 Z2815 56) 63),Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R u37 Z2281 37),Z3335⟩,⟨⟨(R u1 Z396 1),Z4148,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1213,(R Z2482 u108 108),Z3615⟩,⟨(R (R Z597 u92 92) u108 108),(R u63 (R u31 Z1560 31) 63),Z2677,Z3831⟩,⟨(R u1 Z814 1),(R u37 Z1911 37),(R u57 Z2927 57),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1020 u92 92),Z2336,Z3433⟩,⟨Z456,(R u121 Z1277 121),(R u121 Z2529 121),Z3663⟩,⟨(R Z677 u30 30),(R u37 (R u1 Z1672 1) 37),(R u56 Z2754 56),Z3881⟩,⟨Z879,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨Z247,Z4082,Z247,Z247⟩,(R Z1097 u30 30),Z2362,Z3475⟩,⟨Z484,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2583,Z3754⟩,⟨Z759,Z1757,Z2784,Z3906⟩,⟨Z905,(R u121 Z2096 121),Z3187,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4019,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R (R Z2169 u108 108) u122 122),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u7 Z340 7),Z4122,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1191 56),Z2435,Z3569⟩,⟨Z564,(R u94 Z1539 94),Z2647,Z3789⟩,⟨Z794,(R u37 Z1880 37),(R u56 Z2862 56),Z3936⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z991 u28 28),(R u101 Z2304 101),Z3372⟩,⟨⟨(R u65 Z427 65),(R Z4155 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1239 57),(R Z2487 u108 108),Z3619⟩,⟨Z609,(R u63 (R u31 Z1568 31) 63),(R (R Z2696 u100 100) u120 120),Z3854⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),(R u121 Z2940 121),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4062 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1028,Z2342,Z3439⟩,⟨Z462,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2557,Z3670⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),Z2760,Z3885⟩,⟨Z884,(R u56 Z2027 56),(R u121 Z3138 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z290,Z4089,Z290,Z290⟩,(R u94 Z1111 94),Z2369,Z3500⟩,⟨Z488,(R (R Z1393 u95 95) u123 123),(R Z2592 u122 122),Z3759⟩,⟨Z770,(R Z1761 u100 100),Z2797,Z3910⟩,⟨Z909,(R u121 Z2109 121),(R u94 Z3194 94),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z947,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3321⟩,⟨⟨(R u71 Z361 71),Z4128,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1196,(R Z2458 u64 64),Z3575⟩,⟨(R Z570 u28 28),(R u94 Z1543 94),(R u56 (R u36 Z2653 36) 56),Z3803⟩,⟨Z801,(R u101 Z1892 101),(R (R u56 Z2881 56) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z995 u28 28),(R u101 Z2316 101),Z3386⟩,⟨⟨Z444,(R Z4165 u60 60),Z444,Z444⟩,(R u57 Z1251 57),(R u57 Z2497 57),Z3645⟩,⟨Z628,(R u31 Z1574 31),(R Z2722 u61 61),Z3873⟩,⟨Z866,Z1958,(R u121 Z2944 121),Z3962⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4068,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1054,Z2346,Z3451⟩,⟨Z473,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2565 u58 58),Z3708⟩,⟨(R u7 Z723 7),(R u36 Z1723 36),(R u56 Z2766 56),Z3897⟩,⟨Z894,(R u56 Z2031 56),Z3158,Z3982⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4093,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1139 7),Z2373,Z3510⟩,⟨Z499,(R u94 Z1527 94),Z2613,Z3763⟩,⟨Z774,(R u36 Z1819 36),(R Z2802 u120 120),Z3920⟩,⟨Z913,(R Z2138 u58 58),(R u94 Z3204 94),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4010,(R u1 Z15 1),(R u1 Z15 1)⟩,Z919,Z2148,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4100,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),Z2382,Z3531⟩,⟨(R u107 Z526 107),(R u94 Z1532 94),Z2623,Z3778⟩,⟨Z779,(R u36 Z1841 36),(R u63 (R u56 Z2808 56) 63),Z3927⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4031 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z958,(R u36 Z2241 36),Z3328⟩,⟨⟨Z387,(R Z4137 u60 60),Z387,Z387⟩,(R u56 Z1201 56),Z2465,Z3610⟩,⟨(R Z594 u108 108),(R u94 Z1552 94),(R u36 Z2663 36),Z3828⟩,⟨Z807,(R u101 Z1901 101),(R u57 Z2921 57),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1006,Z2332,Z3427⟩,⟨Z453,(R u121 Z1271 121),(R u121 Z2519 121),Z3656⟩,⟨(R Z673 u30 30),(R u94 Z1648 94),(R u101 Z2746 101),Z3878⟩,⟨Z875,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3967⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,Z1076,Z2358,Z3469⟩,⟨Z480,(R u31 Z1358 31),Z2577,Z3733⟩,⟨(R u71 Z746 71),Z1729,Z2771,Z3903⟩,⟨Z902,(R u57 Z2074 57),(R (R (R Z3183 u30 30) u58 58) u61 61),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R (R Z2166 u108 108) u122 122),Z3309⟩,⟨⟨(R u7 Z336 7),Z4119,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1184,(R u107 Z2409 107),Z3564⟩,⟨(R u107 Z538 107),(R u94 Z1536 94),(R Z2644 u123 123),Z3784⟩,⟨Z788,(R u37 Z1873 37),(R u63 Z2817 63),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z61,Z4036,Z61,Z61⟩,Z969,(R u37 Z2287 37),Z3336⟩,⟨⟨(R u65 Z415 65),(R Z4150 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1219,(R Z2483 u108 108),Z3616⟩,⟨(R (R Z598 u92 92) u108 108),(R u63 (R u31 Z1562 31) 63),Z2682,Z3832⟩,⟨Z833,(R u37 Z1912 37),(R u57 Z2928 57),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1021 u92 92),Z2339,Z3434⟩,⟨Z457,(R u121 Z1279 121),(R u121 Z2532 121),Z3665⟩,⟨(R Z678 u30 30),(R u37 (R u1 Z1677 1) 37),(R u56 Z2755 56),Z3882⟩,⟨Z880,Z2011,(R (R (R Z3104 u92 92) u108 108) u122 122),Z3973⟩⟩,⟨⟨⟨Z261,Z4084,Z261,Z261⟩,(R Z1098 u30 30),Z2366,Z3477⟩,⟨Z485,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2588 u122 122),Z3756⟩,⟨Z761,Z1758,Z2786,Z3907⟩,⟨Z906,(R u121 Z2100 121),(R u94 Z3188 94),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,(R (R (R u107 Z2217 107) u108 108) u123 123),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z341 7),Z4123,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,Z2439,Z3570⟩,⟨(R Z567 u28 28),(R u94 Z1540 94),(R u56 Z2648 56),Z3791⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),(R u56 Z2863 56),Z3939⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z992 u28 28),(R u101 Z2307 101),Z3382⟩,⟨⟨Z436,Z4156,Z436,Z436⟩,(R u57 Z1242 57),Z2488,Z3620⟩,⟨(R Z620 u5 5),(R u63 (R u31 Z1569 31) 63),(R (R Z2698 u100 100) u120 120),Z3861⟩,⟨Z859,(R u101 Z1937 101),(R u121 Z2941 121),Z3958⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4063,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1032,Z2343,Z3443⟩,⟨Z467,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2560,Z3701⟩,⟨(R u31 (R u7 Z713 7) 31),(R u101 (R u65 Z1703 65) 101),Z2762,Z3886⟩,⟨Z887,(R u56 (R u36 Z2028 36) 56),(R u121 Z3149 121),Z3978⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4090,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1125,Z2370,Z3501⟩,⟨Z491,Z1447,(R Z2593 u122 122),Z3760⟩,⟨Z771,Z1765,Z2798,Z3912⟩,⟨Z910,Z2117,Z3198,Z3999⟩⟩⟩,⟨⟨⟨⟨Z35,Z4025,Z35,Z35⟩,Z948,(R (R u107 Z2222 107) u123 123),Z3322⟩,⟨⟨(R u71 Z365 71),Z4129,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1197 56),(R Z2459 u64 64),Z3577⟩,⟨(R Z571 u28 28),(R u94 Z1544 94),(R u56 Z2654 56),Z3806⟩,⟨Z802,(R u101 Z1895 101),(R (R u56 Z2883 56) u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4047 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z996 u28 28),(R u101 Z2317 101),Z3390⟩,⟨Z446,(R u57 Z1253 57),(R u57 Z2499 57),Z3651⟩,⟨(R Z646 u69 69),Z1606,(R u101 Z2729 101),Z3874⟩,⟨Z868,(R u37 (R u7 Z1962 7) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3963⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4069,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1056,Z2348,Z3452⟩,⟨Z476,(R u94 Z1319 94),(R Z2567 u58 58),Z3710⟩,⟨(R u31 (R u7 Z725 7) 31),(R u36 Z1724 36),(R u56 Z2767 56),Z3898⟩,⟨Z895,Z2052,(R (R (R Z3179 u58 58) u61 61) u64 64),Z3983⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4094,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u31 (R u7 Z1146 7) 31),Z2374,Z3512⟩,⟨(R Z519 u43 43),(R u94 Z1528 94),Z2615,Z3764⟩,⟨Z775,(R u36 Z1825 36),(R Z2803 u120 120),Z3921⟩,⟨Z914,(R Z2140 u58 58),(R Z3205 u122 122),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z2152,Z3302⟩,⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),(R u63 Z2385 63),Z3534⟩,⟨(R u107 Z529 107),(R u94 Z1533 94),Z2630,Z3780⟩,⟨Z780,(R u36 Z1842 36),(R u63 (R u56 Z2811 56) 63),Z3928⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4032,(R u1 Z42 1),(R u1 Z42 1)⟩,Z961,Z2276,Z3331⟩,⟨⟨(R u1 Z389 1),Z4138,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 Z1202 56),Z2471,Z3613⟩,⟨(R (R Z595 u92 92) u108 108),(R u31 Z1554 31),(R u56 (R u36 Z2666 36) 56),Z3829⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4054,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1017 u92 92),Z2333,Z3430⟩,⟨Z454,(R u121 Z1274 121),(R u121 Z2523 121),Z3658⟩,⟨Z674,(R (R Z1657 u92 92) u95 95),Z2748,Z3879⟩,⟨Z877,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3969⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4076 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1082,Z2359,Z3470⟩,⟨Z481,(R Z1365 u28 28),Z2579,Z3746⟩,⟨(R u71 Z749 71),Z1737,Z2772,Z3904⟩,⟨Z903,(R Z2086 u43 43),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4017,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R (R Z2167 u108 108) u122 122),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),Z4120,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u56 Z1186 56),(R u107 Z2415 107),Z3566⟩,⟨Z540,(R u94 Z1537 94),(R Z2645 u123 123),Z3786⟩,⟨Z790,(R u37 Z1875 37),(R (R Z2856 u120 120) u127 127),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4037,(R u65 Z62 65),(R u65 Z62 65)⟩,Z970,(R u37 Z2291 37),Z3337⟩,⟨⟨(R u65 Z421 65),Z4151,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1225,(R Z2484 u108 108),Z3617⟩,⟨Z602,(R u63 (R u31 Z1563 31) 63),Z2688,Z3833⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4059,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1022 u92 92),Z2340,Z3436⟩,⟨Z459,(R u121 Z1280 121),Z2541,Z3666⟩,⟨(R u94 Z690 94),(R u37 (R u1 Z1678 1) 37),(R u56 Z2757 56),Z3883⟩,⟨Z881,(R u56 (R u36 Z2023 36) 56),(R u121 Z3136 121),Z3974⟩⟩,⟨⟨⟨Z267,Z4085,Z267,Z267⟩,(R Z1101 u30 30),Z2367,Z3483⟩,⟨Z486,(R (R Z1391 u92 92) u123 123),(R Z2589 u122 122),Z3757⟩,⟨Z764,(R Z1759 u100 100),Z2788,Z3908⟩,⟨Z907,(R u121 (R u107 Z2102 107) 121),Z3192,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,Z944,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3317⟩,⟨⟨(R u7 Z343 7),(R Z4126 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1194,Z2444,Z3572⟩,⟨Z568,(R u94 Z1541 94),(R u36 Z2650 36),Z3792⟩,⟨Z797,(R u101 Z1889 101),(R u56 Z2875 56),Z3940⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,Z993,(R u101 Z2310 101),Z3384⟩,⟨⟨Z440,(R Z4159 u60 60),Z440,Z440⟩,(R u57 Z1244 57),(R u57 Z2490 57),Z3635⟩,⟨(R Z621 u5 5),(R u63 (R u31 Z1571 31) 63),Z2700,Z3866⟩,⟨Z864,(R u101 Z1938 101),(R u121 Z2942 121),Z3960⟩⟩,⟨⟨⟨Z158,Z4065,Z158,Z158⟩,Z1041,Z2344,Z3445⟩,⟨Z469,(R (R Z1312 u28 28) u58 58),(R Z2562 u58 58),Z3706⟩,⟨(R u31 (R u7 Z719 7) 31),(R u101 (R u65 Z1704 65) 101),(R u56 Z2764 56),Z3895⟩,⟨Z891,(R u36 Z2029 36),(R u121 Z3150 121),Z3980⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4091,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2371,Z3508⟩,⟨Z493,(R (R Z1472 u30 30) u61 61),Z2594,Z3761⟩,⟨Z772,(R Z1791 u43 43),Z2799,Z3914⟩,⟨Z911,Z2126,(R u94 Z3199 94),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,Z950,(R u36 Z2234 36),Z3323⟩,⟨⟨(R u71 Z366 71),Z4133,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1198 56),(R Z2460 u64 64),Z3578⟩,⟨(R Z572 u28 28),(R u94 Z1545 94),(R u36 Z2657 36),Z3823⟩,⟨Z803,(R u101 Z1896 101),(R (R u56 Z2884 56) u64 64),Z3944⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z999,Z2325,Z3412⟩,⟨Z447,(R u121 Z1265 121),(R u57 Z2503 57),Z3652⟩,⟨(R Z651 u69 69),(R u31 Z1614 31),(R u101 Z2732 101),Z3875⟩,⟨Z869,(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3010 57) 63),Z3964⟩⟩,⟨⟨⟨Z178,Z4070,Z178,Z178⟩,(R Z1070 u69 69),Z2349,Z3455⟩,⟨Z477,(R u94 Z1331 94),Z2568,Z3712⟩,⟨(R u71 Z736 71),(R u36 Z1726 36),(R u56 Z2768 56),Z3899⟩,⟨Z897,(R (R Z2060 u100 100) u120 120),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z3984⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4097 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),Z2378,Z3514⟩,⟨Z522,(R u94 Z1529 94),Z2616,Z3773⟩,⟨Z776,(R u36 Z1831 36),(R Z2805 u120 120),Z3922⟩,⟨Z916,(R Z2141 u58 58),(R u63 (R u31 Z3229 31) 63),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z2161,Z3303⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4115,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1177 u95 95),(R u63 Z2392 63),Z3545⟩,⟨Z531,(R u94 Z1534 94),(R Z2641 u123 123),Z3782⟩,⟨Z782,(R u36 Z1843 36),(R u56 Z2813 56),Z3929⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R u1 Z43 1),(R u1 Z43 1)⟩,Z964,(R u37 Z2278 37),Z3333⟩,⟨⟨(R u1 Z395 1),Z4147,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1203,Z2477,Z3614⟩,⟨(R (R Z596 u92 92) u108 108),(R u63 (R u31 Z1557 31) 63),Z2675,Z3830⟩,⟨Z811,(R u37 Z1908 37),(R u57 Z2926 57),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1018 u92 92),Z2335,Z3432⟩,⟨Z455,(R u121 Z1276 121),(R u121 Z2525 121),Z3660⟩,⟨(R Z675 u30 30),(R u37 (R u1 Z1666 1) 37),Z2753,Z3880⟩,⟨Z878,(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4077,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1088,Z2361,Z3472⟩,⟨Z482,Z1381,Z2580,Z3752⟩,⟨Z758,Z1755,Z2773,Z3905⟩,⟨Z904,(R u121 (R u107 Z2093 107) 121),Z3186,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R Z2168 u122 122),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨(R u7 Z339 7),Z4121,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 Z1189 56),(R Z2432 u127 127),Z3568⟩,⟨Z546,(R u94 Z1538 94),(R Z2646 u123 123),Z3787⟩,⟨Z791,(R u37 Z1879 37),(R (R Z2857 u120 120) u127 127),Z3935⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,(R Z2299 u61 61),Z3339⟩,⟨⟨(R u65 Z424 65),Z4153,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1235,(R Z2486 u108 108),Z3618⟩,⟨Z605,(R u63 (R u31 Z1566 31) 63),(R (R Z2694 u100 100) u120 120),Z3837⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R u121 Z2939 121),Z3955⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,Z1025,Z2341,Z3437⟩,⟨Z460,Z1288,Z2551,Z3668⟩,⟨Z700,(R u101 (R u65 Z1692 65) 101),Z2758,Z3884⟩,⟨Z882,(R u56 Z2025 56),(R u121 Z3137 121),Z3975⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4086,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1102 u30 30),Z2368,Z3488⟩,⟨Z487,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2591 u122 122),Z3758⟩,⟨Z765,(R Z1760 u100 100),Z2796,Z3909⟩,⟨Z908,(R u121 (R u107 Z2106 107) 121),(R u94 Z3193 94),(R Z3996 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,Z945,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3319⟩,⟨⟨(R u7 Z344 7),(R Z4127 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1195 56),(R Z2456 u64 64),Z3574⟩,⟨(R Z569 u28 28),(R u94 Z1542 94),Z2651,Z3801⟩,⟨Z799,(R u101 Z1891 101),(R (R u56 Z2880 56) u64 64),Z3941⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z994 u28 28),(R u101 Z2313 101),Z3385⟩,⟨⟨Z443,Z4160,Z443,Z443⟩,(R u57 Z1245 57),(R u57 Z2493 57),Z3644⟩,⟨(R Z625 u5 5),(R u63 (R u31 Z1572 31) 63),(R u37 Z2703 37),Z3868⟩,⟨Z865,(R u101 Z1939 101),(R u121 Z2943 121),Z3961⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4066,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1044 u5 5),Z2345,Z3446⟩,⟨Z470,(R (R Z1313 u30 30) u58 58),(R Z2563 u58 58),Z3707⟩,⟨(R u31 (R u7 Z722 7) 31),Z1712,(R u56 Z2765 56),Z3896⟩,⟨Z892,(R u56 (R u36 Z2030 36) 56),(R Z3155 u127 127),Z3981⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4092,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u31 (R u7 Z1137 7) 31),Z2372,Z3509⟩,⟨Z496,(R Z1499 u95 95),Z2606,Z3762⟩,⟨Z773,(R Z1814 u100 100),(R Z2801 u120 120),Z3918⟩,⟨Z912,Z2135,(R u94 Z3200 94),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,Z2236,Z3324⟩,⟨⟨(R u71 Z367 71),Z4134,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,(R Z2461 u64 64),Z3579⟩,⟨Z577,(R u94 Z1546 94),(R u56 (R u36 Z2659 36) 56),Z3826⟩,⟨Z804,(R u101 Z1898 101),(R (R u56 Z2885 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4050,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1000,Z2329,Z3424⟩,⟨Z450,(R u121 Z1268 121),Z2511,Z3653⟩,⟨Z652,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2734 101),Z3876⟩,⟨Z871,(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3012 57) 63),Z3965⟩⟩,⟨⟨⟨Z179,Z4072,Z179,Z179⟩,(R Z1073 u69 69),Z2351,Z3456⟩,⟨Z478,(R (R Z1338 u92 92) u122 122),Z2570,Z3713⟩,⟨(R u71 Z740 71),(R u36 Z1727 36),(R u56 Z2769 56),Z3900⟩,⟨Z899,Z2064,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z3985⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4098 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u31 (R u7 Z1149 7) 31),Z2379,Z3515⟩,⟨(R u107 Z523 107),(R u94 Z1530 94),Z2618,Z3775⟩,⟨Z777,(R u36 Z1836 36),Z2806,Z3925⟩,⟨Z917,(R Z2142 u58 58),(R u63 (R u31 Z3230 31) 63),Z4007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
