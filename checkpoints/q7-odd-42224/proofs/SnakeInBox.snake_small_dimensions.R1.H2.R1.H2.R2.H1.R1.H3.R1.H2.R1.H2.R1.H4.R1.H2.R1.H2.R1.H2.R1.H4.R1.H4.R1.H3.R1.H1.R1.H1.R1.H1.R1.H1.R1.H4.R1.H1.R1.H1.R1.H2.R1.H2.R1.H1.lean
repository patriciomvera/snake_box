import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2266781 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 105564391079976) (lf 548869) (lf 548869)) (lf 95119098552453) (lf 128107132035209) (lf 141304224768237)) (node (node (lf 95118293082253) (lf 138551351017536) (lf 95118293082253) (lf 95118293082253)) (lf 90673421184014633310388236) (lf 22952001558) (lf 3260711)) (node (lf 30238650343447) (lf 3691405347) (lf 9445746397716005191840) (lf 3375445)) (node (lf 10805829783) (lf 11658900736126696718380) (lf 138554371571884) (lf 10201653272))) (node (node (node (lf 872488965) (lf 109962706092076) (lf 872488965) (lf 872488965)) (lf 127005875314855) (lf 1925339) (lf 141303889002688)) (node (node (lf 1695903) (lf 15436677192) (lf 1695903) (lf 1695903)) (lf 1062944631225090188) (lf 14832853147) (lf 3522861)) (node (lf 1261025489527685128) (lf 1387141674136125476) (lf 128108608643239) (lf 3277149)) (node (lf 10625756950164884619280) (lf 175926223011872) (lf 1657385143260479568) (lf 1597575))) (node (node (node (lf 581639) (lf 15436513332) (lf 581639) (lf 581639)) (lf 10920940892388331929608) (lf 15906480269) (lf 3178761)) (node (node (lf 14026940553) (lf 16913465468) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 139103322218653) (lf 3522875)) (node (lf 1270046982769172498) (lf 170427993604118) (lf 128108541313192) (lf 3285391)) (node (lf 8265006124671624741008) (lf 811075) (lf 1859763) (lf 98966247473176))) (node (node (node (lf 84122371432581) (lf 13087752250) (lf 84122371432581) (lf 84122371432581)) (lf 58827831877675) (lf 6510223377) (lf 3227927)) (node (lf 7748434236364146507923) (lf 97318524526761) (lf 122610177917086) (lf 3342663)) (node (lf 88521223348365) (lf 1126004372998078634) (lf 893035) (lf 3219847)) (node (lf 29139809902627) (lf 1630279) (lf 8389615707) (lf 12215091254)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274936360) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 774711505958748292) (lf 8560262138234951729288) (lf 139105000063196)) (node (node (lf 112710479093893) (lf 1695939) (lf 112710479093893) (lf 112710479093893)) (lf 97318390292621) (lf 123709622395033) (lf 3408169)) (node (lf 3691241495) (lf 12282405043) (lf 1859683) (lf 3490133)) (node (lf 14966579355) (lf 106115691372719) (lf 909359) (lf 11275395112))) (node (node (node (lf 4630814725) (lf 15436447788) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 6241787981) (lf 3227907)) (node (node (lf 1140957193) (lf 15034081376) (lf 1140957193) (lf 1140957193)) (lf 3288719399) (lf 1810525) (lf 3473717)) (node (lf 119307817394327) (lf 169328817643556) (lf 9076843046387410583718) (lf 3440993)) (node (lf 106113677910169) (lf 141300197744817) (lf 1657384043480219696) (lf 1695879))) (node (node (node (lf 1630343) (lf 105565330604086) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 647239) (lf 3195149)) (node (lf 1204243) (lf 35737416622121) (lf 1135030266232520860) (lf 3326269)) (node (lf 102815008792731) (lf 1107989974220161190) (lf 7315742763) (lf 3457393)) (node (lf 2886000675) (lf 1859779) (lf 16577781943) (lf 10201096216))) (node (node (node (lf 110511187370117) (lf 123157785346106) (lf 110511187370117) (lf 110511187370117)) (lf 102816082665643) (lf 123709085556881) (lf 3408153)) (node (lf 86321931657349) (lf 97318390276241) (lf 53332689952801) (lf 3457353)) (node (lf 990879889489084564) (lf 35738222026805) (lf 893005) (lf 3441021)) (node (lf 24741763391493) (lf 1646665) (lf 1007675) (lf 1597596)))) (node (node (node (node (lf 1597573) (lf 16644374568) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 1695949) (lf 25636585566)) (node (node (lf 9961593105864873607174) (lf 1884355) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125901) (lf 123159866572952) (lf 3522857)) (node (lf 100615985488019) (lf 12550856883) (lf 15504007331) (lf 3424599)) (node (lf 35736342749209) (lf 864796144299327662) (lf 131407344681134) (lf 12080701492))) (node (node (node (lf 10000375941) (lf 102266661453876) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 7315628109) (lf 3326211)) (node (node (lf 5435957257) (lf 2031823) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 8389402717) (lf 3408183)) (node (lf 720660063086346376) (lf 99517749035156) (lf 860233) (lf 3375461)) (node (lf 123705863938201) (lf 140750441922736) (lf 203417839222834) (lf 1884295))) (node (node (node (lf 40133315338245) (lf 12214460470) (lf 40133315338245) (lf 40133315338245)) (lf 1044931881915957412) (lf 1695943) (lf 3211535)) (node (lf 10403094675) (lf 26941055115281) (lf 6510338139) (lf 3440961)) (node (lf 120409073868947) (lf 9076653868811560468630) (lf 109412288176133265261609002) (lf 3359091)) (node (lf 11476967587) (lf 598085) (lf 1153058410315186392) (lf 13892780056))) (node (node (node (lf 110512261177481) (lf 12885450816) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649251) (lf 14698569875) (lf 3522841)) (node (lf 702645114753925252) (lf 864788446912544912) (lf 1585320401323032608) (lf 3244363)) (node (lf 1302559) (lf 68723570860085) (lf 8389501005) (lf 3359103)) (node (lf 2751766533) (lf 12101532526851584983048) (lf 16980598971) (lf 15033663584)))) (node (node (node (node (lf 1597587) (lf 102266124582956) (lf 1597587) (lf 1597587)) (lf 100616656707747) (lf 1794255) (lf 141304224555201)) (node (node (lf 1695889) (lf 16913031292) (lf 1695889) (lf 1695889)) (lf 792728653582860428) (lf 6376087579) (lf 3309867)) (node (lf 18143619768329) (lf 12550824083) (lf 1603340847951921220) (lf 3359067)) (node (lf 53328528744465) (lf 860289795624386718) (lf 7449944113) (lf 12483354682))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920688686960707141640) (lf 15906513101) (lf 3482023)) (node (node (lf 10805715085) (lf 16644833376) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 123709890977949) (lf 3522871)) (node (lf 972865490711134344) (lf 30239992635415) (lf 136904835915977) (lf 3506533)) (node (lf 106113677861009) (lf 140750441808032) (lf 2056419) (lf 16912539772))) (node (node (node (lf 40134926016521) (lf 16644489270) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915941000) (lf 5436448841) (lf 3326223)) (node (lf 12013723795) (lf 35737416572945) (lf 778331) (lf 3547567)) (node (lf 88521223397517) (lf 11585104749883086422042) (lf 16846282987) (lf 3539315)) (node (lf 15235113123) (lf 112713432342661) (lf 140754200363224) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 13893107776) (lf 1155085) (lf 1155085)) (lf 1053944579064422562) (lf 2785348) (lf 3326235)) (node (lf 1237015) (lf 3959857203) (lf 141302345441489) (lf 3178833)) (node (lf 2080595991) (lf 68723839311917) (lf 139104127393965) (lf 3473791)) (node (lf 95119098552483) (lf 128107132035271) (lf 1711436586065690716) (lf 94569274638376))))) (node (node (node (node (node (lf 286739) (lf 11274838056) (lf 286739) (lf 286739)) (lf 99517145063557) (lf 8560262142083443769540) (lf 141304224768221)) (node (node (lf 112710479126669) (lf 13422362691) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238057828838834188) (lf 22951804950) (lf 3309863)) (node (lf 2080579607) (lf 3691405331) (lf 9445746397716005126304) (lf 3391829)) (node (lf 12819112095) (lf 106115691405495) (lf 1957999) (lf 1277959))) (node (node (node (lf 2483101701) (lf 11543371820) (lf 2483101701) (lf 2483101701)) (lf 127005338427555) (lf 1053962173398220994) (lf 3162371)) (node (node (lf 1695919) (lf 16644636744) (lf 1695919) (lf 1695919)) (lf 1062946280693858444) (lf 14967070875) (lf 3375413)) (node (lf 153933775577096) (lf 169328817643570) (lf 9076870068535266394310) (lf 3318163)) (node (lf 88521357631641) (lf 1441187618913386528) (lf 1657385143260479536) (lf 13422362631))) (node (node (node (lf 1122439) (lf 16644472884) (lf 1122439) (lf 1122439)) (lf 10920940892388331913224) (lf 8707854109071898083468) (lf 3211529)) (node (lf 11879587985) (lf 16040583343) (lf 139103053652125) (lf 3195197)) (node (lf 1270064574955216914) (lf 1396146124410372118) (lf 136355079848104) (lf 3375473)) (node (lf 1335331) (lf 1614019) (lf 1126035161941164210) (lf 100065759117336))) (node (node (node (lf 92918464454789) (lf 109963645616186) (lf 92918464454789) (lf 92918464454789)) (lf 10994520702001000833058) (lf 101553310987325458780586000) (lf 3277079)) (node (lf 86321931657363) (lf 106114751783085) (lf 1843297) (lf 3375433)) (node (lf 121506840682645) (lf 1126004372998078618) (lf 8389501035) (lf 3375485)) (node (lf 2751766563) (lf 12027628456416746422278) (lf 8389615675) (lf 12483526714)))) (node (node (node (node (lf 1106053) (lf 13892911144) (lf 1106053) (lf 1106053)) (lf 810742502000967812) (lf 8560262142083443769480) (lf 140754468831452)) (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 130304007577771) (lf 136904298930329) (lf 3424553)) (node (lf 84022336846697872777953286) (lf 12550840499) (lf 876643) (lf 3539285)) (node (lf 12819095703) (lf 106115691372703) (lf 7449960495) (lf 11543085063))) (node (node (node (lf 9463472261) (lf 16644407340) (lf 9463472261) (lf 9463472261)) (lf 8486285992611741450374) (lf 5436448781) (lf 3252619)) (node (node (lf 5435957261) (lf 1884239) (lf 5435957261) (lf 5435957261)) (lf 7449485359) (lf 6510321755) (lf 3506485)) (node (lf 119307280507017) (lf 99517816152213) (lf 9076870068535266164902) (lf 3490145)) (node (lf 123708011454623) (lf 141300197744801) (lf 1007715) (lf 15033171975))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 128104447385737) (lf 778319) (lf 3260685)) (node (lf 1812127763) (lf 3288719401) (lf 1135028616763637916) (lf 3350935)) (node (lf 102814874558611) (lf 1107989974220161174) (lf 7449960547) (lf 3482023)) (node (lf 6644097059) (lf 1613893) (lf 141303956300009) (lf 13087473688))) (node (node (node (lf 110512261111941) (lf 15436562490) (lf 110512261111941) (lf 110512261111941)) (lf 102815948431523) (lf 123709085524113) (lf 3424537)) (node (lf 99516339658901) (lf 106114751766673) (lf 1585320401457348688) (lf 3490121)) (node (lf 990879889489084556) (lf 35738222026797) (lf 892973) (lf 3473789)) (node (lf 3020234789) (lf 44535120453701) (lf 8255266875) (lf 13423050824)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 1679555) (lf 25636487262)) (node (node (lf 1187975) (lf 2031683) (lf 1187975) (lf 1187975)) (lf 97318390243469) (lf 1794139) (lf 3162411)) (node (lf 711652314142883974) (lf 12282388643) (lf 15772442787) (lf 3473751)) (node (lf 53328528793625) (lf 864796144299327646) (lf 131407076245678) (lf 12214255623))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 100344827939109294114897932) (lf 3350935)) (node (node (lf 3288604689) (lf 16912449615) (lf 3288604689) (lf 3288604689)) (lf 11879702695) (lf 8389369933) (lf 3424567)) (node (lf 7969714099905612644488) (lf 99517749035156) (lf 860201) (lf 3391845)) (node (lf 106113677893777) (lf 140750441922720) (lf 2056439) (lf 2031623))) (node (node (node (lf 22541666164741) (lf 13893025846) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 1827023) (lf 3244303)) (node (lf 12013707411) (lf 3288703017) (lf 794719) (lf 3473729)) (node (lf 981871590655615122) (lf 1531963) (lf 16040960235) (lf 3391859)) (node (lf 15235063971) (lf 4899512325) (lf 140754200477928) (lf 123155503644696))) (node (node (node (lf 110512261243017) (lf 13087801408) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 119860928987282) (lf 3195163)) (node (lf 810733705035423890) (lf 864788446912512144) (lf 141302345490641) (lf 3260747)) (node (lf 2214846491) (lf 68723570860077) (lf 8389500973) (lf 3383707)) (node (lf 29140078338053) (lf 12101532530700077023240) (lf 16846250171) (lf 1884316)))) (node (node (node (node (lf 1597603) (lf 105564659515436) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 1925327) (lf 141303956119745)) (node (node (lf 1302663) (lf 13422420040) (lf 1302663) (lf 1302663)) (lf 1062946280693907620) (lf 12765696389844770185242) (lf 3326251)) (node (lf 1261025489527685128) (lf 6863008549520194945170) (lf 1603340847951921188) (lf 3490139)) (node (lf 53330676293657) (lf 1581121) (lf 7449747505) (lf 12885426183))) (node (node (node (lf 73735) (lf 12080242740) (lf 73735) (lf 73735)) (lf 10920940892388331929636) (lf 15906480325) (lf 3514795)) (node (node (lf 11879456909) (lf 138553498501216) (lf 11879456909) (lf 11879456909)) (lf 12819226795) (lf 139103053766813) (lf 3359035)) (node (lf 972865490711117960) (lf 170427993702438) (lf 136904835915945) (lf 3539301)) (node (lf 123708011454617) (lf 1597507) (lf 2056403) (lf 10470227992))) (node (node (node (lf 40134926082057) (lf 138550679928886) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 6510223437) (lf 3358995)) (node (lf 14161207443) (lf 4362477609) (lf 6376087583) (lf 3211591)) (node (lf 121506840682651) (lf 105015911211163) (lf 16040943787) (lf 3252619)) (node (lf 8338730055520019054755) (lf 112163609419970) (lf 2056315) (lf 11275567144))) (node (node (node (lf 1206988890464952324) (lf 123158187999296) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 1417261) (lf 22817767492) (lf 3178785)) (node (lf 17044108140563) (lf 3557187619) (lf 141302345375905) (lf 3211601)) (node (lf 6375596059) (lf 68723570810925) (lf 138554371817676) (lf 3506559)) (node (lf 99517145063587) (lf 128107668906183) (lf 1711436586065690684) (lf 98967321215016))))) (node (node (node (node (node (lf 548883) (lf 13087604776) (lf 548883) (lf 548883)) (lf 99517413499013) (lf 7969930299079227113608) (lf 140754468946156)) (node (node (lf 112711552868493) (lf 13423370312) (lf 112711552868493) (lf 112711552868493)) (lf 90673421238059478307602444) (lf 188022797156374) (lf 3326247)) (node (lf 3691192343) (lf 3959840803) (lf 9445746397715736690848) (lf 3424597)) (node (lf 10671579287) (lf 106115691405487) (lf 909419) (lf 1278087))) (node (node (node (lf 4630585349) (lf 13892943916) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 1679437) (lf 3187075)) (node (node (lf 927837191354318982) (lf 138551887888456) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 14698569883) (lf 3391797)) (node (lf 84122774184073) (lf 169328347856932) (lf 9076870068535266394278) (lf 3375457)) (node (lf 106113677910173) (lf 175926222913568) (lf 1657385143260282928) (lf 13422878792))) (node (node (node (lf 1237127) (lf 138550545711156) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 1695823) (lf 3326217)) (node (lf 14027202705) (lf 8781505959783715651750) (lf 1135030266232520908) (lf 3244349)) (node (lf 1270064576834289691) (lf 105015642841239) (lf 1925227) (lf 3408241)) (node (lf 2617548835) (lf 1630403) (lf 16712130791) (lf 102264782405656))) (node (node (node (lf 110510650499205) (lf 12482895930) (lf 110510650499205) (lf 110510650499205)) (lf 10994736874783114616866) (lf 123709085556937) (lf 3326231)) (node (lf 99516071190675) (lf 106114751783081) (lf 53332690051153) (lf 3408201)) (node (lf 121506572181645) (lf 1126004372998013082) (lf 7315742765) (lf 3391869)) (node (lf 3557072931) (lf 927851487757353094) (lf 1007723) (lf 12886179904)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 810742502202318980) (lf 8560262142083443753096) (lf 210014909087838)) (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 95119232770189) (lf 136903761928345) (lf 3457321)) (node (lf 100615582834835) (lf 12148170915) (lf 811043) (lf 3359063)) (node (lf 14966841503) (lf 105015911309487) (lf 131407411994799) (lf 11543830572))) (node (node (node (lf 10000343173) (lf 138550008840236) (lf 10000343173) (lf 10000343173)) (lf 8486322024707362447494) (lf 6241755205) (lf 3285391)) (node (node (lf 2214731785) (lf 1884367) (lf 2214731785) (lf 2214731785)) (lf 7449468971) (lf 8389369947) (lf 3522869)) (node (lf 119307817394325) (lf 12148162724) (lf 9076870067985174806694) (lf 3514795)) (node (lf 88521223381137) (lf 141300197630113) (lf 1007667) (lf 15033491552))) (node (node (node (lf 13745036271621) (lf 13087719478) (lf 13745036271621) (lf 13745036271621)) (lf 128104984289417) (lf 909391) (lf 3326221)) (node (lf 1234013787435221011) (lf 4362477615) (lf 1135030266232406172) (lf 3375425)) (node (lf 120407060603027) (lf 1107986125593821334) (lf 7449960491) (lf 3506545)) (node (lf 6644129827) (lf 5167980613) (lf 141303956299993) (lf 109961363914776))) (node (node (node (lf 92919001391241) (lf 16644522042) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498147) (lf 1008921229322191048) (lf 3473689)) (node (lf 99516071190661) (lf 106114751733905) (lf 1585320401457348640) (lf 3162443)) (node (lf 990878240020267148) (lf 68723839311931) (lf 8389501005) (lf 3506557)) (node (lf 29139809902597) (lf 40136939708425) (lf 16980599019) (lf 1278031)))) (node (node (node (node (lf 1335431) (lf 98967589650476) (lf 1335431) (lf 1335431)) (lf 10846892702916925472774) (lf 1794253) (lf 141304224751841)) (node (node (lf 1302673) (lf 2031811) (lf 1302673) (lf 1302673)) (lf 130304007577765) (lf 6376104027) (lf 3195179)) (node (lf 819742003734659206) (lf 12282388627) (lf 6644342821) (lf 3490135)) (node (lf 53330676293663) (lf 864796144299262110) (lf 7449976913) (lf 12214919222))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 14027432133) (lf 3416479)) (node (node (lf 5436088337) (lf 16913129596) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 12839492374438441861196) (lf 3473719)) (node (lf 972865490711134356) (lf 12148048020) (lf 7047028777) (lf 3424613)) (node (lf 123705863938193) (lf 1153027620231053472) (lf 2023651) (lf 2031751))) (node (node (node (lf 40134925950981) (lf 123157516910646) (lf 40134925950981) (lf 40134925950981)) (lf 1044928033423917192) (lf 1958095) (lf 3260687)) (node (lf 14161191059) (lf 4362477613) (lf 6510338079) (lf 3506497)) (node (lf 981886983952621714) (lf 11585104750433446281258) (lf 15906726115) (lf 3424627)) (node (lf 11476983971) (lf 630853) (lf 140754200477912) (lf 15436283928))) (node (node (node (lf 6198790635083801870468) (lf 109964048269376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 22817767492) (lf 3244315)) (node (lf 810731505810817156) (lf 1466419) (lf 123709890961569) (lf 3342667)) (node (lf 2214846487) (lf 35738221977645) (lf 7315497005) (lf 3408255)) (node (lf 3557138469) (lf 12101532530700077006856) (lf 16846119099) (lf 2031772)))) (node (node (node (node (lf 873787397950718084) (lf 11543273516) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 1794243) (lf 141304157634784)) (node (node (lf 1433735) (lf 13893173320) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 14967087323) (lf 3391789)) (node (lf 153933775577110) (lf 1482805) (lf 1603338648525766692) (lf 3195229)) (node (lf 53330676293649) (lf 35738221944865) (lf 7315529777) (lf 12886007872))) (node (node (node (lf 188423) (lf 13893009460) (lf 188423) (lf 188423)) (lf 89464347790445215167578120) (lf 15906611405) (lf 3547567)) (node (node (lf 10805715081) (lf 2031846) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 139103322218701) (lf 3391803)) (node (lf 1269787) (lf 170427993702422) (lf 128108608430249) (lf 3391851)) (node (lf 123708011454609) (lf 565315) (lf 2056371) (lf 92369177608216))) (node (node (node (lf 79791760533807327459983364) (lf 105565599039546) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438747504683) (lf 6510223433) (lf 3490067)) (node (lf 12013756563) (lf 3288670225) (lf 778271) (lf 3227975)) (node (lf 86322065875085) (lf 138001528610971) (lf 9224444023324234498218) (lf 3449251)) (node (lf 1351717) (lf 109964384813188) (lf 1024123) (lf 11544002604))) (node (node (node (lf 1207006482650996740) (lf 15436611648) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 33538393350181) (lf 22817767492) (lf 3211559)) (node (lf 30238247673875) (lf 3557187603) (lf 9445746397716005191888) (lf 3244369)) (node (lf 6375596055) (lf 11658900736126696767532) (lf 138554371817644) (lf 3539327)) (node (lf 99517413499043) (lf 119310502125705) (lf 1711436586065559612) (lf 100066832859176))))) (node (node (node (node (node (lf 548899) (lf 109962437656616) (lf 548899) (lf 548899)) (lf 810742502202319010) (lf 8560226109437932765320) (lf 140754468946140)) (node (node (lf 95118293049477) (lf 1695811) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 136904298930377) (lf 3375401)) (node (lf 3691175955) (lf 3959840787) (lf 9445746396616225063072) (lf 3473749)) (node (lf 12819095707) (lf 106115691405471) (lf 7449960495) (lf 11274616839))) (node (node (node (lf 4630618117) (lf 123156845821996) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 5436448837) (lf 3195139)) (node (node (lf 1187857) (lf 15033172047) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 9224371956933029675162) (lf 3424565)) (node (lf 119307280507029) (lf 1387141674136125476) (lf 8781695141208057757862) (lf 3408225)) (node (lf 123705863954589) (lf 1441187618913386528) (lf 1657385142991847472) (lf 1695751))) (node (node (node (lf 1368199) (lf 102266795671606) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 663631) (lf 3178765)) (node (lf 7674638256168252833928) (lf 1450033) (lf 1008927827197264028) (lf 3277117)) (node (lf 87421711769747) (lf 855784546461073558) (lf 7449976939) (lf 3441009)) (node (lf 2885984291) (lf 1728707) (lf 16712130743) (lf 105563317338136))) (node (node (node (lf 92919001325701) (lf 13893058618) (lf 92919001325701) (lf 92919001325701)) (lf 10994736881380318601250) (lf 114912724066449) (lf 3375385)) (node (lf 99516339626131) (lf 106114751766697) (lf 53332690051105) (lf 3424585)) (node (lf 720662262378037388) (lf 1126002723126591642) (lf 1024109) (lf 3416479)) (node (lf 29140078370853) (lf 1035941177349128326) (lf 1007707) (lf 1278019)))) (node (node (node (node (lf 1335429) (lf 15436415016) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 12175328519692063703106) (lf 25636585582)) (node (node (lf 385041) (lf 1884227) (lf 385041) (lf 385041)) (lf 130303739125925) (lf 136354476007624) (lf 3506473)) (node (lf 100615985504407) (lf 12148170899) (lf 15772475619) (lf 3408215)) (node (lf 1318945) (lf 105015911309471) (lf 131407344877774) (lf 12080021511))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 5167947789) (lf 3293443)) (node (node (lf 3288473609) (lf 2031695) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 6510321741) (lf 3359031)) (node (lf 119307817394313) (lf 12148162708) (lf 1908841) (lf 3539297)) (node (lf 106113677893785) (lf 106115624206496) (lf 811059) (lf 1884167))) (node (node (node (lf 22541129293829) (lf 109963377180726) (lf 22541129293829) (lf 22541129293829)) (lf 792726454291169416) (lf 1712335) (lf 3162383)) (node (lf 10134659219) (lf 35737416605737) (lf 1826911) (lf 3408193)) (node (lf 120409073885339) (lf 1107989974220062870) (lf 7181459499) (lf 3539313)) (node (lf 11208532131) (lf 5167980613) (lf 141303956185305) (lf 10201194520))) (node (node (node (lf 110511187435657) (lf 138550948364346) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 1008921229322190992) (lf 3490073)) (node (lf 99516339626117) (lf 797232803100295312) (lf 1585320401457250336) (lf 3195211)) (node (lf 990879889489035404) (lf 33539064504365) (lf 8389500973) (lf 3539325)) (node (lf 3557105701) (lf 12101532530700077023300) (lf 16980599003) (lf 1695900)))) (node (node (node (node (lf 1335443) (lf 100067101294636) (lf 1335443) (lf 1335443)) (lf 10846928735012479320070) (lf 1925325) (lf 141304224751809)) (node (node (lf 1433745) (lf 16912449603) (lf 1433745) (lf 1433745)) (lf 130303739076749) (lf 6241869851) (lf 3260715)) (node (lf 1253401) (lf 12550824099) (lf 7046996005) (lf 3539287)) (node (lf 35736342700049) (lf 864796144030826654) (lf 7449976881) (lf 12482723847))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 57727112224777) (lf 14832771277) (lf 3449251)) (node (node (lf 9731940489) (lf 15436873824) (lf 9731940489) (lf 9731940489)) (lf 16040468655) (lf 139103322218715) (lf 3506487)) (node (lf 972861642219094152) (lf 1499191) (lf 7047028777) (lf 3457381)) (node (lf 123708011454621) (lf 1153027620231053472) (lf 2023603) (lf 16912449543))) (node (node (node (lf 22541666230281) (lf 15436529718) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957384) (lf 1712209) (lf 3293455)) (node (lf 10403111059) (lf 3288702993) (lf 6510338079) (lf 3522881)) (node (lf 88521223397525) (lf 11585104750433446281242) (lf 15906726059) (lf 3506547)) (node (lf 15235080355) (lf 565253) (lf 136905708339416) (lf 16644243480))) (node (node (node (lf 7379454313395251101828) (lf 12885549120) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 2785372) (lf 3277083)) (node (lf 810733705035423876) (lf 3691421747) (lf 141302345474257) (lf 3457357)) (node (lf 6375612447) (lf 68723839311925) (lf 139104127639725) (lf 3441023)) (node (lf 3557072901) (lf 128106595147973) (lf 2072701) (lf 16912711804)))) (node (node (node (node (lf 1089541) (lf 13087637548) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 1925315) (lf 141304157438144)) (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 1062946280693907596) (lf 14832853203) (lf 3457325)) (node (lf 153933305790472) (lf 33538661834789) (lf 1603340847951675428) (lf 3244381)) (node (lf 10625612834976808763408) (lf 175926223011888) (lf 7047094321) (lf 1105987))) (node (node (node (lf 319495) (lf 123157382692916) (lf 319495) (lf 319495)) (lf 10920940888539839889416) (lf 14832738445) (lf 3383707)) (node (node (lf 11879456905) (lf 16913318012) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 123709890863261) (lf 3440955)) (node (lf 50031738707987) (lf 1396146124410372118) (lf 136904835670185) (lf 3457387)) (node (lf 8264866511433774596240) (lf 581699) (lf 1859795) (lf 94568200896536))) (node (node (node (lf 79791760605864921497911300) (lf 12482797626) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438613270563) (lf 5436416017) (lf 3522835)) (node (lf 14161240211) (lf 4362477585) (lf 123160269275294) (lf 3260743)) (node (lf 121506572230805) (lf 855786745484361882) (lf 1941613) (lf 3187075)) (node (lf 24741763391523) (lf 112163408068740) (lf 8389615723) (lf 12080873524))) (node (node (node (lf 86321394720901) (lf 16644571200) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307651620) (lf 22952001606) (lf 3227943)) (node (lf 1677910035) (lf 3959873587) (lf 8302034753247350751392) (lf 3293521)) (node (lf 10805829787) (lf 11658900734477227950124) (lf 130307833036972) (lf 10200743943)) (node (lf 99517413531813) (lf 128106595147913) (lf 14020088513050138345532) (lf 102265856147496))))))
set_option maxRecDepth 524288 in
private def p2266781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29239bc98f0e6d19c62b385fa8cd71d74335463d8c7a19c2328c65101212936068815491a306240aa463f8c7e04144684a4b8a72174231cc6390d19292604886f90ebe193a523c579142529161108348948716cc520c6170ba528fe0e7893291d716f42d98017019e23ac1a682bf069528f621c84370c1528ee067832e94732394121468b8eba1a2a51bc93109e12396472868a946b117427846f18de2103a519c19b14630b6c02d8243145f048c488c68d0e9619b2381c9110e05287e2f685b90b66148c50f8528945b14fc515c48d0bad139e273811c94530f44298851e944f066c08e4a1181ae2842512c3d108f1288e24585d49443185c3054a1f8582164250ec08302d5286e0d7860b088205ba50cc4cf0a05285e10c8348942b07a412146f386d60e7a316c40f0c5a1bca509c08b054528460c281548cdf1cb43374a0f91ca19aa506c5a707de160c1f0852c94130dbc5044a0b84de0a82504c2f9120d281e184834c940b14dc22e83f2876f025c1758399076d280e2f18a018bf623cc1cf49ff807a00fc19f49fd8a3616ac2fd491f8b5a247a386c7730e190836188838306c5081e103800f041927ee1bd832093f30344250815293ef030c05249f5821e02924f9c8ff13c927c62ac85c28ddb030c15b80a48c4b1894376840e93df134c30949ed85f20da419049eb85be27a623085a893cf0f9c29e83e493cb17742fd49e385f20dc44f0c32711fe17ea2a5c5530b220b0c15e83608a8f151c2a5851893bf17a41aa49dd8b5a18424edc5ab0b5a14744ecc8e10641275e0f7884293ab06bc0d8887a93a70b0415b825693971da4382c75d0e0926b617389ca92c716b42fe4635809e0294244c149071e0d8a027c26913590136027804d12c5014617283af057e095a026c04d091201443e680b1015a0094025801f0c6a1f5a377c6ef081d26b61c683608c6b14fc3e887cb135a121c23c86350fa527461b5886e939f0c2419749cd908e0dbc40b49cb83f2093a4e4c26b06cd264e1888149071e264a319c6330de9261e1c28986938f134c30849ab86c60d9c0c189aa938b0b8405249c38bd21dc6269863f0ee218424dec21d071a0d1a4d4c53f129d122605880ad00a20094025801f135212224afc37506d22062244c0f912be228c43f8489117211e431ac7030c6a1c9c4d7c4d309dd257e07c89af10ea262c44f84790e0618d4393895f1379270612b81cf04b126f64df89bd114926fe25884f0937b185c2e985b30c0e12a427849bb8e120c924dcc383069526be29f89ae936f14fc4d947098d5618ee31d870908f126d61bb87d89367171c2eb49b186ea0ddc41649a9815e02b401289a8935f12344bc8989135b26644b249ab857602924d4c4790e0618d436783a4933301244cc49a78a72203a4d2c1fd0665268e4ab83289343088412a494b8916252a36fc7410dbd267e2ee899d8ae617ea4cdc5e30bf926662eb89978b8a0f9a4cac5c5117d264e1a589918b660d8a4bbc28512ee17ea4c7c74b0ed5263610c83130699262e0dd848b027126261e183c50811261e1c380a4930b1cdc3a5870692fb08744be8389130716dc1a74981856a25fe0c180a492fb0e241a3497b8c721aa24bcc44f08a2102a4a4c48d129125de3b5869f8e961a7a4bac2e5014925ce2d4851f12e31d14399c7670e6525be12c8257039e082a4b6c1fb065925ae17f833a92d30c344b3c1fd065925962058409086a0f7a4b1c04d0f7a01444038963101e14e44084963902212342eb89618b8a203a4afc53b114125763b086728d3b1d9c34e46378c6e1c1423c495b8a7a14fc45e492f925e1c0a4acc30f01ca0cba4abc8cf0d9d25563b0869492a71ccc31a87450b512546185832c929f12342ec494d890e252e30a85d89293185c2ec47358eba1cd2430c8610f3200724a3c6370e0a11ea34bc7410d2d122624481bb0271251641988450c2e210a340c7410d01247e48f839e9287171c2ea4941924e1c9249fc5b30ba924f6187832e927723b434349398b6e0cba49bc11d0d5f1abc3b98666926b024420786510ec21bba499c349069a062c08949318daa1cae396872a8ecb1d94497c7670e4d24b647887449257249c3a1491f8c1e244e48987708daf1b5c48f86108d7318f435c49298e62249e3b98770924b0c241a549238be2170a490c4d309d9247e31e877c923b1ddc359c75d0d65246e1848221069214a4295850f0586164248cc481122f1ddc388c75d0e2124562af860492271dcc36646ad8c7a1ab2352c6a512231d9c334490f91fa1aaa3a8c7510b612436048805f0c9e1d7c320490b81020a8a484c6e10cb302443198658920f079c190490586f607d41904903835606f4052490183de0c8247fc6a70ed123f631d870891f70be419148f98096031a47bc2a3053e074413c48f5874223ce36788f18ece1d92477c6cd11db1dcc35748eb803a08ac067834c91d30034473c017041123963ae86d091c7002404886270ec21942315c0090c5318ac31448e18d52237e3a5873691bb0bdc19148db8c7a1b5a46cc7670e05235e1ea88d58012103c314875b0de1132e21084ca8d4f18dc35348d38bc617ea468c6af0679233e3b386a4919b0d6c14f41a7836a069c05248cb90c623261e88474883f107c00e48c7820a120a26ac10909aa1202462c86d10560dac461c2d5073d) (ReplayFast.packedGroup 6 0x2c06476899695ff0b4c2d44afd8d161d1a57dc5e90c212be63ee836b0fc52bde17f8af594ce0e7a579c10502392bc630b8aef87660ee415a8aed87322bae04a82ee927f24fc3034ae983d6090a573c2ff04260cea572c8091006238a571c18501ae0452570c08105312b7e0f28add9116229c3d588e295b30e0c56d83af05c6263c0878ad895b70b9c1d74ad986220d1c1a585b30b920d84135822a94c709ac314801a93cf0c64563801893c70bac4ccc46b018d264617b87cb0646246e46786b091d717d4253489986320c5c20e489585220a3c01c489185f60bf4315488d82920e3c1af406380c6031a444c2e305d62132442c50b0d2921ce2db8990909b261c052814906bd20de25085f502a3054440fc31706cd201608a81308fd307bc3ed47cb85ee0cf23d0c2f7067505462fa841d02a21e7e18c83668a4f149c2da852a82a3054420e478589a62a423c0c26904d61b2c052477380321d223b3c5c912351d8600988ea8ebf178c4f1475d88a2266200ec7ad00391d5e3dc87568eab1e043aa47538f6a1d4a3a5c7950e951d263ce87488e831e443a0473f8f621cfa39ec7850e791cb63c4872c8e471e34391471d8f4a1c723adc45113cd108e3d48422878b01241e243bb8f3e0eea3acc2c314c511ce228847287cf11441f343e588a20f92365c7a90d950f8e22483bf07c5108e3d084228037006c21140118022108a00cc01908450076446801c8eaf226400e47558f9600723a9c89500391d2e426801c8e9321cc00e4741906e007239fc89100391cf63f4801c8e5b201400e4723903e007238ec88500391b2e444801c883b107400e43c5878a00721ddc3bb00390f1e1e3801c8827104c00e43c987920072318c6cb0c611b2636586c88d371b2c34d46858d961a1233cc6cb0cf1199636586648c9b1b2c32646458d961912048c7230121002639180088dff1c8c37f464b8e82192a33fc75b0cfd19863ad86608dbb1d6c36e46ef8ec21bba313c7610c4d1b663b0871c8d871d8436146498ec21922327c75f0c9d1a4e3af8692819b1b6406646918db21a42350c6d90d411bde3ae86f68dcf1d74373465f8ece197a32ec7670cb91af63b386bc8cb71cb432d46538e5a194a38ac72d0e291bae39686ea8aa31d2c2a844338e9610ca38dc74b0e911ba63a586e889371dcc24d46578ee6195a2d8c7570b611c663ac85b08def1d542d8465f8ea616c22a8c73f0aa1197639e855089371c6424d465b8e36126a219c6f70865033632f80cc8caf196c06646538cba0332048c6570121193e32780908c5f194c04840098c5e0022318c6310011298e2a98590946714dc51948eb803223aa518c03d14c5262629b8a30876f02541db4635862218d22a5c4550a9525964c48964921b00ec4864a1b8986286a4ccc3c51331282e2bb8a0a93cf0f144f3404f8622013a4dec3111379269618689a4932f0bfc19e4217807e085a085c03d0215085601f821480bf00ec02f405d807601721f1c04107c5118e2238462924b171c49246ed88aa1bb2239c3c5132d01de021807680eb010c03a446f889e11ba236c44f08d9044e0228112822b011408a422d808e08b2115c047045508a6023822887b70f1c23943c387860f6a1eec3c307b9163e22a858e8b2311542c8459388aa164a270c45309c1137e22984de87cf0f141f343e5878a0f924fcc15f13f12b5e082848086cb0d9404846278c4e002256ac063049d2b4e35e87670ee92b462d085a90b0a0b7449a46c18db21b02567c6a30d771dcc35d498181862602566c5af0a352b2e28d85af06491d4617480a48d2b1dcc3a8467584d60d82314c5f306c10e4e0a180090c5219d21c8c393013e0e42319c35b0531103e132840f0c661a6a339c7610ce61a54001c1430006099221fc43d087e0a7a54fc867153d2b261888ac78be609bc1b04ac583de1ef2561c3710fc52b0626e84d9126919ee33d809087d713ac1f5847e833f02440cf867b8c9e1d7c33d4abf812e02541cc4abd88a6113c28246558bba17f21b2c7410ca90d7e1b285bd06bd2aee21e84c49573134c4344ab78102059a1efc3c307bd2ad602581368d1b0c94346823a9567021c10082a095631154228852a955f2a0c0704aad8b06183a555c0e902752aa61c5838901492a9e02380490a552a961768974954701b406344cb882e132a550c4210989133622e85a88993133420a84c8953f1e640524a9d83f209ac14c4a9b84d6076a54cc14b02d12a5e0388256952b0be41b8832695271da42fc4a918bba1842547c081035a05ba311c75f0c460022546c2a906752a2e15485a2951301cc12b4a8781f20f842414a85891a14fc039840c8dc70fbc23f870d0dc52a0e0b48167093e10fc2624a81864629fe48784768deb1bd42074a7d86160cca53dc61f0ba929e60f78533048529de09186a5064529d617c8369064529ce17b833e92ff0d341a582bf12fd091e1a382470661272e53489cb0bf929c62f9820c93370dc44cd4a6f88c202bc2d44a6d87a211e44c2851894d7123429f8073081129a6258847694cf23bc5274a65809629524fdc2f713f5298e08080fd11c5280e1b68a0294c307bc52fc2f7064929761b888fa94b71c34343497b86521a364bd868c94b317fc52bc9cb08ed2956107824094a717ec49685a894a308644994a4f820a0cf24c7c2eb05c6)) (q (ReplayFast.packedGroup 6 0x1b7c1f1853708ba13bc2d3819d0b1218ba5b0c0c9060e032c3aa835706d60cb410287be960f161437740dd8a72175a001c0dd00061f6443788c116c22c1a5a6c2ff16992df631786dd07c5139e08286a30d561c3433788fd09cd2c56373874689cf2b5c2738476960f21bc2f482ff162a17a45838501099e184448b8ad6960f121c5834b619182220417f85e90c362c565b088ba8007037419b800310ba21b430b8b2116292dee2678ad6963f004458f4b7988ae16a25bbc5390a49000e06e800316f21f5c5b288b90bd222c417f86070c1617b42f78b110872140c2678b7696230044588469991621a62594c8b110561a6657b8b2884cb02441b286990cee09940a1835896f31f5c43f861916ca22e25bbcb710c212dd626884d712692dce02b819902452dc63be86b9149d2db602d853704852d5e091811d00ae28c2001c0dd16ae2db4001465781fa195a5b7c6b1149d2db617f8b6b969a2da60f78324966f04144c8400380062cdc19b8af096c7006c00c80110e812cde0018b6510f62d8c17f85e9149e206c16986b50d661c6c3bb8611099e1404281848708ae21d459b860a96cf006c00c80110e912d8e17f8b63161d2d9617f8b638bd22d8652786b30eee271a001c00316bb20cc4a28b45907a28843038af70aee15e42f78773803600643a0400384f6000c35ec60b0c0e16f41c083b9052a0cb21c0c6070bde182c2bc857710f22bdc00d87728007185c587838100060bfc2f48b5b10ee21c43cd8a4f0bd20bfc35886b70d662d8435e866f0eee19dc1ab861102f612645a2400385fe17a45ad88770f36064c0cc8365012219dc34c8a4f0bd21ac435986bd0eee0d5c4ef86110c1e12642a6800287030bfc30b85e916b62c3c43b879b16ba0e0417f85e916b621dc438879b0d8e293c5b0c6b70d661cac3bb86110c1e135c268858506ca18b42308b5f895e13c25aec19303320e04361865096b7084c2c4833b16b324743074b57866e1f1c30b8af515e12d564e186a2964b182c30385db0bda17bc1ab813d02d205ac0188441003203d257ac7d11649037606e886d15ea2d4e1b48b4b14e92bd606e886d05fe1f5c5a98af510552d4e06e88c110862cee3fa8969165e0cbc19a816f0b7a0a5c3044b2f81de039c3a940dd81ba0bdc59787d910de2d3453a4b2f85ee2cbc3e28b3b1642257c40c8b5186460b3c5a7c8cf0d9e0e7a590c86716412d3631f86a29697233c3678b4385b60e7a597c36916570bdc16d839f03d31b3c467832281bb07a4437884501ba20b459587d8962715ac51440dd8fee2d2c06e80e712d21d5a06ec169065e037418687568cdb1ba433641e983d22c4c59788670f8a2cec590caf716412cee30a886903360b6c59d4b2f965e1f045a18b4b810e03bc0b74b4392d22d1c3aa43d38a6e117402a83d307e92c9657b8b24965f2d0c5974b49907e25a400e8b47861e039c1974b438c2a0bfc13d8a4f0d621ad435b88ed0d661af431c86e90e2a1b343bb85e90c1e18442698b42968b050c07e811c968711342f487ab11160b6c2c48585074a06440cb80910cb21a643708b430dea041424183e300b614dc1e6845907e92d0e17f849906b2099410881c7167f14cc11d4b3988b624d2597c6070c16176c2f685ef0abe15e459c8af7165d2ce617f8453089e140c16d88a90336299a597c01900360b6c2998b2d0d6a23b4359871b0d9a1ddc2d483a50c22115c0cd84cf0a060072589cb130fc52c763678b1b91b211da589c7bb1626185417f8b1c8013002434c8264962707a43f78b1b15ef181c30585ed0bde15e400841e983d22bdc5978b1310612cbe5978b130f812cbe5958815162703bc0b7803306692bde3f18af70f75292e2e28a4a95ef2cac3ee41e995ee07a420880990142106441e808d02de05ac073815483d307a440c87c510620b3c589861510d2066c59d4b13859e181c30585db0bda17bc58f8439088205bc0b580e702aa0624281886903360e943668927157218420f4cb390f7e1f243bf86f30d9a249c0f48615167d07a637986cd124e1aec476836b05fe181c30585db0abe2cbc4cb8b31019605e40f48b1296732d0c30a8b389687181c30585db0bda17bc59688ed0d661b343bb86f30c22133c5a184390a062cd25a1c01900361c8a5a0c1dd06592cfe3e98b3d8bd2271a59dc3a50d9a23b44938a4f1572277259ccb3516021b3259bc5370abe16a259ac6f3104e066c599c2db07492cc6167836b165e0e7c09e86cf02d61a7403c8284965f0b3c1b5839f06ae1af436746f3859e1bca596c2ff149d2cae17f8af586d60b3c57a4af7866e2bda594c6070c1617b42f7857916212c5e17f8b17132d2c6e3fa8b1b0f752c9e3b886cc964b181c30585ed0bde15e4591c01b00321d5258dcb1b0fc52c86303860b0bda17bc2bc8b1f803600644304b1b85fe1fdc58d8615163b1fc40cd82db14cf299c1d24b1b8c0e182c2f685ef0af22c6600d80190e792c5e584833a961b14e44524af78fb61f743f087bb15ee2c343fa4b0984262c22586c7f7161a2bbc3f24b1590ba2bc44374b07960e229257bc2cf15f22bdc3f14b1385fe17a44ef83570c22097c1c9c49907252c4600d80190ea52c3e30b861510f52c3630b87e4961714e443e4b09842228c2583c05b160704145814b058d6e1c542414b01820a2c02581c11f0cce) (ReplayFast.packedGroup 6 0x239c5884bc3830a05aa473c425108622bc3d9889313ae14cc19286ab0d5219bc47e872b11be2dcc23c8a1d147e0f2c37a88e705a60b2c4158b750cb21fd404581930886115c27748e7864a1aac3378b730d521c6c35189270b6616f4346820f11ce04745e0c0f906992cee2778b318b36184a51fc5610a16146a50ec4ab08ed239e0c986590b12169c27486128ec316142b085a289bf1f5c2f4884305f222bc3d988930c12157c4eb8533064a1a8c35586a9124e19bc47e88df16e611e428d83d50a16143423b84ab0dea1a1412e82cb16ea184212ec3250d521c6c2d1868d055e085a042c86d010a181c2f688b10bde2c442ed85b310b20c2430586990abe20ac12e887f065e0cb401a876084bb07ac29986f30d9e1ccc28d85af16621fd2042c85904ba21fc04284de8ec31d8418487b511622cbc0e78349069a2aa45088a1c89bf0c24196832f0d7a00d426f876191ce03c226fc3090f6a2cbc0738a3e810b1864184832f065a00d43da88b112d21d4c06784df0b6617b42f786010ec20d341a58b11044e0ea4554808511ed137e184832f065a00d44b4875301a2035445886090aee15e414a8b11075e129c1c584de8857115c221425d90da0b6c2998b3b10560dac379856b03d61b3c36886d30d3a1ccc345871b050a09fc28f823b0b5210ac055825f04ba0f5c10b867d0c9201f25dfc51b047614241078524977b027c04a82f2977724ac2d14bb38586164235ec5c91179198600186610d792ebe31d851c969f064c08e4a4d850a09fc03e82610c4a191a517c3b9076627361c5898e8cc319845a78a2f175e273416382d30772206a4e6c661145e2d3c5d781ef139a1aa438d86390d4629345d94bb990c62e5629c886a949b07bc297823b041e2db4493852f0c16181c2af85b90b66176c2d18583149a17542438b94949b15043d283e50a5927361948325139a0be4305860710ba17b42f7857f07661f8c220838b02de29340b54bb39766181a5dbc817176b171c2e94bb38b66174a5b3c87916cd2ebe5178baf0a5e182c1c08607164215dc2bc85b90b6617bc17c8971084607bc1dc83b3058e0b8c175868d0b222aa41078451176314b44564baf87022eb65218606975729d446786cf07412c660088b18969f28bc16d8b5303de2c844af8b4f06512e9e01e803b023d28be30b8a2f174e21725d4cb0b10e92e9e17c8b0f174b07bc5aecb5506492d06255893494670f842c18522945f185416d8b410f2e217c432886915722e44081819b05b607bc5178a3300a6015c5ae862f074a16245d1c6cd1743249c3094b5d8dba224419286a30e1a0f8c23f4a2f945e29e25a0ca7506d22d3a50cc7330dc9239638388df0a391af6472800314322d0435e883316ba171c2e985d50c0e0ee41d985ef056a0bbc1c580c509c2140c2488b9f8a72210235eca1916821af45cd4b9d8d2218f45cb4b9b8b8e0c24305860715ea0cbc2f685ef006a15fc1048441002e073c078834d142205aa5a0c82f10922bc635e8af0943328644238831166b171c184879916422d0250cc661166a28625b1c83d16c52e660f5851a972f0c24120820f069a03e408f4b95892214e44e388b6966b0b6c30586070abe176c59a8773102a1bcc36686d3124e1c6c4e38611107e133c2808503090e115c41c85370b512cd630385bd0b8e0b6c57a85d50ba60cbc0ee852f006a2cd4368868b0476083c5a4c349069a062c0678112966b181c2de832f0c16157c16d8b350de6121c5a4805b04862e4e344873314512d2641087eb12d2039c38e4773907a181c2f785ed0c162bdc2bc8772966b0e9459a819b16921fc250cc60b0c0e176c2f685ef12e215e451e88170de61b344938b3d0c22286442a497190a6006c00880190e95239630a8617000619844b8884710ba20c44348ab905b614cc0cd83090b8e2bd40ee8b9101f20d3410783a511ca08ea5c8ca2709022e3e3868666964f0afc0e7822a92e3185c0018971109225142f4887d161e271c58784d30612171c30b877b0e2a120407c834b069a0afc1ca8225030e1f940b58af5065e00cc543c0e70e9125c64b885c50b8e215a4b8c66112e22a1c5934b8d857e08aa593c2db0c2a2c9c3668927167a22da543c2db171e2a1c5c5c1dd15e92a1e16d8b8f17162e3429c8309164e1b34368870d124e1a2c2f4860f0b0614cc11d820f069a2a1c2934b8d8c2a2e3444f4aad955a148a5c7c615107e2e362f484d30dae2c9a5c5c2db00b614dc12186390da62c9e30a8b35074a066c41f87f106122d24077832e95eb0c24196497185b6185442a819b0bd22c9c1d246638a4614a416085908cc31f143e186610cc62b1417c85c715ea1efc2e9836f13b225c43e649d98ad627645144b898d5a0c9a5b0c36905b62d825c3c60d170b245c23f497385a615ac22e8972970718c45c0c4ab095e1bd25b0cb4f13d9198e30b87c706d20b6c1cf86cf119e2b144f646618f861f04330866296830cbc19680350412005c51f46638b8e17541848b610fa6121c3e683d10cc62d045bfca290c7718ec39c4b618ba61754271849112e314e43ea46df8b5225c451446638abe182a330c7c30612171c3e286170c2a1f1c3e985e909a618443be877b0ef21b0438a872b0e36120423f80f906960d3415f839502e20b6c2f487c306121f3c3bf87d5044a2d8408586630cc2))) (q (q (ReplayFast.packedGroup 6 0x328e29f85d69943243c1914c9f831e04ea64ec71b0da5326e42e8c2d06e62a1e3f28a8710353266476833a99230ae464849bb9376048c33488cf11b20c9464bc02908f132560fb83249377008c01289ba8ceb0c5c33a4c938632052c1b14c61949e318456b4c9183aa09da647c1ff12a132360ff8af49917236423c4c8986120d22643c66b190b1b441d249b9862226e25d7c1ef175e16bc4dd4baf83de2eba579c70b0c7a2bca641cb1b0e4d320629f849081b3036408a4c7f80a6048a621c5ad0c1d27d655483490696089c4fa45658aca310a63ec10301fe238a63dc3010606189a63cc5f90bbe178437a4c778c1a31d649585a098e7279449685a298e307bc5a5cb4b065131be38d85a898db0ddc1bc883110321f8c5fe820503fa21845ff893c97332e642b98c6b91be1dac2fd49e18ace07bc4f04a338e1a249c23f8a330c19266e1b888fb11fe266a5ccc573173131a62e285290a460b06160822898cf11e4632c703023d15261ab80cb06aa0d5c2a481430cf21bd2631c56f05a6294a630c7150d6d317e49585a698bb1f745a38722988b1fcc0778c4498b71f84077874a98b3039c1994c578962315662385f887e7111c2248be9162a0fca629c6e90e0d3146187830d0ea526fe2308199137d313e25885f9189b1da43828a68950f0c2457a832f006a07f45434c4b95520eca5cfcb9f107131262b383d10bf618dc3b44c47928e1da2622c7f301ce1cfa485c2eb1215310e2858b98988302040b749e38102278a61fcc3f07410c16182850d0cbd0c1e183865e987f05cc1ab4c3d8a16146261dc2ff02020cf261cc6f10a1a18aa61bc7830fce24d261ac4dd126930ce2e48511044a14925fec32d066a0c3c1868bfc986323641eb8478985f0c3c3aa4c2d86da0dc44194c2b85b2065c1d34c298b0a183a613c17906ad30963f880e701de00722b6c4b30ada17e2611c0b50b513086187874a983f111c22685a0980314346004c1d974e2f7c49a4c1b8bde269a60cc70d090528560ef862b00a628520efc1df042208ea584c33b16120cf260bc1970c5d305602981f10485304e02b82170481021651f80850ad21bba608c5a30b520abc524ca4908c5303e45a801b002200643ab4c0d83360e82605c2db06d20e7a591c5ef0bda1f440088b2298130b441214c0780fa0a02602c5ed0bde2d8a1c0c3811035300e16982db103530060f1851a97ff039c5fec0ef10c12fee2f3861097f3015c0cb812296471f442f685ef16452bc62d48af108c219425fbcbdb0e4311dc216872097eb08ec011824097e7039c077875497e3189c31586510b0f161c3784bef97960bfc4254bed895613b25f5c03d007604825f4c447089a169a5f3c429084e11f25f2c3c70792170a5f1c447089613ba5f0c45b095e13aa216c477085a11e2390c62d0e4212d25efc3bd08f10b26164839e97bb17a45eb8bd902392f6e24a8476893712ac268849a97b317a40be861097af05dc3084bd5889a112c3064bcb87821a52592c5e9160f135c3084af18b52168c22d8b06959f17a4473c5890c1d06261eb8626810b28fc28f83d50ddd000e00187ff1026204404288e70ffa2f2c3de81890c16181c2f685ef134e15e43fc836b0d0106260cd880d0fb6182c30385ed0bde269c51e84410a0605ac0c484e0934f202c4d348e78ffe02143fe8bcb10022bc45e582ff0fb61fec405860b0c0e17b42f78acf06de1fe457b857911cd2b3e1918acf16492f2e3de86170c2a2004406819b17362f2c3fd4bd38bda18225e8c5830a492f3e4cb86af144d2f3637b877697971f6c340836b139b1fe44b489cd061e1cb45e4c0ef1757081419a49cd865a0cbc10289cc974b04142698b908d0317a417f83a10d9a23b435d8927132e0cec4ef83570c22183c07e8101055e072424c8143042a1a0433b4b9b86d22eaa042c7ff010a1fec5d287db0612202c5cd832f12d22bdc4e64bc789c612425d2c7ff0c2a2e944064bc586120dac57a832f0ff21f6c01a80e712d21cb25d2c3090b8e2cf4269877b0e2a120407c834d0fb62bd419781cf006a2736073872c810b02143de49a78022239e00d80190e59021604288010b8e239c53a86ab11fa17544d38a25100d269e53a86a3124e121c59e880c91cf0da430a88e7101902163c4880b0c2e28bc3fc8085176a0be44d3880704bb07d41e88709064d0216405878906de0ecc1dc89cd0ff1000e001808504ba230212fcb3d12260e8212ec85b04be09725b4c48701b9180610281fd0c01293622e83f50dca282646c8a2484bf0c242e387b904be1fdc57a8661865e073c01a860181ce1d5a12fc309069a28ec499425d90b621bc422825f0c02198435588fd117e097451288a50dff121c52546618f7222d45048a2f1059097e422886f04be18065a9888084bf21bc12f884489bf134c306425f8c36097645d82f917490216001866110da021430087d709be2934421860b0abe0be445886070d3217b42f7882b16d22c440f3836f0d52109431c869f0e3629e45b6827f0a66015c12f85a904ba118c37f868289bf180426f8a4d85a62ca226fc6010c16157c3eb884305f222bc44984df0d3217b44158b6913ae15fc1b786ab0d5214cc212866f11fa18e434f824316e628740298a4c91cf066c5d546018fae21644218b5310fe186445c82f91162137c2f685ef0c02) (ReplayFast.packedGroup 6 0x331443184871a0221a2662c53119de331459048cb87a214c41f485670962232c383870511be1da428c85ab0bf1258e52b89629a1b1c1423b496392c62a02685ccef1285342639a876913c9276e0f7851f13b631aa67bc53303de08ea677ccf710d2342467788629a1333dc43480f710de186c42e8c6d19ea2794683c7690e0a28922efc8f10ace17e22b1c5630bbe17ea682c19b1241340e2c48585126934062ee8c4e99ff249c5484cfd8a1e164267bc4e301ee21bc55c8cf719f71dd467cc8d914d133de07b8a9110dd33d607b856710dd14ae29d852a99e70b0c1ca4c5388fa314c1fa4c738dd60fd24bdc97b1951294e4f28c7314a61d8c2c4858508be11644938ac115210fae39583eb08e933c625887658bf21d942754cef8b8e2da44354ced90d203dc43785dd0ee133ae2b389e491eb23d44f24ce986f20e7a673c3130b9208941a84ce3931e0ec266dc45d09dd24de49b87ca989707a46064b358c2624ac51944e989d2169a578c59b16721794307495d8e1a1c443928777167510c636887290e8e1ddc1d28613138e06540ce85890b0a179c49a8af1167210c427549098d6e1c5424045a5869a03e448c8612879f193c323807c81ef312c42e8b3510d20f3c07b890912ba169426b8195166613bc2cf8ce30d9a0e92599c7250e5e249c46d86130b320e924aecb3515722cd44348be10e4e23642164909879e2cd4625885d10d213444848b3312ba1c92599c4ab09d525762f387709213134422e8ce310c61c9424687c503362fb22d2c3cf166a312c42e88690b4a2ae4431848d0f8a066c3cb885f10ca242437886dd07c611fc38b870d11b61c946558b3909dd24262f2858509be2e1c3be877b07c6236c39586dd195613bc230862e8b4b14c407b4141874a32742d240f781ee0f3c2e78b3518962174434879710be219466d8909032a066c0ce87c5091a218c22e8ce518be19444ae8b3302821bba62fc589059a317c3094ce5895e0f345f0892f925e11d20a0c5e7095613ac392870d093612040658140966717942c284df166328243ba4909966611742308ce30d9a32ac48487110eee2cc41d2490990c612343e2879710ca11fc24083e302062422671c45d10c612343e284610f2e2194386892708fe12040818cd599aa0f8a5fdc5e517f5335637086590b12184a599c4ef0e4a1cbc476870d124e236c66a858310d633946718b330ffd339629383e108fd338e1078221108e277419d4cd589de2e843924cab859a0e921e7cccb0bae32ac625885d05b62cd466585d710d221ac29c886308ba0f3c4d7c3a50daa1cac4d74bfb8bce24d21e7c8651896217459a8869032a332c2eb85f719c633542c48797033a21ac29c886308ba161416d852f10be0f3c2d4856917f51d362f389c6879f312c42e8b3510d206543cb8865033a117442f87450e9a1ccc39584d309d612a44e385db0b56179c30489350abe0f3c28c4ce385b61df43bc88db0d5a1a4438d83a5073e06540ce8ce314662ee2671c52f0f2e217c432858910d618bc32885390d86218c22e85a90ad60dfc0f78a7900aa22441924ce18ca21b0c1bf4bfb96ea2fec49a4cdf81d60cba66acab90c25330628785c29673118459c40f781ee2c863ff8a5b10d52c7e17b84e70645296e2e2853b0ba523be1d288ef0f9524c649883a49467117429b85a6920315ac2d148c985ee240207bc7e31192218c07b8a5b1466219c5908579163d28ce07b88c910c6296c625885d05b62cd4434857f087a21ac30385c50a7216e42ed85d109a612343e28a330d9a332252dc53318962174660884705b6154c2bb8555103207ac43585c50a7217442918525091a0f8410787c50476296c46348c981ee157c625885d05b62cd4434845d0a6e16a43a288d90e66232451484a903d6333659088189983171c660852f0ba53306660855f01ef03dc3f14cc18b8e174c2e38c4b10ba0b6c59a88691982206466687c50baa1234431845d0b522c843a284a919a93336625885d166a21a45dc819b05b6117402d85a90e9e18f40914cc1972a33044314cc983360e92660cc4b10ba0b6c59a886908ba16a43a2873303d628a265bc2430d0e1a2447687330a3616bc5274c4b9992312c655ccb90ffd312e6258cc90c2e2cd45dc822f07d215042488caa989733343ff8c4b091a218c6648617166a21a422e8cdf0e0e1c1446f8729196e33042b58819164212a455c84ea996f07740f781eb106220644b48cb70669337e6258cdd891a28944314cdb966a2ae2666ccc9197314ec4354c4b8c2e333207bc8670c16181425d84c3197103ce079800d01ed25d666c8c4b155206944ba83b099b306cc17683b899af165c28d4cc98c2e332266ac8d91195334e23b847f19a323643874ccf89ce298258fc4bb163d33362ea8ccb8b8a21aa59acb350c2a332643585c50ba5331e29a8cc587a22eba59acb3510d532f64c28474966b185429785c50a7214ec2ea88630ffe122c1e887c5197a2ebc02d8831166a211c661c10518cd33065148bb8997f1cec3488b6c997b13043f14cbb831e000a65cc5ed163d32de07680e510c132d6368839e9967066c16d805b190e048a658c481171e0472657c8ef074924461218911024132b630b85b70ba932ae2e285d499530b6c5b64a3994720e9a653c8470bc6216a652c37706da20c2636c36d18d9)) (q (ReplayFast.packedGroup 6 0x14a41f2c04907c935ae188821d071a0d226b4c5f10c11359e39c872b19b5359628883c89ac7177422e84d30ec931be2af8c6e9ac30c441068d5f81ae0d2a6aec945173e2ed26adc61712e935661d883b305ca218a6abc51104361492528c01714a135560a5816c9aa7134c23f4d51869a062c1a44c5387a211746294d4f87b6170a623c315022517fe62385fe98b30114023834c85e30c3c62c420b84a2082c1784d4d84a200bc12b4a51862629426a5c20104b1285e1898a169a9308841a64cb594e221141b7882c94e30dc41b9881481af035c65a421986220e0c1a58349043a086469682e705da0294426818514e209da496c5670962168c49685f89a8f063c1dc4d45887211ba617c335065e07ec1018c2e89bf12c426985dd0ed21ca43bb85f909d6165426f4d4392a231b268bc53f1a2d35065a38d39003a25b6186896c9a7303bc69c4d3f8b8a21f268bc4871a2d34f62e28856987317c461c4d3b8fc22d1c69b830d0e96316c69cc203066934de3f08b47065a0cbc0fd8c5a979b17a459e82ff179934d625486069a6710ec1ef4d318b06149a697c87d05aa20a2696c863075d33462698a6919a21202695c3af058a218a694c77511e217e2693c769133d349658788ba9a470e0c1d84d218aae09da68fcb070ca1344611087d48b3b320c276459b8bba134c2ce84df0b36165c3b2459d8eea1dec478872b0bf216742754cdd8bae33742e94cb9997215bc40b4111862a0442679c83f19db159c62741119552044266ec4870c3d044608880a499732154680885a91c70bfc1a1411182220d2a153c19d06aa071c15388e2996b061408943fb8a4a0fec2964b6986262ac6112834c954f01dc09c4751826a00b409c425586260f12105c251017e0952095c2210a76296c2eb812b04161d441a483470b820c4c0228529078a0f841f283fd091a2da412a825713a6044c100809505e2185c3f887f709a612c46694a3b8bd215ac627475f8ad61d7a3a8c53b0bae082c52d8221058633f4294804907ca0ff4246825504ae28ec499420b844214ec2958525154e0f942e0848d126504ae095853b0bae0884558800d0026005c18a834d0692062c65a852b07fa095412b820b056a1d4265ac22118cb0c541a482c3069a036c67e89f193e2164251dc31306220ea41e28cf30402025417849a187a214c42d38c8b0e8904ae51d822106120d34022853b0bae24cc515812b07ca2684294820303f616e45f243fd87fa0f9251dc309044228ec1a64c3986160d8a58cc7ef1631303e30586090b9e287a497c92f09d5294e2ee85670a62294a5ffc3771685260e2e2853b0bad0d1e4c1834693ef05fc4fb4bfd8be217d46074b7f85760afc0ed44a78142028c1cc431b80360c6a19fc47101a2129a18dc0190022108c18d8be4846708cc19f4b2183de0bf41924ab988ba13aa4fac50b18710d3e17682e515520294087834e937f17244fa49918276060409b48f583ca18aa436c1ef0a3d218e0d9886290cb03dc4364863834a02923ccc0af016216a2306c0b1015a13ba07bc8630ffe32e407b886f0c1a31b455c460d81ee21bc2b3860c8f2f0bdc190460d96fe211c07b886f0bba1e5c02588630ffe18342fd876311da1e641638257041e219442e88f502320d02432c0f710de2c842ee85fb0ec6186c67647e3820a34723ccc0f710de2c842ee85fb0ed21c143b788db073e217430d8d108f2f2dfc423860d020a047c07b886f0f2e217463689910cd632d23cbc8630ffe319430687e30c3621a407b886f0f32219c2ee82e7103215bc25885f90eda1cac4df8763124e0bb417280a502e21e5c42f88651522183c2688d0307aa315a3f1cd1f01ee21bc43187ff18ca1e644338b7f108e177417388190ade0bb417280a50c1a0ecc0c3810519ba27942fc837b09521f8c418816917fa07ec5ff4cdd8c1a33743b74d1f90c61ffc632879910ce0bb417280a5034a1f8a68ec70d09012c864318b20932303dc437899118da21741638c658c1a2dfc423810518c9346e258896293230b1c3068b7f108e04144c8885d18cb319407b886f14d221a43f18d198c3606dc1dc49918c1a2dfc423810510c61ffc16a8819132220c40ff8bfd0fc5345e30d85d89573217443585c50ba6186c55c4d158426084447142338466047a431cb7f108e21ac2e2860d020a2ae45b488631a27016c633c3d118cd343e0cd84b109d933d663d865099df17145b44ab981ee21bc2ee8b7f108e18340828869157224644e349418c2225042764cdd8c7a047a665c10502412eee5dd860e9277090449d8340998b12b449a4b158b522c541fa4b9585ee236c35686b9198a0e7a5acc5290a46083c2c18b590f41232e47886888c1b18344318b950f8a18344318ccb145518363e288cb0c1a1ffa50cca1907dd18366878cdd01ee21bc2458869096233d42ee87010e0a249c3b487290c1a17e42ca8cee9a2329a44344d0f9972332c2eb4cf589162ae2677c86901ee21bc55c84b109d5331619d82310641280646c847491971f1443585c5198a232c50085d4919721a407b88cb10dd331607b886f0916232c4344a018c36217407b886f0bba159c63682db14012ee61e886e296ff33bc5da8bb919ea33144188af503ba0f445bf4d0b8c5e22441914acd8e662b341904ce3836606945548ce2998b342c07b886f0ace) (ReplayFast.packedGroup 6 0x31dc6f089950a66157c6f281af1a320ebc45d8759117e1494296853907c222941e88a2908ba28626f2c85b0fb2331c53088a50d461c3445f85390a52231e1f088c69bc3171c6b74dd78a5a14e41f24c77862e09ac63b8dc11bbe0a640fe81d3039e077454e8015001e27246ec8dbf1182157c00b854b1bae204c422885b117e29842e285250d5214e446f8a29114931de00a800f139237646df826b1b82377c14c81fd153a204c29981d3039e23042af80170b66176c5fe843f087237940a48de102de03d427084ff1176187c2ea848d18b6174c2a088a50a5a134c22e858318ed13fe24584fe9bc3370400a800f139237646df88c104d6377c14c81fd0b662ff421f8de506ba052421c8a9d1026211444081d3039e34cc2af81571bd2331c4528de1036a121c03a8dc89bc3204c4228cc7114a16cc0e080971bc22ddc45f4de9831e0b6c2998015151e029416285830b46379e3a788db07493796007801702d605b407a81b1025a29ea6efc00f002a27241358dc11bb236fc2af8317052a377c40989c502920d7c1b3898117fa378e21e816a9bbf0b1c6ef8845062e0cb26efc53304d60c5c0f78ddf0476083c0ed8511117d377e0f786870d1223b4399851b117e14240ed820f044a1e8442d4dd99bb222fc6e0826b054237644608015001e272414f81d3039e0c5c00b85c51bbe0ade29c8525056e0f6c6f085c2921f243c5304de18be616426efcdd91b8209ac15081f9102607f44228cc71149377615b85909bb7331c43a4dd98be2182413580151b820a7c44485f105420c5c1b082b506ce061c0e9800f1392005c2608605072e18846ebc5c71a9d188e311864091f30a7c14c855f03ba16a4121845711f137564678a609ba70ddc2998b430d9e1ccc47889fc9ba30ddc4244dc1802a003c4e4808b1b82298a54dc21b1535271600a8a9d05d227126e7c29f0532157c0ee851a91c323845304dcd8ace23026e5c84114c2215a6e4c40d080a14e41f34dc785b61fea6e2c2db101926d64da83a49b870bdc52749b583360e7c4da87c09b8309ac00a800f13920c5c04580810036261c289881f0be6061c31a839716fe0b0c14b855c9b7f15e42bb801a9b7b271c42a4da7856a369a6dcc533101d36a61358317002a2dfc14c8da791120e5a69bc81f0035329e2b3851e8447073c0ea822315c2213262dc48d07c9255e1cf89571191307e302843d0c0d2a8620b8aa0970b0c2c19749c9829e17d444c89c894b30b741658b74947719f410b43fb843614f40ed82510a4a0b942ad859086571e544298b471b6e0cac19780ef18b6369c0e881d307f628ec52c8855170a17cc2fa8da912e2307c1af816b0106261a60fc35d1b720eca52cca59170b0d9c0a788571a9e171442c4a5989c617c460f4a3b90c6055c376c38506bd0fee5a3832b065e316c69b87fd1b6e03bc6d38817039e074c3ca8853108e296465381a5036e218c0b188551476216c2f4860712e616cc4278b8507621bb442b83fb0baa21625c2c2c310ae14b41f084d3170a271a653cb471b6e0cac1978d3701de369c40b8aef14b3211c2b58dbd10b2185c42d8ca706e612c452c4dbd90aa36e630d885886572d1c6db830b065630841028033040636e442a81b702de059c25c8155013e02540c38dbb85de0eba6dcc859168e36dc6108205102e0c2c4238db90c2e28ec42d4db98b6e174c5a38db71842080c3fe8205102e25cc427853910ad25ce1e889729b6f0cd4196830d18b536d626989409b6709d440f4d278d4e349a6d8c14f02d527ce4f983289b5f15cc0f5897698430c346104a7f94fe0ca26d6c48b0bb136ae47e84769b5312e425f8970903f17cc40f4da781ce07f43a54da584d20a626d1c5f5029e0d8a314c5570c51368603f816e9b3f12ec3034cff81ca06c454c467b99fe1b3202ec3e300ba191437041a18cf606826cec60f1b3716145fb4d99968e25b469c87569b2f07f4102875695370c5c28881f915352ba629a8ae88d5f048435783409b2b02f41294d938d721cea6c8c70b08f12f461078bd0997301b40984af1888e2bc2608c03f18212fde5ef8bf6986b0efc61a497383d625ca095c5c90255272e22884550a4d160625885dd139515f62be84170b0110c62698430983f32e442d4ad1983e2b42608cbe918212fde2258bf6986b112c61a4bf1889a2fc24b9c53712e533d601d8cf493b70ddc4ed4c538a62314a632c5c918c9340e2268d029673111c59c4d15807e345263ec03d18f92b062258ac096eb112c5ba41118026044261bc7ed186d363e117800295cb1e1c5724a63862e298a4bfcc5912fd294600a8a5093c706f44f146578606195a56ac2e915a914ae2e2852a993731b464d449b8bce126a5f9c0eb17e52c464588b1087fb01241fe4bfd8be62ff23adc0490eb511ce024847287cf01241f34999810226626c6c1d5045533d602b8cf49b17047c5fc8cf580a633d238cca4f0d721c6224ec505093a13826c4c6591701361e34a873086632594076820306613616398851c8cdb19b40904d8384de0d9a6c0c5770c09283e507811c9aff08241994d7d812a01b46bdc115027135e6258896386ee258a4edc56713b535de2bb860a9aeb0e141b381d104ed35ce2698c609ae30c543a94d6f87060c441a44c7598ea184a56ac20115a935861c185f11ac124ce62c89329adb)))) (q (q (q (ReplayFast.packedGroup 6 0x232c43e89950ceb159c33a468f802a003c4e4826b1b82006c53185130be61a3c14f855d056a164c347826b002a003c4e4801b103e05240928c768d1f37041358015001e272400d881f0292271434788e11002088c40748e19b8209ac00a88e103fa0a64444831704d6005400789c90036144c47081fd03b6298c6e0881f02921a3c6d4822510f923866e0826b002a1a3c29988e103ba0a6444481ef1065238634788e110660fdc43e48e1802a003c4e4801b0abe37041358a630a8a22241118383130e06cc0538b7f1b9e147c45588571082223c3d785af0b560f5c1ea83d11142375435886890e8a1dd458488f90c221f5452c88e1116d2dfe39d86ad1b951a3e00a800f1392006c6e0826b103e05244e28a630a261a3c407812507ee1fec0fe8da88d1f265400a800f1392006c2af8dc104d6207c0a489c514c6144c18b82f30d1e076c5bf822d15ea19d4465c1ef10811a3e17989950abe07740fe86759ba62102206c8fd0d1d0fe629981f107ae329a179c3f704462a6c2888dc104d60c5c20683f90532076c15982f2881b003c00a89c904d637044ca83f7024a088c18b8097012a0e5c33a8a630bb6109421e840d05320fe60fe83f9108510360538511002e0a5406181db02de083c2068db7105d19ee02d83d10482322c344440d8ace0b6c299840d0d621ad447686b311b223c431c871b0d9a1ddc2fc82410b460e9401d861117ae12545ef8d02885716241b2440d8ace14cc19d8341081a20d407581050f91103601e82db177611342c4840d1a06194432c84ad18f631e44658bf4881b05d40be867b07490fde1fb81ef132a088c09283f7081a10ac1ee855f1ba52dde19486a90d4e237c3b489fc87bb17146e0826b0542073c1ee442b86ee216417b842b13c110361fb822304d6370420682c705320fe443f440d84d6088c1fb8533024a212417b8511062e21fc1fc81db041e1a321ffc4870a7210321fcc1cf0446171466e43f784462a6c092899510021ff42b3837713ca0ade3b786ad11b9049654d8511002a003c4e48317002e08942e4812507fe0fdc15b881087ef265400a800f139209ac6e083170a2208940ed85c9024a0a541ee8b7707fe0b1c1118dd700363774619852d07ee0fe422184bf10fe35e445c4b7784d60c5c288822503b607f42e4822315361fec66e884287ff09ac18b8511044a076c0fe85c904462a6c5bb83ff19ba1fea1ffcb7704d6049418b8511044a076c14a81dd0b92088c54d899507ba159c1ff4b778a2208942e48a9b0a8635b21ffc801100e0ddc6848a28824b04941ff831704d6144411281db03fa17244468dc1002a003c4e4801707b6170c352838d06ba02940b681ad01e926662f98d4e87ff09ac00a800f139210fc0ad8d36824b09ac6e0829f0b92089428889950bee005400789c9024a10fc679801b0be6154c31a8c330a5a2ddc1ff899896ef2a6c00a800f139209ac6e0829f024a10fc00d85531866144411285430b92369a470c06f1331049600a800f04d60c5c288822503b607f46e0829f0b92223400b816b02de03d4352838d06ba02942a58c330a5a0d3409283e507f2031a352c5c9044a0d22111cdc104d6005400789c9002e222414c81fd0d4a088c1c18ad914c603d421f816e844709ac00a8a9b1112088c470826b1b8200544ca8889053207f42ee86a503ba0a7c2af8b7718a6210a6efca3f0c59314e0e1885914be0bdc44987b3115e1aac35486a70a66237c3b4856d147e329c2fc83d7095212b40b586f5027a18c4083865296ef09ac00a88891a32088a470cd191021088e4ca85dd0d4a0054007801704d63704444829903fa27244ca85f719e605bc07a8ad91536077414f855f044614445bb8439075e261c3ac88e1018d2dde3528015001e005c1358dc111120a640fe89c9132a17dc679816f01ea2b6454d81dd053e157c11185110036298c2a9898711c2031c2368a05102222e425885f90ede1ab44218a6110b128162e28b7691c317dc025806f077218742e2852d07c2238440688070962314a470c8e11bbe2812470c83f10aa238444f4a058dca281441c884f0962298447f85f89bbf23c46edc4b10bf137663ba860e99e710fc26246a5802a09ac4448a9b1b820a640fe829f0abe088c18b8995031e06dc0d78863070a19d41af85b30bb6035c1a886a494af295c2fc46a599e6313c40688550fa6041453086a5023933764ca85f719ba26540ee81fd03f20f742af8dd90a661e3c41a883b1066371c41c85dd14522eec398873b0e6a16242c2892711b61a443b48a91074a090c2fc856d02ee1254056893491c323845144dd99ba6376a66ec53919b90f766e0899507ba09ac0e9829f058e375c6ee8da69baf14cc2b385f30aba160c2ee8bba9b4f375c6194c7784d6370414f8015001e27246d38a629433369c1b0442b8a66159c2d5851b0e76374c3568a6110910f760fe826b002a370414f888903f22ef4163800f1392074c0ee89951b4e19d453185dd0be63774292853907ba159c212852f08561e3c41a8833173e28a45dd87310e761cd449388db0d221da454883a5048617e40bb8495015a340a215c42b05ee212442789db87a2276a215c56713c20ddc43a8a290e6a1da43a385f90b5212a42154995802a003c4e4826b1b8237646df88c11bbe2a7414c881303ba073c0e981fd108a) (ReplayFast.packedGroup 6 0x21e416d8075107a214c26987e30fa203ac49c85d4929f103445485b510f20b6c4a7885309a6266c3e887e399921f8c366499b8b6a21e426982db110e1e9c222848d113a14dc22e8b3518be10c42c286e70e2213541e883f5125e339402c8b40929f01d441e894f131303ac4e7494f976a296420688a90b6a21e43e8819b00ea20f41848989113910362da887900ea20f42278453081a06c43e8894f113a121c2ea84fd0b6e058c197494f929e063c4c4c32d03ba2622206c075107a16d443c844f08a62af42818487091622743e8840d129f16dc4a7440d89520cb40ee8ca9081a11da4a7c22f08a2028c22a85c106120c341148bb08b6b16d43e8899b10a6041468985b50fa2253c4cd8853089e114c44e84870a0a13f40c784a915e611da4a7c5b50fa2266c4298075107a22a411784190146026420d841109a62d9456b886516321c444a8830b168e137c19785cb116a2ff4177860702c60ee22dac5b5129e22a24cdc943150a1f442da848d1152266c44e4a8580ea20f420c841b0822045c58c83090b8e2d1c4e78af501de1b2c531c1cf1265253e4a7899b80ea266c41e4a3b87a2159c62a499b8832106c2088973104a256458c85cb125303ac19a46df8b8a22b2253c451014611542e08317045214b203ac6df10f201d445484d313361f4425388531476227429b845d07a224bc25484b1116a2884303855f0bb621b449489c6947712344a144a78dbe21e419b84a7129f227452c894e894f134c20c841b082211741e8892f095212c458c88b5035e0ecc30385f1094d266e4cd885305ee2daa4cdc075115228ec44e88ad0b8a016c08b84d30dbe21e44cd877d0ef61a443958a7919b60b1c6a34a3b80ea22a408b84d30dbe21e406088530b8e266c3be877b0d5a1c5451d886714c6297445a4a638dbe21e42e38a4114b314e44564a3b8b8e26e450cc0f90901266e3c28b3d116a358443240c189a60bdc63040758dbe21e42da87d100ea03045b5885284eb375435840c18dbe21e420c841b089e114c2088a1910ce09d445a80c1163109d620c841b089e114c20882751335286620c841b08220e0c58c81b7076501d611780a301420264227841105ea0be417b886510a637841c185c70696044c006801700ea08ac1ef8cc707fe22724e9cc9d0b4d1b7e36f89c986ee31c236fc8b5115a106420d84110dbe22a4638836910ca2c645fe858e938b162451d46df8dbe31c24e0c6310ad21bd236fc8b50dbe214c2e382db082211541b4886517fa18142af853303de27043458735177e28a429c889c9383171c16d87470b52117444e85390ba51b7e16d822f0832106c2088337115a164c2978539113a07bc4ab837706d222d44328b190be2163c30288a90abe117436f45b5891616d24bcc419083610446a18b19168e172a4b3c1e70651254e43c8419083610444128375107a213458c48f989a623ce4ee8324911b0c2c05180a108360d841b1827713f20744199484d8616337a40fc19d0cb11d7614683668d1f080401882a28b9b07fc19a45cb83fa081436545b583762af22c9c451014611542e2852313961444114451386ee27921fec07312f10bce1cf88f313c909d62548b19036e140a0eac4c30976006a060c619036e1304281400f85e60ff40078015115a21f430b83dc801f0ff417988ad03b20e6c00782230be20c5c4398361029e07440ea827504e2006c60f85cb0415003e11181d908e617c42c7896d001e144c30486070b9617342af839b0d1e34cc201896501823512289c513044607642e385b5073617c42c7896d001e130c25d83df003609d440f855d0292157c1cb80971a8a1d745428829108222dc3ea885706ea2c7a0ecc8ad03b1163e30a84c10c0d144e161859283b30c5c2f881d90b1e144c2e184211099076611185f112da0c5c20a8c1f09861854304855f088210ec21c884d0b86075c0e981d906c20d9c0a4839b0eba005400780170a7e2a1407a816f038226046ca484d802e0f6a3aec39b0d1f20a44208d2f116e22840fa8a290ceb14c422e89528b1f088c2f8801b097615fc30443fd85e622fa1eeccd9130e3562179c3dd0b8a144410d853b0a5214944e58317002e0ff42f8875d0b86316c499854b05e50ff610d85c50a2214ec29483fd093e175a2c6cd511ad6029224fc48707c90ff61ee861f14b50fee51485310e6a1d1c1fbc45d0b410f762e2853b0bae144410d85290a4a272c18b801507ca0ff41fd89c113a60744176884c85e7144418b85bb0c12127c261801b04ea207c2ae858d06c205241cb422d86f233a4479899e84470c5c0ed8a9b07ee088c4b387fa844708b40ed83f704460f742c782f31065163e18b8966845b0c5c4b381db07ee210a0edcdc104d6076c44689c50d1e105c4ca858f045a19d40fe8af491c3063c1d2467591c2203c33a887c91c3232c407422d870608b20edc68f082e0054007826b1b82005c0ed8889153a0a7c14c843f0abe10e40ee81fd0b1e08b44c381b3018e05bc07a806f10ae203c6dc884114c21aa446f851f07a22282116c26b1b8200544448299039e34aa0edc68f002a09ac6e081db045a23844c088f903f2271415081491bc523e60ed880e91c32a74407422d83b609ac6e0835f0292271440741db845e00541358dc1062e23840fe8299177a08b40ed85b9143108b6159822c91c3)) (q (ReplayFast.packedGroup 6 0x2182554c4bb098625c2552c4bb09862c42542c5791621086610c80471add09562e082210a52353412a4a5986b2096c14c4a2f843a029205cc16902da060405c81c084ab0c5412a4a1f8032004400d801c9433006400d80110e7d27de341821693cf089449949e180361c724e9c3131ae11ffe1b487fe939701140238346929f253c48149bf897615dc4d349ab839e08a24cdc1f503de1fe20eac319003901d603a81d487bb01d41ee458d80ea1632111c0750445076e03a81da824b01d4092499580ea2a924c7c0751b7d261e03a8994930301d4696497f80ea27da1a7c075069d25e603a8d5892eb01d46ad431b80ea0c6a10cc0750431044603a811092c701d4607495380ea25d24a7c07519c5218e03a8862921301d44df490380ea28ba008c0750021006603a801891c701d457b48c380ea279a45ac075131d222603a8888803701d400d48b180ea2b62456c075155122a603a8980913b01d450f489580ea25fa446c0751205221e03a89aa8c6b01d431a487980ea261a3b3c0750ecd029603a80a4834f01d40d34867917e0ddc43e48539ba2216a41ec16702de12840aa47ef936222041bd881a8fc71fdc1bb87e48fa3181c60f86050b1e12dc58c85770fb91ea603a8ac913ce00445f2476591be1462365c5611269129e29d8539100d11561d5834a88a317b42f78b108853331c450441b8a66146a208c5ed1b01048611a812087fb13b421484ee856f03e4051c311069902861b483a080eb22c415b88b500ea22a430a87a880eb1f8c15b88b500ea114405180a10836104422a84d3115a129c29585c50a76148c4298397043614242dc85c10eca1f441fe889d078611741e8892f179a12a443387ef192618241b086cb0afe019c07488948ecb22b42538853020a1f8c45684a710a601d422884550a56083c412876511c6219a412c4d312110ff603a853f091a0ff2405c9d307491f8e15b88b50c2e1ea603a8a5b11591d9642982b708222ff445a8075014602841cb87a1107a323c3b2888d0c111e9e30b86048f0318542ea476580ea106c2088c8f0afd1b864fc83668b97183c2cb85188b6b0dd446145518b0a15421d3c2df074d166e364837c8b27008c48644538c621b82206c20308190ade45888ad056e21e403a8a5b0c3622a42ee85671bb601d415b887914b6186c62688a8856f17742cd85670bf61dbc46d82b7104a0b542cd839e856f166c15b80751162114c429856708a2115464788670bc617ec3b188ed0b25166e03a8c6d06ee0de441e8c8f104901d603a880a8b2722b4295820f12d50ade15b883c894f01d440582210a76272a15bc2b710a6114e03a880b08a2115445682210a5622c215bc5dd056e19c203ac0751161113e0778445810e05b220cc8db073d02666ba836280eb08bc44387a90f4e111405180a1013201d42da883d0832113c42984531152166c45a861710f20e5c16d88ad0b8a164c29785cf12ae0da41ba8865104a17c4253836119261e0408a84d30fc610c43e8868b01d22ad453c459b915a08bc22785930a7222742b384531152177422e84d319e1114e2da883d089e214c17b80750c2a186c45a88790bba0ddc4f0444f8b36134c22787d108a601d444387a7096212ac25788b50c2e21e416d8b910206332436686d1124e19ac3098bf91a05166e2da883d00ea22a430a861b116a272443c44538b6a20f403a84531152185430d88b512c621e2229c4d30b9616d441e85c708aa14cc0f78453116a17742cd85f90eca1dbc3b4845d115a1a4439a889d0a722efa229c5b5107a07bc299844f0fa2134c2e585c700ea115430b887905b6066c27688ad0e5e1c9c46d86910e660e9c2298bbe8b97113c3e880750ace22d430a8617115221e427fc19b09a61672227c5c700ea113c2e7848d0916227445485b5107a117429b88870f4e1144222845509a622b467285230a1216e40f783d10a3a24bc3988739095212ac27f870d0dd61cac1fd848107ea13bc2c4858502ea183449a44ff8abe159c30488b4889f171c2da883d00ea113c45a86170bae21e463884538b6a20f403a861710f20da443285f10c2a22a416d84d30a5e0cdc44387a7088a22b429c889d08ba317c22984ef09d606740ca84a9086218bc304868b0e6a19fc2af8cf71802085a229c0750b6a20f430b887906d2219418882db0b8e1c94397870d0d2233dc1078a190699113e2e384190b6a20f403a844f06ee0dc41bd887910ca209430d81af13723784454810d0ace22b411286cb01d2021c09d816f00d212a46b1889c889f17dc20c8075089e114c2e588790c3e06c427f84a90caa1dbc36fc8db1685172e03a861b0b0222a220cc4110832106c58c45b58b6a21e416d85cb104a1b7c11688b48dbf01d430a88a90b9620942da887905b61b7c11785330ad6253c45685930a72227422e85a90e861d3c49388db167a33241cf886512a61f424a7c41b082215fc05180a106122bd41978035041207440e78349072a17c41b389f90c11172e20c841b0822253c1848af5065e172c0738b18929f22b403a894f116a185445485b510f21b7c1178451014611542c9853912d22274114852d0b820cb419785cb01ca32cc3e8494f8b6a21e416d89791273159c17945b580ea185c45a85dd0c3633b4454440d81da0cd203ac4110832106c58c894f1286253c20688a90b6a) (ReplayFast.packedGroup 6 0x2e3618880a3171a0d2a5a1c8bf10ce1602500cd79118108ae02e880f00ba1fcc500805d0456017424688bc8457123c5a18d1d045536362d689c685730c441b0834905723632500c36910ca0dd402e822b862217c424488bd1052171c24681db009e134c62c88a1045602941a680f9024e1204547870f095228026edc60d0485375e0d18166815b02b40d042c98bd20be41b480a1059230fc0d080b3073d121601e804109092ade009814b156e02926e9ca090fd5374625d81689b9720f40c381669a130dd46844dc1840a00726dfc30918b217c44e780e501da2f9215bc4d3044217243868927138e17a424082b710b936a607487409b4f12ac3774d959aa62df62248b7c9b1315e46b44d758e1a35c61df8d529adb00f402084829ac718843034d61967a21ba5b4c5c916d1356e4d8884506f220526acc7fb06ee204a4afc95f10620dac40a42a7854e0e7a430c8610e810226044816e9a9b18843024ca5832a13b25b5cca5156a21123ffc7ff0ff501765b5805c9a8f039407687529a6717c43024b6b93122daa66ec63b16252dae1848b6b065d2466269891916792dae2e480e501da049c50382250e79137e26981cb87d6271a02ec05d03961fd40e588b90442123c039853d04ae072c26987b5044217241f683e108fe1c443bb84df167a230443283110b1a028c66e85a50176049c2c1816f0eb6143c55243ed8a52149c2878ddc839708842e48c5b0a762daa02ec05d07da1f7c1f681cb0fc919fe23b87050e522ae20e5c7f1091a1fac19b87db03de14cc1e887e70f061fb426982db08ba2cd42188ce518be24bc2c2868b0e6a12ac378823b0a3a19fc0e5821687db12341f6883f101a21ec56888bb13b7227c29989da95a3227c2e481ef16c203dc1888ad118b20dd45d8882695a307bc2e4831118b22ec44138b130dbe1cea1f6cc5b091a17241f688331072134c2d38ab189620fac3c245a790721fec4228dc708ba14dc1e88973125e205425489630abe15e42bb85a9180a1d1430387330b9e1464284866287db316c24683ed10020fec44085dd0962169a500c3d114010fae3ba877b11b21c541f545a7947621d21fdc4d310ea1e6c438845d0a6e33940f783d1125e12a425589630abe0fec51485890e621ce439a870d0e561d1c2408cdb02ea2b421f6c48d07da05cc6bc881282e7134c40387871006202422e853118be169c07b85e905f20da459e877d0eea1dec360865f0e560d541ab854f19b613ac0b9819d1b11169e269845d18be33943c388031012172418885f118b212245d887f915620dd416a838d014a029c69983a3032a19645fd89c70ef61de4395871b09d6169c6a1c585170134ce26986cd0daa249c39589c70c26336c2f285e70b1234da1f6c3ed168703dc541cb3d0efa236c60543ed96860dd41bb85c90622316424684d315062ec4410881d0f16208c16d853708621a2c3828711090211fc07c80a3041e09041f68478950717241888cdd091a229441682231a562a0c3ab808702de059c254835d00c204c407c84810e1a117439284ea86bb05242e4831118b218d4052835d044e0d2266ec12919b92d0e2e4831118b212342c084d31a3a34cc2f884891762208440e878b10462ac41c680a5014e0b6c22e853719ca2d0c59a8c5f0d9a1b542c289270e56271c66d85e71a6f065449a4bb18be20c442e482230c6a34dc0718bb09a6f02040d682230be22a3c0b384bb0986052c1ed8be519820042699c4d30b920c4462c882d044634ac541875716861b34386848101f2338c66e8131132601840524d318e1e34b62548b1a9a57038c07487569a3b134c483cd090d9a1b3c49388cf13ba241a684c2cf073d324607c8d1c956317c418885c919260d8c1a48361029e34ac6484a83862204340a580e119ba2a0a02ec7f500ba049c558405d908621fc45c805d174721942aecb3d08331df43568a7480bb123c1f488b910fe20446bc88c109a61ed43d98893115e045c2f88419003e15741ba882b05b618d4053853308621a2c3888a7900ba11fa2aec4d31af223042f884190f6a34244158635151e2a9416d850f0aee09bc2ae839f0b062e8a684c4d31a5a03e4240870d1a1134b60068d79118217c418887b50b923374679807f02de2a9425d8d2b87b6330220ccd2510560dd420c4d258f6a088c31a8753035a02040a5816688330b3c69280f90902106438b4d2586221ed42e48cdd19e601bc0984d0983ce1a8c1944ab18b92038c07489d3156133ce6718489014933c60b7803909860f0a671c5c9044e0e341a84ab195621d4a66ec1ad1129309e0fd82030ea51526613854898ef25b41978c77065933062f68cc099b300bc01b8406996725cc3df49e7802e279a64ec04b0261303e008801b181d31e60748061035a04ca3d4c4230f510d3e110834e98ef00d43a94c5584420d3c12b4c53837206a40524c4d8c1630b62bc8b2287b30f645884c0f80321d525fcc2cd073d26fe3ed89bf0ff12fd60748bbd81c61d4a5bfc7b5069a0d1c5bf89d2976303a45f24b9180de2e42153c195054d2e460d6813a96ff019c3a88137115200d41274b6b8a52149c2e08349058633f25a0c20f07c234c257bc0e30e912bce4008d2510ea25cc40d4ad998b218d23adc52d0eb6149255ec57716212ad618e8ab5185a0ddc42e4ab591020da4437486186d2))) (q (q (ReplayFast.packedGroup 6 0x3ac19a832f061631444328205167a244c4154b8d90fe210c2698d790aba1afc460886516fe20aa229c45307c52dfe2f88d63154a15dc6a64b5186ea2d425a9c5dd0ada340a593c183072d2b4630286070abe12a465e886c95070b3c67448d78c26183c26c85ad0b56179419e851d020e0f5c46b4a65829e3742160c5290a46073c16049238616248a517c5770032004438e466594121ac43ba87a10cca184a4e5c3d109a6181c30284a90abe0fac23a89c70ecb1c1c2d58764937b20bc4278d790aba216c07b8a090be21b3c30386051a122aa42bb88169367219417f898d89a62cf45e6877d0eea1dec28588d90e2a354c1f186b913661b6c2578da68ebb052c07081670b761d7219cc8590f66224c4158333131a08240e8833910ca2cf4489c9130de50ce641582cf045a23040f588590f66224c45784d30be20d9c1b08149072e025c04684a90a6610c434586b30e0a1c4411d89b306721202046c16f0c12110404649b393360f5c23a498d89a6007c019816f095226344cd89dd13472c6c3ba499b86760cf410881070c4e1b6c1f18cd2931b2c6c358489586760cf40838d148ccb160c2d2c20f0a4d16360438cf08a8f0f5c28e42c984461c720e6c3d1104103762dd80e080bb017406e81cd0592260c6f141cd81ba017416481cd03a7260c43e41cd80ba03741648983116e21043f980dd03a6019c036805d01ba0b242e382b9039a03e4087858d014907362e3898d039a04d444a83150e7d074e02e80dd0592171c15c8547021e03e40e985a5014a06b409d80e90e7e285c6bc800f072916962e3858d9ad6246407b454783a6171c09b898d01d21cfa164c8b90fea017406e88bd0b920ae41108b7f01f2043426982210b9212043888777167a2194188858d0b4a01b40d6858302761d6c0748d6485730114023809b013a272c051839483a704340718136824b27b435186a70d761b4416440dd81ba04942e3805d14f5037606e880d024a171c02e85d703a60c2445b8539113e0ae44138969065a273c01a80e500390ae61e881eb19b9074e06e81250b8e01742eb81d30a7222da0e9c0dd10f6049445b880d107e2b443f840dd824a171c02e85d501ba187a0b9c45d07a2134c49740dd824a017406e8989136605cc29c87f282e7049406e817301ee17a44e3877511b2262451287ea82e70c242e38dbf0be2005c57a81d30cc903760b982b9024a171c02e85471336037443a499b9102137e25885dd09bd241e3ba89c68a8f05cc15c88810bba20cc09285c709a6160464d87e30fde076c5c680f909021c443bb8610857304942e3805d0bae14bc0b988010f3621dc08b82b910ba21f429c887507a2117450486e50e4e1dd41fa8b25159e134c02c819f19b50ae60b981250b8e01742eb85f70baa1e7443e853915e62ec43f2417380ba04940b985c714f505ce09285c700ba175c15c87fb101e14e40b987da8573017409282b90b8e175c297890701ee2a0c3c7883510762e7c6e3854f07a210c422e84d30efa1dec1f586e70e6a317c6728b3511b61cac25583f50a8e0e943068d36920f171c2eb831118b2241c5cf8973102a2ec43ef49078b8e175c29c852f120e264e26987eb07a2374c16d845d19ca1b943938745125e0fd462f84ef0ec212ac3068195186d241e2e3831118b22ec44cd85c70bae14e4483877d0eea236c6848a091041241e16d84d30b8e175c297861313ba113437b83250f16207435384308573171c2eb852f0f5e223c45588410aba0b6c26980f7062217c43f98c5909120ae41c68431014a1a2c38881ad090203e40518a65027120c618885f1044631645f24125917221fc6ec81248ccb07442e18367094b12941ed4125908628044088843117a1fd433280e901c61d4c37b882b024a2d4c43246f786ea079c4d18d088ccb210c5d18811108622f402e85f109a61994692882b0d7f0dd4483466589a617c418887b50cca1b34386848101f231e467946658f6a34245d8882a8a9f2cf441842d18292375a115c2fd064508761688dda83b313445f6410b8dee1afa02ec05d116e37a4115810b06120cbc2e380e501d603b4093898d0e79042e6f485c7045601740858127131a1fcc07481cd81c61cfa085c05d10fa01743f9810b0252043c086804501f237a424685c70456017442088a11686134c240870d0e221c943bb8b3d10ca35ac0528ab903b212a46d0873e8217017443e8de9045601740e687f30b8e0c541a5834d043a0324009848d066e045c6f580a502e20e3c07b85e91082223c45588a105f20da448c84d3167a042c3be877507d61994360865f1702153c1aa41cd80ba07343f9486186d21f7a0e6c22b1bd2171c4c6805d132603dc2f4886110821ebc44788ab0e7e0be448c84d3167a007c593877d0eea12bc25586c10cbe0d5c1aa854f039a032c46a486190c2257c0058067145e0b84100821d049d264e6f58311137a264c1c78c59014937c607280ed003937be0748dee834737ac0d14def81c600726f6c1fb04061d22517c06701d237ac09881a3834602924c9cdeb132628ba6f5c06d035a04c26f4c05d117928be4e58a2f068d2c9e435873f00ce17a4098818f1281281e4928b27140d08ae115805d1bc537962c088be9bc726243f94dd993121fd2115c05d10fa017411588b69a3b197c6ec422b80ba210402e822b1685) (ReplayFast.packedGroup 6 0x1bac2ce84af09561ffc35b88ed0d661cac366877710a32cec1d247ff8f0e200c3e581090ffe1b3436a89270e56184c27784611a051ffe1d28cab12ba0b7c6ca46eb863a1ff43c3880319b61c943978727166623b449388db0e661f2c30986110b6a0e841d280f90b56179c3fc87ff058e0b7c67282231132340c39681710016021c63c80a504d2373a371c18702a510661e8892e8313134c0c441df81da2eaa0c4c18908320ce405681de89ab0c2c197832d01ca03b40fe873c83bf1f9c3f687830fe617142eb82db0a5e14e421887eb0e221354593418989a6062420c81df06711b0e2e28a7a8bbf17a44b5891d0c21077e05681df01ee1b0c42688450bba12c454885df0ee91b0e16d895706ee225c3db88b30dc50626269818880130da42f482f716a2302c5b08b5b0b0a1b340f081ed11da1aec5e58665132e0d5c1aa80cb00111afe2f8818f110e0e940ad86d318de18220c4c339083202b40c481df01ed0f4e29c8a2a83bf17a4308877d0d72265c07c82ff15ce19943bd87150dd6236c16d8c0b074a063c0ca819d03be20d441d8d53112a0f4c5be41df81d604d20c4c5f7083202b402e835310a221343c788351076371c29984310d161c4439a84d50902354c0838b2710720f8c36d86c3031220541bf822311320e7c3a086d50e561afa0c4c53303d615ac0ef81890a3d2c9e29a845d07a22cd4672819d125e26ce2558d0290a30bdc4ff885310a1266e3d08d531682184a44cc5f101c60c640a58c9306ce09bc1348b2702ce05a404584bb0031214e224844d1aa6245c309485183de14cc37183bd078235d46c246d78632052c6c180188d7f17c435f84a90c1211142bc8577029e004235fc06901d2327c2764419867201743f084d3015a017420c885b09622a443ba88f10caa214c1b6882f109a03da20cc419105e03ac19a832f0616308407b82050bd21b5c40b44198f2a214442587930d7e07bc20c881701ee088c2f882db0a6626cc4cd84a90c1215e42bb8971029e11143a5889901c6324c1b3816905762c9a4cdc5f1044613b44cd818f0e96038c18c814b06ce05a41378aa893671c943978727124e236c39986110c260e942f38589033a02140ca8650933703a42768ab9031e213c034813a91f30f8c6a944198bd210643084339867221fa470cc4306750ce63fa8811067223043c2ccfb0f090ce65ca83fb115e224c3d984d3173e1df43bd86b90e2a1204083833905ea0c2c628833b10ca007c1088bcd11f2266a19cc05d173e1df43ba88db01d61ecc44988af14120ce45bf89b2867320ac19c82cf11c12e7e59e8865138e176c1858bb109a601740758b9f16fe0ce25d8c7b5035a221c0ad8d6293371df435c83eb13352e8e5c28864973f18442f4886516fe25cc415454783e2151a36bc6d70de52e5640883fb10862e342ae8d7910ca2dfc4604b8d908620ac17b8b50888b03a4222493189a614d616d893119b502b605685350fe12e0e1cf8ab199161b3a29ac0ad0a6a1f924e5c1fd0e9114d605687db015a14d44e54a0d8fee276e26f87ea932728243934535891a14d240fc195103d14d63f585351325272e05687f48ccb00f401f83408b4f03b44b4873c87f7017442c40ad80ba0fec406887b0b4e123405688bb13b620fc0758b47066a0cbc186801d040a209c167822c815b123444f8c5b101a045c056883f01d6169419a832f168e1b3c0ee830d003a1ccc1028b13104d02b644f8855101a1eac45382f716a222dc4138dc50a66255c0f783d106d221a42f8822315a2173c63485090a3a1cc439d88ed11b61a443e587a1074a29e408482130159169e1fd88b88b4b03ac19a8b47065e0c2c1868869003a1bcc102882687f72e3462d848d00ba0fec3fe880709be204c40785c50a6216943fd80eb065e0cd42e085bd173e0b022d2c80709be204c1e885c50a621174269892f0952258c2af8c750b0614342e786070b72176c29689c7041e1df435c87a08a1b148c2938509041e14646c987a087f72e34246805d0a1a21d426983fb156222021fdcb8d091a0174286887518b617dc1fd883301d62d1c19783350b7a0c343a4820515e614d44e543fb87f621f2286c48d0b4a169c33280eb0a1a22942c0898d970a31b2286c4df11661edc44b84d3168e0cbc185830d01ee35843ab8919179a0fac00f81070a1a23e62858b828ccb199441c84df1089199626982f71af227fc44b88b3114a2824358870f0d121dd43d084d5138e0b6c6728a79042601645fd45a78b4a316c24685a701d62d1c19783350b820bd42db85bd06160c3407b89ff167a1df43bd877911b61ae437587150e361bcc4b58d711aa6083c224898d0cca0814299873f07a20b6c22e8a0c8ccb20a41608535173d169e2fb84d30b4e19942ed85f1138e03dc3be83691729169e42085c50b4d199617b89ff0cca220c44d86e38a660b6c21886a714c1199617b89ff09a614cc47c86e30cc927fe01e882513fd23e622682db16691b8e1df83bd08ba1b8a332c4d30cca232c50482db08621dd435388f88ccb19945cfc5cf139526f668684309227216c6bc8581105e213463645a598b612342d280eb168e0cbc6db830b184203dc1028b3d1226205a2d2c4d3109e21444258793105e14dc16d885708622cd43458583137a33dc2e785a4971b20445c6887e95ef03a457b4b8d971a)) (q (ReplayFast.packedGroup 6 0x34ac6f583d9025e04c40d182e104b214ec5a1412f9a5604bc03387570632052c55743d9930e1ee410087570632052c3ae80e10b76221a1e1c84512da10344ac875683a720b43f7841914f506b608580ad10fe23040d68d79022906b6460882b06f2160208ac84303fe0cd407587f4821706b408a80ad03a6042a0d6c115015a042c593883307f6123462d887509a621f422e853b0b8a22741e8892f095218242af81ac855303a42c68129078506b6269845d07a214c463a85830a19045608580ad022a25b44ac840d0e7a25644b6840d078a06b424680730a7e25920d6c95912da03ac69c83350e3a07740ff86750e4504561fd80ad021601741ec8983108202b408589830fe61bac056810b13060f9c1fd805d022a01cc29f8a6b081610d40d6846e822b04541f28444822b0f942f885f70d961ac446c82a9130e226451281148d970f942f885f70f42083c154898711321b2c08ac1150e391b2e36584d3124e184c2c1852b022a1cfa1ecc48d18b60f643ff88410a7622723ffc4d3107220ec41a878f1082117429d85c519ca0f44298892f18be12a425586090abe31d42c185850a461bd4284881f1ace14621ecc3d90dd7157407b43d998b61234269844507b21fac3f9853b0dd61b2e3808a24888b2aa420cc4d311da249c3d08613041e160c295893911410f664ab810901f2134c42985f105ee27fc62d848d0bee0aa44c3889907b21c941e183bb0e3a1174672899b19b612ac0ce86ca87b317dc4c3895701f2134c62d848d11da249c3d08613041e160c295873f078703a422242a992ae041c269885305ee27fc41081cd078623b43ff82a88787207435187010e62325423a84a9095e12ac30489f50abe0abe29885188553134c49386130b0614ac414410b90fe02b4579810b10850a9e1d282a909e1042e1fd80ad00ba0bdc45788930f661fd44ab810702120a9c4158b31055e1a8c366870108ee12a425784ab0786042c43242af815a134c3d9889307f6017447689270f4218443098b3d0bca179c157886516720f641e188a309521062153caa911de22f429e89391145042e2f489f502160a9a1e1c5f707b2261c44c875300ce08040748087007236241e14b3187ae1c2464a49ed89ae3292153c5e906d2028415389ec8b1b019c100858c85530aa45784b2792da256420687489617210c579c96d1a8e0cd4197830f184d291e0758b47184e0cd2222c20100ce021c01c800b148e16321ecc0730bee261c44c87530402021c5058aa5088a053c07483d90071291e0d183c305c2291a55cc44d0896184a554c37514f71a8c46e48ef89a61bac45e43fb815a01741fd8d3b105d0fee1fd80ad00ba2124477881714f607d433a884f0a7e34f42eb41ad835a2e440718d7c94f71234427893983ea19d62b582d50cea2c4a477c05d0fc2017405683fb11de17dc49c81150e96003c07b85e905f236f43ba877b0cbe1c542848d5310ae0f8429d85c51323086c294411580ce03a44c88115026d24e602e80ad1132038c07b85e91b7a134c48c877b01f21cac09b813500e6063c66d884e91df123442787e111de24e407b89b396622cf249cc48d18b617dc4c388990e96019c0748087141600e442b8aa9078615e44b148ef90921f840ee820103f21d2c44c80f705f20da459e88d797121df2361c2e11b4906260fd82030e9502c616d8938815b062405689b30162169636188b6816306244d9880d015a02c441f85a5112b209c35fc96914f5169643d81eb116e17142eb856b0a72227c2d28a28816306244d985f710f6203402e88550f5a1eac44588a7015a0bdc5a8882703de22dc6e2853316c221a43f889871132007400f8ab9031e06b41d288ef0d9a1b3c368810911da249c399868b0f42225453c820f0422016405888d7113e1afc2c185c114092ae604385f7130e37bc0b3816f15c6053c2618133143e00bc5054a7b8fe230945a38a2b9b820cd22d2c7f10e76236c2d249b3831222e2146c16702d2022c146883709891cde2b385330bf21cdc436499b89a62ae24c9c6cf11e22672371c3610dc60d9a4aeca830de621ba1fec82d06da206219cc097072d06260c4833907471e144404339867217dc0c480ad0fca0e8c41980eb066a2d1c66f85b7061a17542eb8749040a2c2c57943a38672062402e84d307462124400887d07fa21d429c86eb0d4629821fec80110921e6c438845d0a6e28241e886b10dca1c9c3ba83f50f962ae45f0861300b205d44d943a380ba0ce40c4880110920e8c4ab810910ea1e6c438887d0a721bac39284ef07fa118448e877d0ef61ae438a87a11aa6084c5be4957904a1f2a375c8ed0e1a249c4cd43a39326336a0c4c1890fb60e8c4098d790ff6213463685808747134c1d1459d9a062fec30743a3867206243ed80ad0b3a1fec075884d066a2d1c19780f7061a17a43968611040a00bc3be87f90276236c1b582d5031e0e8a2cec33903121f6c02e87fd0b3a06540ce878710061bac4ab86b70d661cac3bb8be11239255e40784a70b8a1e1c40188090f42083c4ab872517c224743bd87151aa60f845be85270a520a9467e49578e1a249c66a8d52923b184c30885e71a051bae3c3880310121174375877b0e562f8455c84ab0d951ffe10787a08d97340c2988c5f0d9631d2375c6130c2216246728bfa8b3b0624056805d0ffa) (ReplayFast.packedGroup 6 0x1b2a000c171033604d4118840b173603dc55c800105be11841d286cf0da21b4c36a88cf11b219ac38d872b17be2874513812309e2013425484af1ad2157c0a085a90b0a1bc444883250a2e11e2000cab9033608c40008236846300f449b87928003066c1df8001000a001c1de884b17be0bdc49b81010e021c2c38388ed11b61ab431e86e9067632ac1d28a5f0246083c118890d15ca0b1c0ee804b04a6117429783ee846f2ae40cd8495119e236411b420b943a2ae40cd8cab0b4a11da09ac40b02e2066c5cd80f70be2082c02e81350c860f0c3be87750ef6236c31e88d90e5632ac1d28bdf17c60b6c154819b0246008c365ca2703ca31f2321c3110b8e029c56c43c387860efc5ef87010e1a354a1e1cab903360f0c24ac6cf0e4e12522aec50d086b12bc22d84f08787233c46c83c2826b04d4333870d1ad90f0e0cd8b9b01ee08de0d6831f038208da1cec53b0442094211bca1d1572066c23b84a9095e35a42af84e909ae10d41e141c1943a2ae40cd82db03da078466486d10da619ac38d8a27024611dc11b84a9095e35a42af84e90b4603ec0e0420b86ea0e7410580c1102d13a6681859d0aba2472105c7f90f1620740cd8b9b01ee17c42e3831109120ae46b580a5014e13a415481dd105214ec110820a8abb0b3427281408a1b32ac1d2859d09ae2cea274c8230f16207436787270eea125665583a503b22cec26b859d15e22d7a154c19b119e236419281ad0efa1dec31e872b0552048a1cec3750f1620740cd8b9b01ee0b6c66486cd0d9e1b443698927119e2364335871b144e048c5b98053035a078411b8823103a11dc2548d690abe168c0f9c58918f906b650e832508ee16b44ee84af0c1e067626b8d0282e301740b8855d0f89065626184bb181d05c602e87bb00ba07cc20585f104f606540e9839d035a35a42c6819d0abe15dc0c78161181e0e8436788cf02e20ca21cec7bd158a2d2a0f9c05d032a1efc2da86cf119e0b543bf87c90f9e2c6c191832905f60bf448f81f3038318c46a14195881601743dd83750f7e0da407b85f103a6065456281ad0c1216340ce855f0aee058460781718926063c0ee87bf0efe1f243e7839d095e125416382df059a0a6412d84e90eea1dec395850d02e2135c0e08cdb017a1f34311c53f04b114365fd89351a06142c32e44e9859a0b7c163877f0f921f3c3ea853b0b3a05c40e080bd04b11256249818f0f921f3c1d286cd0d9e1b4c38688d90e3611e41e885170ec21bbc36d88f8873b2c7465583a51346124c23b87050e5212520e9c4c30af218220cac05d0f760dd43df840b06d203dc0e9818f033a12a40d687bd0a6606520cec5f10bee261c30485790aee303c0a7816b010e0a443cf8754832b0e740ce81950efe1f2458d87450eea14343a6891d1a0613a20e9c1d30815172e2b489f48a1b0f5422d85690b52251c3a341d380ba1dfc3e487cf0a1a1f0c17b8a5f0d461aac35388ed124e23f439586d10676287465583a505be2cec0e984d70b4b12bc2ce458d8be218242bc8577181e053c532816d01020a440e0818306bd143602e83750f7e0da407b85f10f760c44244850d095218242af85790aee303c0a78367051e0a2c148816b038202f42c587bd1a22093a2c5c2db0a660e9436788cf0e662b2a286c77f0f922c6c36787270eea32ac1d281d9092b27b457884f08817102c50088b8842b23b410a833a888b17942c5860f0efa236c35c8a8d0749102e02e87d71172066c5cd88650be2102c2548d62886b199c33589270da21ca442843c383ee066c091843507861b3221ac19b0246289c0fb81e5074a32ac21a877b0e56336c486805f01f6188a21ac1f716760f0c392441985f60bf451286270c86017a205c05d0fae13fc45c43fb8bca2fda1f3c7ab11160c942d6842d08f20f5c448871f096a125430843d9838a28c21e1ca2508f2017c28a86430d2a179437742a985f60bf4512847907ae189c321805f054f134c30641d393da0a9a0d6c5f7130e17c426184bb0dae303c3aa857704de2aca09ac03d144e1dfa06ec53b0a222642056c4830db60f8a02ec0dd015a074c05680dd00ba215409a88b91176169417b85dd091a316c44f88b70a7617145ac8509035a16c20d1c1f90436094a09ac0ad026a068c4c180dd116d04d606e80ad026a074e41f813792da10344ac801c826b017406e887b034602b409b813510d1072e35581ad91fa289209bc3690bd2215417b848d113e316c1e88531116e14ec2e28b590a12197c34a86cf0eea1cc42e5839e826b03743f8805d015a03740d1848d026e21ec42a81ad1132088c09a41ad904e16d436788cf03ea1e5a09bc87b06ea04dc3f88899104d068e06e88b8826f17dc1ba83690fe2209c4348987026b0aa400e412f9a4e2412085c4a913350376056810b035a037444084b10bba04bc30f89a8825f134c0e5887481bb02b408580dd0f0a0f0a06ecd79021606b402e80ad025e074c18e87f70aba03dc4ab80f901ba356c53d88ed0e1a249c3d08d5313de083c1f085830a562d0a06ec7b9130e34ac09b813500ce068c3ab82690632052c06e836683a702b402e885b03a635e441741d392da10344ac874a825f12345068913025e074c6bc858109be31b4647883883a712342c084df06f22082097cc5b091a1ee41e1855d12ae074c07b80f9130e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea118c7bf0cea1f3429982db045e1f542e2853901820b0428485110a36082439a8cd90e8e2de2060c77f0f921f3c1f08d530e2210c203dc93d0ea9003e02e87d68003000400783a310f5007e2738a5e801f0174000887b003e1f1c060807b03de003c42e8b5511f5003e40082310fca12a42fb85f1001e18242af81f703ea206c0e9857716ce053c12985ad194208da129c4ab095e1e6c4388877138e1df43bc86ad06460bd42d7889106ce1bc412d8550846f07d440d81f703ca1f943cd887110ee16b42f2832308f228945c086a90a2e1914318871b01921d2404381c5031e29dc537805e84632c6c3ba84770e161ab46c6832280f70304000887b003e0c7c03d823110ba17a44e3877511b217a40fb89c70eea12ac257879b10e221dc11b89f50cbd08de183851508f108c643d807b095612bc18f85f710e221dc1a981f506fa1b1c31685e50a16161468e407b90f601ec42e85e908ee1dc4380407b83de200423b807b0fc907ce0ce805f0bca1894320407b91fa17c41a9831f10f617dc438887700ba1f1c00781f31ad2157c0fb81f510360df40e985770d8e1b245b3864b00f6124c37a85e50a1616c203dc7050e521c1c22d83d509e210cc0cc807a83e717c40ee84c3097607cc0fa881b14161b5c043874883e7130c25d8b668183000443f401f8002007c06041718be2181a060c87b00ba1f1c19486a30182200443e8b1f056e2122060c87b00ba1f1c19486ab0d46249c47e8477095e12a450e86a911be19bc3cd887116e606742d585e903e6217200fc001003e200443d81710d46030415b887c82e3200402e87c710f621fc3ce879b10e20c9452f82f50b5a0be4424885d0b8e17c46b589c70efa1dd431e88d908f21f9424480a5014e0f5c20c887d023e08845e0401f800201743e3887b0f3621c4060801f06de21740b883250d461aac35489270cde23f446f8b73143a11dc25484af1ad2157c10a819d8c1e067430842158b56106a0b8c00110f616bc0b88733163612a40f9cd690abe106a0b8c5ad120d030602e87c710f60304424401f80ba1f1c43d801f10ba0be45ae401f86a6007c19286ab0d5223f446f8a1d08ee17dc4388877095e0df436385331bbd007e18885f110fe171c40d879d003e18d43f2401f8be20d4c40d85f70f3a1e6c4388171031e1f941be81d30446020436281c511221b5c00f8be482e30d4c2fb879b10e20df40b886c4835b1b343678927119e23ca0b8c89100a60f5c091870308f101364098a5b117d0006000840b009a187c45d89c9101a296c45b404d80ba102c0008171009a0c7402e861f02e206b46ac8a5b10cd06b66bc88b30f6e225c0cd831d05b626d436686cf0da2249c46788d90cd6289c0918b7300a606b40f081f313dd05c63e98d790fb105464768dc2817b29d435386d10b69023e25484768053233c0b8400180ba00043e987ab1116229c205808f0fe200a44348a75173617a417c86a30d56065c0c886bb124e23f41ab8acf0c221264216859c805317c42fb8151104e074c05e87ab111617dc46788d916360c8c19482fb05fa077423c842d042a00a4249862b0e3e12d20a8c2d50b6a1b343678927119e236419189dd1b36247a047c05d00021f4c205837506d2209c07b808f017b1b3c35886690eea1fc42f881d30f5a02f442a82f70f9603f40808237031e065c11884bb029e07140a88608846317c411187ad1116229c50f86d70462107c406801f161108de17b87ab1116229c65583a51b8a0b7c11884930b3a10b44dd8adf0e161ab452f42318be2088c3d68a1f0dae0854100841e817b1fc42f881d304461eb43d5888b0bee0c4431a80a7010202f40c78191038a287c36b82150a8a107c0ee801f040220342998baf07aa247411886ab11fa2fda118c325164216b417d860f0b122b7210ac5f104461eb450f86d71416021c20f420b8aee09bc14d408f881600041ba882706d203dc02e87d3011e215446c87f10be2074c3d68105126e063c23b84a90c1215dc50f814f038a0546043829102a1023e205800106ea209c3f8836901ee17c40e9805d0fa61eb418886350102023c3be88db0c7a02f40c781c5143e15dc6968d68838b12ec6d840bd8b8e0e9408e8dc501f20d3411088b6811f0dd441387f10f5a0da407b85f10c6a020404788d9119e074c2fb8b1b095218242bb8a1f07ce053c0ee81ef02d6203451288a9017a188c44f417183ea0ca20a0c5310a66243209ac4af08ed023e2f881d30446171c1888ac906c6053c3d4400182e20004026c19b0742312c36685ad0ee100062058171033600043c187ed0fce01343be877511b618f435c8cab074a289c09182db05be0aa418f8023011e08dc3f0408f874a0b6c09a404d83361f9c3f68783009a1b3c39383a503b20b7c2ae404d83361f9c3f68783119e23640a087e105ee24dc07e8a5f0416023c16f83a50d9a1b44476866b0676048c5b981c5009a189c33e82148417066c49b810101fa0bdc50e820b0d9a1b44476866b0676048c0e280230c5618c451884450de22e040574141833605040e0c2df08c226ba0a0c8d9119e1f9c3c1819b173603dc0d681c1026b1f6c095c12b0fe502be1ea847c800305c40cd8135046200043be87750ef6236c31e88d90e5632ac1d2812317be0b6c0578141055108de1ec833a8283066c091802317c6) (ReplayFast.packedGroup 6 0xe8e5f987ba863f2e2c003416182c20e6c000831e86cb2cbc3fa42cf90560b643fa416187460e6c02e83fa82030c0442d4007873600142058007102600041b280a39b321fda003c39b000a058400083650816001c3fb82cf105a028c08042cf81ee1bcc36689271ac104061968601065d028e5a3830d17921d5a003c39b000a05840008365081601743ec819b1166225c3db830b086612ac25787f708622d1c196832f006a1d5c0808987105a0b3c664825f000e03e442d85c7014510ce641839b000a102c02e8d050fb110c61858661065910461bc898d082231b2205c39b08160e8e1d184b119050c062698d7315ae245c4ee40078d9a1b44003866b18fd001e49388ed1612001c2d683030602183c315858688170004002836500ba1f641fdc581046f1eec1bc8c6d131a08dc3df43a389a6343a1b2c845063f12c42ee805d0f82066c6da42d984462cba0b0c05d000a058211cc0ef0ead08de1118bf282c31f5c0cd87b31182177425881610e4e23c46e685f882c3224c25885dd09e205842ee894109a20f342b38d29033905862b8831f1525003e12d827e800b001411b87f11a82001411b8161001e017444a82d9101a0b3c42a8365032e06442fb840b042616241d1877d0d721a441a0811904710e8e30786130b5a0e8c1fd440b90aa20343d5888b114e1944299856b07ce2db460a823b07b21ac435a88d90e3610b460843e78d0e1a244768c3107b10df62418b8f023d0d9644588a7074a1b3436888ed124e19ac665805700a62c241b285ad11cd0d96366892711da1eac44588a716120f644ee84dd0ca10b663f885c70612273c57a8b4714c6309212fca0f0749070611d82431612084c67a4161917200161be800f046e00140cd816101ee0dac12f4161974a2e1413d819b05aa0e9436886d50cd61cac09182a703361b44335811d01f21b54395843503b22fac366892706162c740b0896d1a76171c1a68221188905862f884a90c12157c07c8ab90336122418585c715ea0d3401a81cf0411001e55c8b0907b216b468f4005801e001c002410183362dcc16c8c86800f066c0e0400580ba003c11b837d09fe12ac25784a9086217a400280070d9a1b3c368892711b219ac55c8b250c1e2b3c2c28c1c800f17a40cd85f7181a0e9465582c705b6001c080896d1a760f9c0a1819d0efa18f435c812312d6012c107824f006a07fc62e41438fce039c07783ba820317a41a980030f0e1ff43ed87f9100620240b082ff179e040407e80e701de06741b2872d0efa19dc0fe86c102862962003c419178900162f4819b139e102c21986cd0da21aec493866b15722c943078acf17d616742c28005000e212c17f82648867066c1d282db16ca1ff2218c4a901ee17c4304855f033610cc21883a50d9a1b44493866b17d6047425584af174a2ae40cd84899096040c274443181ee0c2c21882db082311144b68c8f08220cb2222c7db0ff2088c07380ef0e5910ce18585c7139e2bd420c803508660b6c1d286d10cd61a2c08e80f9069a083c59f44338fb61fe407388308863102c25480f70be20c2c304833305b61f6c3fc8223052e08146aa872c879b0b7c2308a37074900961de802505b6340c1e6805e8833102c4b68af5191a104601a8c5c881725b419a832f040607fc187872287df320c4f643e7807a00ec01f86ae87b331ec584402180420f3a1e1c6070be233321bec37d0fe90e8e64c870086fb003c31088930f660e8c41582d503360e9436686cf0da21b54493869d0cd61cac0ec8435163a12a430381710c16176c432855f033a0dac1be43a38d321044552437d850a02a4091433b8bd217942f3837f0d921bd218fc427128d08de000883f001e066c41d88350f1e0c7c25784ab046e1c943978727124e236c39983a519560b7c2ce819d09ae16ac5998cd70c2508de000883f001e08dc18f84ab095e066c41d88350f1e0df407b854f0efa236c1d284d3123213bc081859f06750df641f819b107620d43c785f706a60df4366870d124e134c24089c709de184c08185e50b122ce21bec19b181a0e9415482d505be1dd41bf82b70e661b1c26b862d09de167c51f433b874a32ac15482df126a1dd43998a3e863f066c41d878f0bee3414392872f0e4e249c46d8733074a0b7c2a78353056e135c30989411666165c2d5851a856f066c60683a519560b5467042a9874a0b7c286429b8d9a249c2a742538002094c41f427786220f6c06b8cc119ce338c13b4253845e371c0cd8cc90daa1cac49042378002210a118c6031b1d03062f880f6801f017400087c10f7601ec00787bc80f708dc617400f80ba00043e087d3001e01ec3dd84a90efe1f243e782db04622fcc29982530f9a1f542e285110a72030433185230bda154c304425385b611744d085890b0a2e0440f893084630b6c117805d00021f043e9800f00f61eec25584af0952273c29987d504a61f3429c80c104620b6c29989cf0faa030429c85c5045e0b042e0832e84a714cc16d822f0fa61dfc3e485f708ba25cc3df858d0006063c29a83a51016135c3688d030d1601641214231866617041868c6880f7000402e87c100f608c43de87bb046f25b45f9423180ba1f4c3bf87c90f9e0b6c29989bc80f70004007805d0fa61f0403d8c2f0f7901ee19a82310ad601ec3df4231939e08c403dc9a5040a)) (q (ReplayFast.packedGroup 6 0xcdc058836d01ee0de42ee82db000a138c16488350f1e356c3ef85331776160c2c28589015e15b42fc84ad086a10c40f880fa886b20d431286f90f1e1e4416d8839086a24d423181911bce16a221ac0a7032e015c31a83a50b721b44502868b14a902be29982db0ede1da446d8735074a30040c88197012227dc05740fb8bba0b6c2998bbb0b12161402d83d108622c540f1845908be10d42fc84ad0de224d4315819101f510d63b1892708672b0454842c995ea273c67781dd006a10c43f58821168e0b22218cb93195102be299876f0ed21dac34887050e3609042d48331096602ba1fbc03b17ce0cc21e3c5dd078e202416d831f8a660c7a1e3c00509c60f1c3c383f706ee102e67583fb8bba1d8c3b7892711b6183c548839f074216240bb82df03410fde3fd856707ee280c17980f7061610421fbc7fb05aa0fbe4e687da878f001427183c701620ddc1bc836d01ee159c1f781b1109a2054111823d07ee12a429983cc87ef088c0b78169010e052c3a043ef8fbe13543ee43ed829608b40b443cd8bba17e416d8bbb0b121d8c3b7876b124e236c348871b074a16a45eb80b5034200ec01f8240878f02c41bb837906da1f043df87bb01ee0c2c1118bf314fa081415b8754872b159c0f7853316ed0d7625a8476868317742b6839f17f20e842fe856305be064466242b780260ada198c05700b6292218fcbd512562fa215bc14b045a35540b4808b0102221c2fa81e8845b12e425f81e98dae17cc00c41db917e203c15b81db0736215c42082f710ce07a45ff41db8fe60b6c11680b1105231b44c681db18890ae6636884d0fe50ade407839b117e0adc420886718e10ade16d8af5139e31140fe822d10510ac625f816e855301a455542a7882231220e3c531038d0a861ef8404853706c4075813a851b0f442ee856714a6136426e85ff05be12cc681427d8a7e328c03985b708e60cc2136c2d512010996245898284c72ef43fa4253951e0d740b4423d81c636a20f9c20503fa1d4a0ecc0eb0fe5071e1e8856718d6329a0cec379133d066e110853b0b8e260c24f852b07da319412a893282c314ec4c1849f0ecd01563de87d90b8e1e0424387cd0c2a2bd40ee83d10612279c5da852f05721f3c3e4877f041e089c29081410f8a17a40b08925072a060c00184a9097a12dc23a8b230e021c2c38385c3124e1a4446f83db0c2208f428f851d0192136402a85ca82c3273c5f98035019e03c20a0c92312a22e1406a8035078d0486613881081c3172452240b9817207fc0fd82030e4502e63fc820503fa1cb2002c007000a20341cd8001107e01d66a087f08047065c3284005800e22e400281eb0045017e476892712d62f443074023800e0e6c000883f000a077419a80070736000441f800503ba254400380231176209c1cd8001107e00140ee8af510aa01743e9822f01ee0bfc3f88c251b8a01d46c7818f14cd008e00388270736000441f800503ba2bd442a805d0fa61eac3d688a70bba1fc41788023184a007453e808701ee0db402f86550bf612a42af844f02de0a8415182b112fd008e1cd805d000e1f4c3f885dd104e000441f800503ba2bd442a888b0f56229c11180f706da02e2002c39b000e001445d85dd004603dc1b680e113262572070c0070736001445d802301ee0db402e87d30bba000441f888b0f56229c0708c25139e215405cc2ff0172017e3b1805f11da08444b540e1800e209c1cd80051176008c07b836d00ba1f4c2ee8001107e222c3d588a7038607f457a885505fe017c05cc6550bf612cc25680b90d9a23b435d8549132d02e61b6822f1b8a0e7a02fc2ff06da17743b1876f11da1aec49388db132e2b9c61d89df06ae2a443078c2b019600962a6849904c9008e1cd8007000a22ec2ee802315060de44c9402387360004003883f061601743e980050fe21eb44138223184a273c1998855040a00740a5828d031e041401284a9004500960a580b91aaa038404585bb08e21b5a011c25f16361ac433481210681001e1cd8001063e210c1cd805d00020c7c3e0819b107620d43c7800704a6009413686cd0da21b54493866b0e56076421a89210ad6048c01182a7033a13a42f284d70c4a336c320805e804b0c7c1cd800100ba1f041298007107620d43c7816101ee17a401284ab095e0a6c2f4819b107620d43c783a519560b7c0ce877d0ef218f438d811d0246008c08189351a0624340a0856107ed00961f7802482c30c7c1cd8001000e01743e08161108a094c0cd883b106a1e3c1a9827d095212ac2578d690abe071c36686cf0da21b4c49388d90cd61c6c091847900460f4428b89eb03e5071e0cd8c0d074a32ac1bf833b05be1b1c0ce86970c5a1dd42c2850b0cba071c131427d83360fbc58e83cd056d094e18f839b00020584422805d0f82001c117819b107620d43c78dc719921b3436886d304a6249c335871b095212ac257854f18fe35a42af81e30a661d844f58b8109d218c407dc0fb04bd09b60cd8c0d04fa0e920b2c5e9033900960cd83cd163a32ac3278641074a250426881650e4a1cbc39389270c7a23643078123004a11f20b2c19b079a2c746558a35086a0aa43be863d0b26048a03ac165097601d44c7826d05410c7e1fd831f000e0774196830f174a36da11cc2390fed0fee00381dd073601741968335061a) (ReplayFast.packedGroup 6 0x1403086150b8e2ed42a080c9073e014c02b86cd0d9e1c34493814101ee17a456783050c2231f426e8b7d0905050618489e7170a05042908b4883c714cc02a8061000a0a6c11683d1066e016c08b800500c218542fb82db07e6078c07b85e9060e1304001860b031e157c1d28431162a1b340f8845f11da2fbc58b430795f20904183860706761812183c5ed0bde2c62120c4bd0af2182a0f1c05b05b60fcc1e885f10c0e1814254855f08622c540f881e308be19ec23e82130e161c1c31e88df023e11c4518422d87a2016c16d839f07e61b3c3688c310dce0fd41f883bf048208b214dc5330c2a0c1c14d831f06fe03dc1b587e1102e13042c78d770c1617bc1ddc57912e10dfe15b87e0863f0b6c02d81170c2a17dc3f084c102e2163c001860b0bda17bc0c78971147215e40f58816860f18546e3831f06ba03dc183895e86bb0adc3ef431f80b6045c2fb87df098205c4001818f147207ac3b988148537171c02d8533022e0c244e78af516920774107823f14121a22064c2db01920e7a02ac00500c201540608615063e076c14d8b2b109d03061b480c106b90a6e299861503de0f4436f8b610e760a6c07b435d8c2a0dd43e8433b8aee12dc58c431f8c2a2b145b080f7056e1eea14dc86d0163157c699405580aa0014030861501620a6c2e28a22860f2184260858f0593182c2bc8c04856f13040b8429b8a82252a058c533000a18543bf87c90f9e1f343e1829b0f8a02c41b587bb0f7e1304626858e853717c42c787ba80ab001403086150bee0e6c2e381db0f820b6c18487d500aa2d244e7425398321a8a0edc5c7144504ce17f899701971c6435985090eee2ab2064c0cb0da102be0bb81a080c3076c057881300c2032437b882d05b61ee445988970f6e00141cd8cc70a6607bc4528b6101ee2d2c3f1827514f2305402580570266094c42d82f714c2246c584427583de14cc16d86870d121a2c49388cf0e662c8419285ad0b5e0bec30785470c561624642826d8322305a129c46b08ca2ff431a41438e2e1c2c23f842d09b20d72099c3ff07962eba064c0af000a076c4098061108a04cc42d82db02860e9436680c911da070659680f6828702bc4098533028600140ed8061108a04cc42d811705b622cc44b87b7031e06440cb81c10d621ad435b86b311b21ccc31c8777182a09b40f1825301ee000c2f48acf0952194431383070a2a11ea136c53305b6305433781970322090c11d8119042634546c5865108ee194c24b8084838314cc45988970f6e070407b8ae7162e19441f38c14838314cc42288b3112e1edc1a9825303821a1c34489270e6609b42b4856b06760dfc307842b0d8d09b6299841b0a3e16bc1eb8b08838330540e0425386161fdc0ee81eb066620b44c38238828702bc00281db10260184422813310b60b6c1cf86d10d161b3449386bb11da225c3db8533182a032407b85e905fe30ec4b5899706ae184410880fd072503263fb86d30e360b6c29987610da21a2c60a86cd124e23b445988970f6e0c2c0a185690ad620b44c3823906660774102823b04861d5c108805701922c2468a862b13ba136c37842398fee039c11c424185b60e7c368868b0a66305437386cd11da016c1e883f50b2a117c48f8b0882871fdc368868b05b614cc60a86d30e361b3c39988b3112e17142d185a90b06050c4168987045a229429c8bbf03ba29f41788238845b14cc36787330d9a23b41e8845f0a3216bc58441438b8a07ac0a184311619050e29986d30e361b4434586cf0e660b6c0f5826d0ad6160c5df413385b6171467788a50a66016c1e88b9d1b21032e335868b172d0186057881303b600141cd87d90916032c18e8c7113621f8c5b581b1130e34ac030885b05b6050c53c804b026603e410bc2750f95050e6ea868880c3261c69581b109161ee4129813b045a12fc3ab8bfd00c218d2065c005091602bc42289590fee337c14d8929061a00bc3ab40b185fe17a416d839f0d9a1b3c36988ed0d76249c399871b0ec225ac573899706aa0d5c307861104222f6424c80cb016215a42b5840e816328a42d481f108be11645f840af878e02bc05887fb1ab2202440187870bba159c28987630ede249c46d86ad0c1e0e8419485890322065c0fb8d0a816300143ed814306f20db43fc80f70616111405882b70171050e3ed85dd0ace17ec3b788db073e0b544e640b1888a29f2057c5dd05b60c7c4e483c701620de41b680f7015e0b6c2ee8143106a1e3c2b38533042e02465dd83a50b1206440cb809116a612b42fc41438ace177416d8533177616142c48435012215b42fc84a9095a085c1d2818f0322065c61b814316a600f401d803f12761e4a0a1c223028629f40b4820502960eea10bc5330d9a1b3c476873308e203ec332879281f70b6c29986d30e3616a4367873318020fe4368868b0bba2eec2c480910bf212b42b68585000a138c07d86f50dde1bc434286fb07b2304c23140918a660b6c00284e30ede1da43b588db0d221c1439a871b074a30042d48191032e0fdc120803f01221a0c10b82c908e30ef41e08518886b14cc16d8817103a1e2c164856d0bf212b437886f507b20e940c881970cb10f6629986cd0d9e23b439983f9180218ac07e830306790b263b1876f11da236c34883a5182a06440cb83d90ca102be0ed83c70ace))) (q (q (ReplayFast.packedGroup 6 0xa2057c1a1015e17a417c861115a630fa07dc98901f62be2065c0cb01820014271800d10ca20443d98893115e1fd42f4898910860da4605812505f21b3436781e103da1aec49388cf06ae1844115817b072502be1d0839f016602ba138c50f04e102a622380a88077172462a402180760082128c5c904a109ce55c859c84e310844cc40918bba0242054c03b066101060208c34804302a40104265878227d212ac5c9069d094618989e6849310f44df42418b6e095211ec04116f9076e18986a4839306e465c419d81d608f206ec5c501b9066e2f887a68283186c6d640fd86123082065c025001a001406580c081f726244e789590b4d032e2f885f710221fd426089891086032437b882a81931ed44c3863517ea2a3a014c5b500521b3a060c00d0fad0226138827317ea1d4c0448b10804b0034460800d004a0324065800d06ee17743b1876f124e236c548860f074205dc2c480c081930034012800509c60324065cdcd0a25032645787b306ee0fea060c8af0f66224c3b7876911b61ab438283230652325c0654061832e0b7c1d2402581820324030822f001a224c3d988af108620ac0ff80fb10ca0db457a885905fe1a040c8819701fa23b435d802512d607244ef40fd8d9a1d8c1a0402585fe177447686bb124e265c1ab89df1522183c56780fd004903ee064800d1056210c07d80608267088c3da8da306c2324c134826f0ea6069c5888087056103ee16785cc81830184006800509c60302064c379019103063d988af0fae0304432836d07f604540ce882a81831fd4426884280c3003403088c0812317942f3872080c3018400689c91021018600688c1001a204403082db0bba003444987b3115e373429980fb012101860068811001a001427188af108637343eb853300c20de41b6882b10ca1fd416c81b104460f342548cff014705bc043875280c30b6c179405599161dd2006c0a300aa003400281330282001400681db0336030430a8061090e292c0f8cb3710ad076e30a848b1352260c450419b8c2a1f5437f87cc828318540f881db03362282099c00501820f4464587750d9e14c4512870b0d5a0c8c2d685af073e183c2cb8a6c8147001402a800d0146185452d81411141028e002800d0146045c30a82411082171429d819b0ba220bc24f810506ba03dc2f4813284830f4408b80050c2a003452d824110ae041412480f7132e282435842498c2a296c1e88c8f12a220a40ee8cdc8483296c1cd85c7176a32346978829048203dc1b58b8284830c244a8832f04922d22051c6150146296c3ea8a23046f16dc66f87f2828314fc4a64061966e213a02ac055001a0014030811702821edc44b88b3108a22fc0cd885b046e16ac2f285e7048233bc452424185ee0f442988a2516621c04385870711da1ab446f833d064a146407e81e5138108de17b8b7105ee0014271860f0c22161452786b1045b23645fb41f1890e26da011c191004505062b38061022e0034002814106ee2104677819b107220bc1e8853108f229b40b0c7010b5e18fa0a0c5670bba045c006800513ca1d8c3b7892711b61ab45ea860f15220e842c4817718920504677819b1072237442741418f5e223c4208329064607dc065c8911a1609b41d34061801a001403087d90916260c45f4061801a0014030837701471f04132884080c3159c2ee800509c627943b1870d124e2f546b683fa80ab0154006800500c203dc2f4800d000a028c45f85c50a7605844c1885b093e0bfc0658a4e814703dc2f4800d000a159c63680a30ec61dbc3b488ed124e236c39a8bd50c1e2a441cf85830b320b1c238814103fe31240f8853f090e33bc12889b7041e25ac42b41f183fe22843f585c50a76355c1788d390e39050616a839b1a5e1e2c677828d1041028e2b38c6d0bf501861858c8f045e0e6c0308cef117e34bc2b3841105e50186051830b191e08bc2ee856708220a9c030882080ab0034002805501ee003400284e30282122c4c188bf11561ebc15c840a828317a400284e30fb21dfc3e78141046e0fea0a0c7d9046e19c202ac055090e09f467787d480ab0c2c647822f00aa050442689830fe505063ec87bf046e03262b3806185aa0bca02ac48b0fb21f342ee82a6801b0154002806103e200343fd81170c2a17dc06480f71736063c11687da81930adc3ed400d80aa00140308615001a03dc064836b0fb61fe4260858f048235dc60d40c9800a018430a8055001a03dc0f8814101921ff408b85f70fb61a042608cba8283185400681170bee121c40383d10fb61304001818f15620e82006c5f1056e05043028607183e12dc00641f180aa1ef402a800500c2185424589610ba905062f88d33048215dc30384b7134d03262e3878080ab018400280550c2a121c52587f3090e163c2d98780801b15fc2ab830b06ce1b8c006801701a235fa02ac055000a018406480c103de0ca435386d10c2a302c0a080f680ab015400280610192030430a81f0845b130400141f1822e17dc4bd81e70fd213040b883c30006063c5cd41e3803200444f040c9800a018430a81e3107203240a080f706d61fac41084c10b1e0904471860b1aee17bc4c780190e390706410898f145d032616d8055000a018430a80c9109e0e7c36688ed0382050615b87ea81930b6c3d287a31106226c2998055022e) (ReplayFast.packedGroup 6 0x17d42f98a1885bf16f466f422d91e21ccc0f5822c855f159c15742dd91020b6e2b785dd06f617ec3b786ad12cd0b66240847f01fe114a16acab50fde088c57b822302de05a4043814b0e910b362f482610aa102b607f80ac8597128c46842c582a21c0215dc3b9076206e443c42b98ea22a9a15bc207039e1d6a11dc575050a10bc28f41e783ce08ea097c2f706f604ba158c8e51449060e0c18dca855b073c06042a789a62b5c67c870e853b0b7416589348243048414d887c82430174090829d1101048643a81210bba071c0ee89290fc90a762458d3f0f01048609089590fca24a410289ca824317dc090884d0fc90a6e2e283d2852f368c461417b86ae05ec308428d90f218a213ec86304d21bb213bc615000109d63b48cea84e30d54156860e84db182c30385ef131d034e06880d30249097e2d7841a847b26145124109890211fc084823c82c30b4c0b0425b800a20ac30b881a845b15cc4fe422b83d62002090c1211102206c1b9885c82270604089417d82fa1f2a10bc22101c2170429442158af22af2105c8ff14b907de0fb88f483ff23dc04080a483e303bc62e41ed842a17e20f0c2650de203fc36e83e30905070641085790381075e44f8cc710190716413889f036b07d451441ad85ee0be442341a783e221020d0c66d07e1065e17c8a808323121c235850682f3075c00b8d4e82c314cc0f5823a829b154c2ad829c828f350440641438bc212b432d41338bde0062051c5f3014504962f98d8282430ff41bc89d08233088c39f40df8026002c3aa40c18b8e0c245a38932817b20a411181e90e7d028e2ab83668053365c41640258ea6076c45e402389160172004c5c70d790016012800d000a002443287b3115e29d45cd85e906d202f417c86a303221aec49389df06ae2b3c30786110932008c2c28672804b0184051400580c2009400481170736001400688430fea037c01484c10f6a17c411180c102421d4c043811905d20b8405281a7029205aa090c7b50632052c6498367057609bc0d3839702d60fb40c6808b067e2c4208cc7b50402021c1058299054609a42bc81a7038a2c42060c4c10f6a17c431a80c1036a0204174816b02de04560a5835b01ea00d457040df804a001400680611086138c2fb881105b6275c06f83a50b161b3c0d685610459037e006881100c2210c16d80090f66224c457827514f2046406f821710b1037e0068025000a1fd426085f10012018442188110dee20ac16d87b3112622bc13a818f19ee083c08b87b5062218d445e80810b922d240b740c18622368c2f88c930f6a18d4111813315920ba43a98a850d1d028e00688428143217c2f48bee812317246a440618182003442c800509c600240518811004a041405087f50982024443282ff132e318435886b711da1acc26e88d90e2a1b343bb848300c22b3c512823c81231fd42fb830b0be218242af854b01220ccc0ff8c2703f6052c649836705763482048c7f5020a22bc4498b2f0436037c29e852707c2120c387871111b21ddc0488d9d0c21037e45183e50a4e14bc53681611449032609083348183003418480a310221fd45a38c76815f25b462240a3800a028c006885909c6002416d80250bee045c08287f5098202bc4328d8f132e063c65740af804a003400482db0146216408287f5073622bc44987b30bee0c2c2f88951170a18241678b2f0abe097c0e88533015e06440cb836106ce04f40c38397054a008c136823d0db20f9c50a8303019a050a051c00d014621942f4800509c6002416d80250bee045c3fa84c11b1e063c1d286cd0d9e249c308860f0b0a08b2057c1eb0861028e01280a1001a1ed400280a3071e0e3405287f50982069c060827b0be218242e48309015e2cbc073851104e2248c2bf841507b502be0b78169010602bc660857e8147002400680250142001408b80a30fe903063fa882b059e3102057c0df0949028e61c80d719ce0c242f883610b92324c6d18b2f026609da050c00d117902260e7834c8013002404480a10d9e233c00687d70fea20445238115108502860448009000a138c006886501920da4050839f17f202cc057408980120304012800d000a0e6c42c87d70fea06c426080c9014620ac2da86cf119e0dd446e4009824a0e6c060808907220094006800510ca1f5c3da87f505fe17a40d884c1029a1b3447686bb124e25ac307820f0b060024075816f02d204f41ab835906d6096c4158a8f134a0234178814705260b14052414d90ca2314605884301d605bc0b489a501160234178814d052e2f4c588408981820014012800d011204920bac17517ae16b419e408987361f5c3fa81b1098202245c680a39132088c046cbf50145022626081b10be20c2c67f80eb011a0d843048a65066604cc04481d11a410496060800d10b102362f8830b01d618240b7833302d200cc14b814906720232004c00d0012210a07dc92711da162410988e08197249c476817b02f2277419e40c990222c2c3eb40c18182032406586cf119e03ec08aca7510c903ee00687f51312210a065c0c9019603ec1b4886481f7032c064800509c600341cf82df059a02be1d088650f6622bc05740cb8192030400680cb01f6210a065c0cb018200341cf82d5022a20aa064c0c1004a003400285f10bee1fd44c484c110860324014c82b06ea)) (q (ReplayFast.packedGroup 6 0xdec414815302ce1284168822302961cfc0f687b1116222d421e8a1904de0a64017880483db1ec445a81530002138c14f82a3098a09a40178437018e0292051c15b0faa22f4000823109c606443028c1f014607b411b8a18846302bc26187f28147010442084e3032200043d88605183e08c42db8009046e28646c0882906de21ac3f982bb01460a340d78ae302be02fc098423789761fca118c4e30322134c00084a90baa123433f88a082b7056c1838357067907b6020884110fa219c1ba8577105107461c1831106c105963b6873903d9056e3f9816502b622fc00084a90082210425d84c3015e28643028577105207d453f4165860e1fcc0ad88bf000212a402088410f620594414836f10d60f744078b1b117a1a240b0820f199e378442b41658002130c25d8a19015e36020adc001008221043d885f702ca219c1b8837b0fe621ac41481d902b609f2000c0010679054e11187b102a505960208d1b108105762b3815c800322f40008617060d000645e800700021f540208841111e1ec43d7800510fa05fc43588fb0d461aac493866f11fa2874273842d10ae1fcc4ba880f16e60592000c8bd0002138c0e88231117e064411b87f284c3270c3804237943602bc303423183a200042c0804110821ec41b8837b0fe621ac41481af151e05a443c8149116a0eba0e8c4e300b906164a4805c82bb0104420880f1b72232c5bb414384021b0a079c169075e06144ca4001800222f2010cd030c25000602088411156074400087d501e622fc0b8800710d6181c30582f911f617a4057855f0d461aac35484250af21aec493866f11fa1a7c414827102f628740fa8143004229dc0cc8c1d0a160b320a1c28505060b5c1308c1c81e70004002887d008203cc0e888410f62346c1b8837b10d620a40ab82f30102021c0458879028603d20abc0f302ae03440a4815d01ea22d401a86330769055e0ab827c83b30ee41d982eb10f1000600081d8800f0104420860702e2182c057886b0af20dbc414400180020744271805d0c0e16cc521813f0ba9000600381190001001e2c08001917e07444d488a104620f44297845d144a1c1c37483f50e0a1ca438089270e1a045c2718041108222ac3d780070002134c0bf848119b618344358bd9159e067a118c1d109c62eb402e41d9917e160408cc04110820dc41bd886b10521fcc07180e902310746002833f10f9064630b805c82ff17c430b860682a30c940a886a282a70204043808b10f21cfc0a1c2f1192504b6431827d04d2056414f404180820c1a030c56f15fd010645e814302fe22dc02085d30baa121c2a081530fe5010645e817f116e050c096882900c2010419c85b70b660cb419781dd0322345c45081bf847a2c4a0c8c03503ba20a42b5811710ae203c6dc88e904120b4c07881d1196e34640db805b056a2284177809503221b8455f417f80c20ce4180885682a72d1c0a94143825a20a445e856b0c2e22fc30d8d01116d02be2f785ed143102661858b8512a20e1c4fc80a3013101863ea8041067225640bf882900c2203c45e80af116e050c1d5897311421fcc24680eb19be04ec186833a82871f544ac8061117a08dc2ea85d3027f12342a040af8376186c24583b9056a0bbc04a80bf1af501864b6840d0e7d010609f87b1008201841d689790fe5018609f87b100c2218c3f940618762018419a80af008101860a18041027e080c0fd873f168e027c04b81bf00c222f20bfc95912d20c8c1994041808220a4096c31f0fe50106407813f031e0ce442b87b103d6050c3ea812d116e223415288bd00c20ec408282c71b72244408e8cb100ae199c334870d11b21ccc241842d17b61594020412d89c60ce442b81430faa09ec09f812d0ad605fc1d880c305de027c0df8d01117e181c0b18b8516ca21aa0bfc3571a0222fa0a1c13f035e1fca09fc3b3075e0b1c1ab88bf1156223c3d787f3117a01841988b47116e159c0ee83230962177441485f90ec61dbc3b4876b0eda249c35087350e36054c4078db90aca0fe46008ca7125a16a41ea858908c2347c5ba864912aa189c377814300fa04fc133828082a734e44b6873e825b054c09683b310d616f4197832d0fe6311407581fb101e076445f83410ed21c140bf8a69116d07662fb8230825b0ce442b815310d60bfc0ec812d0faa1fcc0db8d73116d04b62d985bd065e0eb409685d5117907662de832f031e054c435832d006a176c1d8835506461cfc41481c303f6203c1ab88bf06e615cc2fd87630ede23b431e833910ae2b9c1ac81d90fa90d6619c88571156223c63f8b5686ab16f41aa832e86af185c45e41538b7a0cbc0a98355802e31120a9c5f1117e17d417885bd065a0cbc01a85db06461cfc41481fb03a215cc1af815302ae05740af83b3075e0b1c6dc857d06aa0f2c1e884431142115c23285a9116e33e43a2435598ae22dc0bfc61b1179054e0a9809f012a05fc6dd434f87720ecc1c589948683178c0fe882906e6267219cc8bd060e0ce4030833f116d0ce62e385d506720c24197832d0fe631145a38a62867f185c19ec785117d018630d806110f90cee034873e8673171c184832d065e256401a81270e7e25b45034333866a03b439f4331866a0cb41868c44864708140fe873e863f2d1c4b48c4517561cfa183c00510f90bce13e816a85e3) (ReplayFast.packedGroup 6 0xd061a0834f113e181c2f6826d104e0d460fa81be869f123449f434186820cfc44f434187a204a4406853315a217bc2f68a1f09861fc219fc48d05a109b613688e31442181c00e857902650cf60fa833b86f6159c4f941f7866a0cbc0ee814705ea361c20d41c58bba08f468381c48027160c00941c58ace17e43f884ad0ada0f443d5888b114e14c45148c3d03ba1bc4512870b0c7a07140fb883f06730cd4196830d184907de0fb80ff023d07161f4804b00b620340a380bd107e096417381c483030e0c69180c387660acc0c080c3008106a60ec82bb03520462199c2ed15450cc600b826b04461b8a191c3071546010c56d400b80160d3a0b9c00b02e503ce00580f283b3002c0ec431f8016253a096c00b02590bce00582f284fb002c13e42bb80160aea0ffc00b03fd09560058254860f002c629403b801600ea178c00b13290bae00589808543002c4a942278016218a110c00b0441054e00589028233002c45a40a580160f2204ec00b0839024e005841e80ef002c41b405d80162222024c00b0825011e00588b0808b002c4564043801621e2020c00b014900560e580ae80270b4c2d1400b80161ed404e8049008e02f40ae822704de0502005c00b002a004c02e80410e3a01dc3da80150016004c30b87570bba0054005801302a600742588a3a80830054005801302a600743da8041000a1d2430b8757008612341538754808701140a9809308de0124021800b0541017608c80150016004c17587550e5a0054005801305e21c7402e8041121e289202ec05d0e790bc63da8045001612341ef82f085d70054005801305d61c740498153008a012402183df060e11bc203430782b61ed2178c153008a024c024804308de1012175c11702a61ed41f48491056d054e3da8041002a002c00982eb090e122c38e8755020a054c689872c85d71ed408c861b056f05742ea4001856e000214dc29b0001085e10b800080bf017c00042d194960002048c091000103860708000859b0e7400041a38346000206ec0dd00010b06160800085972da4000425584aa0002128c251000109061208000807700ec000429f8eb60002146c4a70001076e0ed800085072814000428193060002138ca9b000109be67e8000849b258c000423796b20002118c6630001089e2958000844b31a400042219212000210fcc330001086e5df800083db089c00041d3843e00020e5c21b0001069e1128000833b14440004191844200020aec5c50001055e2928000828314a400040df8a46000204dc50f000101160ab87b5008a00143ce861b013605043c4409b802a055c3da848b01be0104082815d1a261e92022c0150016004c03b809b082a055c0228439087a1ed430d84e109f905760ab8045087210ec3da80490086121c2024157808a10e421d87b50092010c0ab87a5080e056e29c800082af011400a800b002600740ab87b90af21e343da80050f3a185c4b981290f11055e298855f07a212c451d876508e901160228789082e1ed404e8049008e164429587b082a71ed4002879d0c36050609487b4817b14ec0004045802a002c0098077017a1ed43d885390f4a005402280df00b601040828c66808b1ed4021801500160114009898b003a117426983d1125e12a42588a210f7102f604e84170b22012402380af8a4e0002051c4ad08ed01760d78043002a01140ce813080831e54020805d0232028c3c880af0f2a011c00a800b008a004c05e836f0e461cf41a685bd0282074c3038d810976108a0a0c6170f6904fe30b812994b6000205ec795008a011c051879100ba0d342e085e9009202f208cc0150026002c03b40af80ba1ee4051879106e2178c0248047015e170405ec0bd0c1e160c068c52d000102f63be86ad11f502be62c879481471e5400580fd18b101763ca809d0136024c0238015001601140098a9f062201741a8838300ef00143a4405d8f2a01062e387b4800f03441654001917a001c002887d00ba010400088b703761ec41dc83b3056a01dc05280c5093a141a03bc1bb07660ee40a08095031a062c282898b0ea2093420080768083001c00088b7091622f2003c8bd0fe6028c407800510fa01743d883dd10d6001c45f805d0146203c002887d015e000445b8d171142010442081cb11f502be02088410f620dc43f983dd10d5028e02e8007117e000445b804110821ec4051837106f6219c3f9886b105206dc0a980af097e12e450c80bd04de22241da829910f200bc4f18428815f05bc0ab82f2814708bc003815d117d017600088b70c360c1a003c307000222dc30a805d090e250c42b87d5008221041628477095205fc003886b169a237202ec8a10082210402e8cc7101d01763ea80411082000445b861500ba215c16284770952001c0d3405d8f6225d43f94001867a056c3ea88bd0002215c00480af09c606442ea805d10fa26e41c1812907650176271815b0faa0e6c02e40018082210417b8001014612a454040af8146379445e811902b61f542718191015e215c5da813f128502be45e815b0faa138c0c8800510fa046400083370fe606bc25d84c307660ee40578a19056a360457641738be222c40278c52823322f408c88bf02b61f5400084a909c606444d48173114104662c080a382b61f5402088410146219c45f811900021fcc0d7837110d6)))) (q (q (q (ReplayFast.packedGroup 6 0x5ee0fa8b7682a303940868150804f249c35d83730bba15ac0f582d30a66318c5cc8daf0476147c2d780ab159e009c0bd83a087a7307c1e7c57f08420baa0dec415084215ea0d5c1ab037a01021e6c0cd07c90eee2bb83ba8793185c2d981b716460f1e09b85d4853b001443f405d80ba0a721dfc05d11a9099602e8264833f01740cf43a780ba2e021d2c05d1a3d0e8602e83ce873f017463e439d80ba24d2042c05d01090e6e02e8c1c872f0174316439380ba1bba1c8c05d0de90e3e02e8658871b0174378438780ba18ba1bfc05d16ad0dde02e8b1686eb01745184083844206bc041815582de02540d9800302d6038c0aa436d89c20a5a1b0cbdf085a2b0213bc61704ed0d7607f860a813f027c575435b8a660734410805b14990d661a0861719da20b21a0c0e701de0cf400289690e91047e348863d00ae047c09180f9016629541a6433d800a206a02ec05d1166112c22684490bba2e1a08ac15d0229017602e889b115e00140ae8877148214bc2258449088e2ee202ec05d115e057419cc15b148105962b3816482f717a40bd41b58ad606d2199c1b906650c66271861c85e7138c24742eb89c6131a174c4e309890b86271846c8567138c26440138a0a004a14bc50300250a262808012837b06f400941ab8356004a143c4b900250a0e25b801284fb13d400941bb8376004a13ac4f7002509a62348012848f13e400941d789f6004a0eac4f30025072625f8012836f12f400941b188ca004a0c2c1b10025050e2608012826f122c009412d8c36004a089c1b7002503fe30c8012819b121c00940a9948209dc2e9405d800a21da01bc53f1296061200ec15d0ba5004e0e4886901fe001443d801d0fe2089c0668013006e04b41d74037850e0172009c1c910d2001443d80ff0fe2089c066801d1172004c41f81370bba050c40685f704ea0b1c08c80a9029212a455088731bba075c2b3853303de056c2fc876f0ed21a4439a821a803b1fc4002887b039221a407f801d0516017200ec1c910d2007407f81d5010e0c642db800510f6089c06688b9002620fc0a183af05d627540d982691a8a0a64017803703ae056c089401d839221a4002887b01fe089c06682231172004c41f8137028617dc1238ac71b462aec50f80a905e610ec21c83af05d6052c4ea8269003a0a641b0802f03ae16cc08985cf1b91044e45c8013107e1f4c002887b039221a40a1880d080e0f8408989b910aa29840828252819b03fc1d480cc848f03fc045824684eb03fc1518a13010e0754123422783b206941138119070a0ec2123c0ff0446021c040801d00860a5a105c2e905c201020fbc7070b560d020a1c1430fe105661c1831101c1050e07f800510f60b9c0e4886902860ee406683ae828703fc111822704fa052c0ac81430039078654a86a704e907260e4813703c201d6105807483c3159c09b40ff81fe072641f8013117107160048d6e82af0acc4d54151861225f40e48307008a091c098414792b601cc01d411582b6175a07fc827067a04da066c1370fe2010c0d98383070e0e142fb82230102033407f8167156e0d6c46684a1003a2b8421f8759005e080400880c70452155423682830c3903fe06684a90fe2088c09b85dd00860e0c42a8c251bde20fc3e982f701fe242c2af85f90c7e1d8a07fc2f703ba0542066c7f10086020411181b302de0bcc6128def022902a602e811905120524179407586e2234a009c0130fa601d4196833501da051a03ac0130fa601d40a38cdf0fe101d60ee80130fa604dc0768205065e209c18580f70bc60dcc00987d3026e071c14d889e802704dc2ee81370ace01d429987ab1116229c19c81dd06b20f5c1ea80130e2e1c3c38987110e2a18f4399871b0eee0594600841b147e12b42d788d501fe0334054811b89ba2a42054c8a711161bd433c87ab053a05142d185a9159e340c05480b50235004e002887b026e159c19c81dd038a0d641ea83d700ea14cc3d5888b114e004c39a8c0108360b6426c81e08027001443d81370ace1fc419c81dd038a227c1ac83d507ae056c03a853302ba1eac44588a70ed21d1c2fc84ad03c207dc612819d12d2073c413801302ad078628581e086b304dc03a85330c76329a03ac07510190d0646f82ae828f0c34187801c826f04dc002887a826f22e445d8341107e185c0a384a906ba04dc4ac880d067e227c1e884750e0e237c1ac836b83d62c4a1aec8b91176185c15b88b90922056c45c88bb04db05745204147828e0d0441f88b91176185c30385bd0b6617b4521832f065a09b41ae80350c2e17540788c8111d10d7645d8341107e22e430b86070b7a0cb42f6826d104e07742d985d5091a06fc44f42df865a0cbc01a88e914c608220a3c341107e22e445d8617028e0ce435f81dd104e0d74303860b14860b7c2af87d305a6056c44f8369997e28a21aec8bb098612ec50f88b90c2e0d0441f85ed0c0a157c254833903ba05742e9815b113e0f4465e8a2886b3209c4b48a2b068237c441f4341868222e21abc58915161e821aac19d00120c4c2e1434f80860d8a0f3c2d303cd043e087834683ab0c5c0ea434191760d04006c00d161d0d0600688bb10f60d043e9834f113e0d5442a82c506ae11dc40684a90a7e2eb21abca61058a2d3423b8865095205fa1aac15b17690d3e1f4812903ad) (ReplayFast.packedGroup 6 0xada0b1c96902262d1c0b18335040a01220a9c3b3077204640c3896902a60acc5a3823d01de0126024809d05d1054e0a9818312d20ee417382e304520ecc08c818703b20c741ee8203168e08f407780a501260f146ee815d01a108f619a829302cd080e2658ddd01ee0bfc3fb85e304061c620c1c3b3077207640c182b30479060e08c8969168e2fcc0c18293066908f61d983b90232063417381d9076e07ec4b48013047a0a1c0e48b4717e6060c6078087012508f60ec81fb076e0ee417383b30232063400987ba840714240ae809502a1004e09b81390572004c20085d8839b134c5d04103908600860e680051066092c09681290ff614dc41a878f047a080c3e0805b03ee0f4450484a9096612b43ef870f0dca1dd408983f508ae117c14b84cf0902040c010424d82a600b2125c24b000a073422e8845128a134c09487fb07a225cc016892f09520b2469a424b89be0732123c3831372020c6b741cd839a20e406682470f82092c180882e849700146ae81cd10721e140664247907212340e642178ace1332101c217040508f609b823c842f085c298884507a2091c2548283036e11d46028b630e0e24546c088df0a3e00b409481eb0ff5091e10b8845144a1c1c09488df0ff60dac5a2802c83ef0f4423a81f7147508f615b823d025a080a11ec1cd056e137c10bc0051289080e0028832839b045441c4189905e2564101832f065a03b40c4874b0ffa25a40168973039a213a101c32b0b7a03f40ef88590c2e080a0fdc3b307722afc0c582b50081073614d8858834306ec07f83b2812f04b404b416d830e0f9a09fc13f0fed05363568acc81eb0b5c4f440f3817a02a2015c02b10b1017e2f4805e813716e404d8605183e15fa061c1d3151102ce0598c22815f0c0c34a409782260ee2018c3af000203cc17880f500622f0a041c0c3076101c60c8895b00e100b60e680af105a00b40a68816805b02bc41681cd1056171c041833d005a29c443289b901f23342016c0af105a00b441585dd039a273c1ac87dc810702bc4168581039900b6057882d012e1fe40e683a1005a07ec40b402d905620543ee802d022e2bd41568082829b0a9c01640af867a17dc0a6882b02da08bc0d080af102a17dc0a681cd005a045c10185b30be207c440c8b65102d080e30283d30c0d068601681cd015e205410187f903420d6a101c96d1a7231720d0c82b02ba0ce441540af8bee053441581fb176e06840578cc70ff107ee0e6830100590736415833d025a025c3fc802d012a208402d815d022e073466388151986205c0f8c30905bd06f609682b68343056c410416d82521fe2070c2c51449036e0968128810720543ee81f1139d00b6415802d01b600b40a6882b0f7e137c14d8820805b020c0de882b03421efc0708005103607ec01684d303fe206459e83eb02d907fe0bf819b087a0f3a016c7f9035e0ecc1dc82b503fe181c3028533013e0e6404c8815005a2b420ffc1af07660ee415a85f115d907ee254817f0fba06bc5774083837a20ac0d085f70f7e03842e385d518b6123441081cd08ba0014269881b125e12a40bf87dd0c0e09342de85ed0bde020c2bf41bd8f7e20ac09b81a1000a206c0dcc15d00c506863df882b034204dc15b41a1905a1efc41584df02db0cfc410414d84b620b2070c82b01c22084246828081c320ac05e80e1015e137c41640e1905604dc2ec80db825a0cf2057c25b012f04a44154095819a0b42016c33f0399009e1b98ceb0ec61dbc3b486a10e6a009a015c29d102206e4015802d114500ae015882b02b22194004819112b601c464480e1068e085c42182f501f20dbc1f081f504a60c9a038c38b008a0bc454b402d83722044015882b02b221940168843047a2e2c589402d85f207d41b789d8805706441738095008a03844e98201049e00ac1518095008a03844e982e703220804127802b005a0d1c0ac87d700e206f450882990aae004421e816d0fe901c607089d305ce0644100824f0056012c1a380f90b82002450b807112b6228c29781590aee0ebc14c818f04f20af406883d107c2068204ac1590322002456a89d3069a025404b80710a5e0b9c52883151692036c2e68843015e093c0a689f1053d053643282f90bd2142404d814d03fe1fd20a6c1dd0abe361c28d40af812e0b9c12580b7015e0a7c04d8279053102be0a6859080e30b9c00481910482095c1a48045071201c41f2814104de02ba0dcc81100020a720a8c3e501a102461848090828f019c6a5410f836e0a0c00c406d8716043a031c6170ba900ee09685d48003064412a8001059a093c033806d0017274c110400184aa0004036824b04820882000c19100120fdc04b800102a207ec101831480030fdc04b819100120c4c1a6810d001607e40ce80010b2210842ac83db06a9002e0c8831300120d3408683f70372025c12a8315006a00cc03181b9027600ec05e814704d20b84123800a84d30bcc1344315812602942c8829e86270c4c18a85c107ee06e404b819100120a7c1fd83450b2204c401a809287f70fdc0dc8255075d0fde12a8045075e00ec05e81af0fe90fce2cd8390820f041c24043f1816a067c27643ed95ae12c43ec43e782d200c40b540b5816a13b21efc19f19b502d605a84ea87bb20bc1ecc32b0fc105ee2b9817a874312c40f78dab02c9)) (q (ReplayFast.packedGroup 6 0x1f9203bc22317ea2a6404640498a62201a023cde1008e07b4183402986f606a4561401d8706076a00bc7530007027400180e503d200a45f980ed0e79000e00b8029000602dc00e87cd02ba01dc26f87d8803b000c00e4029800600a400ec15b003900a60ae80b7022e000c5e385d4802f0014164809c8007005c00282cd002e0c741ee861703d20124014809d016e0c242e38af5083208143c28757019e26e422a80028053045c014861701a900a600b809d01ca03f442d802915e903f604e80ed01ca02dc0f4810e81ab00140a9401781aa005c04e81e917e603f44ac873c81fb02740f483a281ab005c04e80ef01da1eea00bc01701aa08144a8886516ca02da00bc0b7054e001404e80e70fca005c04e8617047103c643a86171149035608b809d016e03c40f483410c2e0a9c3ab409d84fa0cbc1878335040a03f404e875505ea35cc05b409d81aa09f419a8205065e0c3c04e85bd016e04cc30b82030c0a06bc13083b882671d5c087c4df05361c7206ac00504fa0cd410282b88173142415740138232063400940b7816e0af415b40b783d2033405b85b7065a0cbc01a80b90e3a2d1c3f540b9816e16dc197813701a902de15e8137079a033411f82b1016e035415e85d3056208fc06683cd026e02dc0b681e9114a0a8c05c871d05320a0c0db801081730af415882a3026e2d1c0878132816f174c29781e9066a0cbc5c281dd040a170418788650172024c3aa871d00b62c0434380b682db04dc06682b101aa1fac089816c847f0ac415e831d056e04dc1ee82b1047e273a158c005059a0af4002809510ea054c090815d0baa03545048ba30d622cb206ac0050592035415842a38bda0a8a099c2991442181c078824b04b604ca158c2bd02520fba06ac1e9074608fc18e805b01aa0c2c4328b0307b903560ae82bd0ba614bc196803503ba016c11781e9079a0b440ec83b910ca055c581874b0562035428485c301a215646ee42d1857a174c297832d03ba0f340d5826907620afc16180d10a120ac61e882b0847f0af418485c7049a08fc5a442bd800a0af2166ca8710910af609682bd05930d043f242bd800a0cd410281fd025a0ae649e874884f70ee455f82b5049d061e1218376805b061c0164049809200b20a3c147005907fe13d81fe813709ec04d42b3877600b204fc27b013d06a60d4802c83bf077c01642ad866200b2105c20b00590aae191802c83e309ec0f841a3834600b2138c2710059026613d809885473604016417382e600b20ecc1d90059034e069802c854309ec4744215842a00b2092c12500590236046802c83e707cc0164223844600b214fcd7700590a7613d8c028533238c016429595b600b208cc1190059011e023802c85272a740164291959200b2147c3b70059013e027802c851726b4016427d934a00b213cc27b12dd0206040802c84df0a44016426b851600b2134c2e30059098614a802c84b715dc016425784f615fa043c08700590956135802c84a70b9c016420984f60822127c27b05dd022e045802c849715e4016420784f6081a100c201005907e60fc802c83fb07f40164205840a00b2121c057181108fe0f681aa846317bc6cf41958bca30a209cc139019e04ea03dc07b0c2e1f5a03dc7d700ef08fc3e6810b0c0e06e403b819500f6360465987bc80ef08fc3e681b900ee08c211fc15b0ba508c63e281b9021634d41e8826108f9042e2d9810a8407181c60f82ea80ef25440ff819b02fe08142bc828f00ee0baa085c10b005a06e43eb823f02521ef44b987cd02b6290a085c20302161f32101c1b90be21f142f685b9167a1f5c3bd871502b6354c1f08230821706e459185790be21f1459e87d70ef62884395810a80c706e43eb823f0406018c5da815b178d08fe30b8202847b0b4c48042278ad62bfa10cc045076106e63eb81b9040700143e341b9801a080c0dc802d144230b430341b9840606e406687cd001a181c2de83510f820cb40ee81be840706e406687cd07a200342548203079211d46c08707005a237c1b581290f79080e14181b7181d07a64b4802c832f16a415585a0830f061455a82d504460a1c0e481e90e9104460ca87ba820f04145828a4e81bb354c083845281830a0c0db8b108037006c0088019078902960ce80a4816f08fc121820f058e03445d983b08063229422e83e501ba134c018885b0a620f444978a090fee1c3c372848107da0fd407c81af1a563272018c12b0322171c10c80f700020a8405b80c105ce0ea41d682ed05ca008465a8347022200c42548196816f0a8400085c7017a064412083491692095c1a683ab008a035c05b8166830712c4452416d851a08bc00288750b9e14bc0b6802d030e21940c183b9076612a404f8043017603140b5814f0f0a0db20c3c7a3004d05b6146822f0bee001443a85cf063e07641db884f03f60ee41d980f7023205b40c681870f0a004c3e68b3700422d1c0248969089e1c720c1c22f0bba001443a88830f46089c01682d30ade17e43b187690ed61db449387350e361cac2d180610b1216140f58ca7084e060c0c7811309da11845ba4183800a21d444187a307720ecc15a82ef014e10ca0b6c5f706e20dcc010802d168e01244b4811902da1c720b1c31f0059054e09087c68093054c096896905662d1c5e4804882a7054c0b182b304fa) (ReplayFast.packedGroup 6 0x14fc2eb853f0b6603b412c806b0e91034e048883303ea003419d888080bf0244419885d01a614240ae800d1102297402f86a281a72174048883305ee17a438c409580261f1c0488833019a26dc42482c508ee12a423c83cb05ee14fc0ae800d012a09c444085dd0242037c204840300d606c40eb81d50e92016c47580d316cd048617b85bf046e037e1f08106819f004c3e34091800604840b680df15ea094401a82090e92033c04840df82da037c4b6816e81bf05b4001822b02a62004001829d0ad60da443a815b02ba059c06f819d02dd037e0a080df041e160c0b08afd01ed05b619a8153139e057400181dd02da200414e832f0b8215ac1b4887502b60b040b3c15300060a742b5884902f2231c07b87130b06059a0bcc8490e861c34463416f8112039c3a4416d865e0c3c6f641678a66057431c88df16da2ea410d402982ce00a20b5c16b0051050e0a1802882d307240144163850e00a20afc1a5005102060408028810f021c014407f80fe00a20abc15f005103a6074802882ab06cc014414f835e00a2071c0e30051039e073802881d703ac014408b811600a20a5c4c3005105260a7802882730524014412b829600a2093c48505b1045612982aa81fb14cc11340f78a6608f2077c37b02f503b618b82ac81cb000c16740dd800607ca041c24502ad00fe1848c8901060d2a01ec03d007e29cc3c9409d886e0b82023c4b10952011c014407782de00a200bc1df12b207a400b405b82d200a202cc4bb0051011e0c2807680771a8438b40239022008c001803b10ca17a402d830d065a0774023881306e60162023c05b061a0cb40ee800302ba011c520405b80b6204c06e80e503ba185c01d80030542082401a803302ba0cbc52085bd051a181c58984a900521ce404e872b031e28d2072c1dd000608240df8035100e0cbc0668cac80b7016c06ec32d066a0c3c396808981de00a202dc003007621941b985e903ba01660e38807022a1604066403b80062e144a88035041225440ee81cf1bc21ff401d800302ba174c023c1bf051900ee00987bd0c2e04b41538812805b004c3de4023800a2002006c00d0129004e0028013004609dc30b81210041008e009803b02ba001408b833f00460084094800302a600b42ea886500b206244d98883008d01664e7830915ea03b409380890411011e26985e9167a1dd43bd8777060a1c5431b8d6d07a20f5c06e402380260cfc01d815d004604a41f2805901ca016c023858301ee17c40ff809b046206bc06883b3057e0e0c114831702f103de009803b067e008c072805900b607bc43285e906de0be446b89c680b7134c3d1888300b606a40d6884f10ca2cf42ef8b310ef6084438a80dc81cb008c0098059007625cc04bc1a91366219202cc03b02ba2904094828d08ba0f44269892f095205fc014886502aa0a7c1188a210496269a011c15d0046175201dc15d026e00342ea402d822e000c0a9884d03fd004e0098785002600ec01640478a6608f40e68742807700140b68880805b004c0168005110200c412980bd028e12340398a890346074c07e8756805b0a6c40988970f6e004c01d8021114a00b4033885a805b004c3db8813114a2824372853307a21dd43938005110211741fa8059000a045c0238865159e2c94016406794121b9429983d108ba0fd402c87750e4e1ac403385890b0a025c1c783a71335025e0be817519b5019e50486e50a660f4422e83f50e8a1ac451982350f4100b626983de8027001409b813901ee04dc016812d0bb202f409681a9037600a40b1828f012e0ecc0fd8012805b03dc2ee813700760084002802d01ca0e54400402d8fc6061401682d501d20aa4254813b10ea019c1e88737100103de0c0803b004204dc00280f705ba039440040f783ea0dec675876f0d5a05742ee81c7025a17640ad80bd051a1e8c07b812a830304dc0028139837a220201dc005022e054c09c815d007504e608b800502a6000c09c816d853622944b981658062204a09cc0030b020dcc09c886482ab17a426985f7005206bc11883b90766027c15a861100820fac05d84a902a904fe26983f08273213401440d995c60d9c1af818b01b104ce12983b88257201c464884e822706643cc812281fb0c1c09c40e5826e0a02003c007052d02de0898028813b20f46e5809f075d00a601487f4811b17ac442405b849a0c1c1c48269076100a6014815d0ba6056c3f5852f013a1f6c046802100060b4c0f5856b12e60f1c3dd81f100b632dc3f0408d82ba00a42e9815b016e1faa014c0290fee185c0464029811a00a43dd829b0fd6039426f812c805302743ed80290042000c0f580fd0fd6045406684b1021f059447e8a6881fb039404e87db0052008400181eb0a660b4c5b686890d1608b43a38379042e04b43f240e582ba02743ed80290042000c16985d302b61fac07287bb00b603f457440f7848e009c07b40fd813a1f6c014802100061a24399836a81cb137c1e3402981ca0a6c2fb80fd01ca02743ed83950052276c09640e581ca02743ed8395158605742ee85670bee03f46f089b90302313c096403b826e00ea07ec09d0fb61fdc3f1839481cb1eec05b87eb0fc20a9c00287e501ab04b404a40b7813a331c3ed409d811a036c09f89db013a057409587e1145a0a9c3dd409d8a7e09b43fb408d800a))) (q (q (ReplayFast.packedGroup 6 0xce0be82c30bda1642014c0ff037609ec0d0401d949e318408387190d6213641f1850b11b21b6c21683928003001401b801d01aa1ecc0028037003a02dc0008039007608bc0138865005e00cc1ec8009038a0e0c4dc81a703da0ebc1b2824f0176035c0144033800a00dc00e8039007608bc00088930f66009c01787d70a6607ac05b85dd07d215ac03185890b0a014c19a80570065014e08287b3112617741b281c300a6015e3b1876f0ed21c34348870515ae090c1b04033820a009c0f5822f0bba15ac2fc84a900ee00cc10481c300c616242c2805385a615b42fc84ad07260e4436d864d0d360f8c133848306fa1c5c02b80530d42301a031c53305a615ac5dd403b801e00e63d980010bba15ac08181f506f619c43b787690ed61ab435087350e3600e4169853307f230042b2806101ee009c4bb827f04761624055807d04ce1a4c3234039820607d42fb818c804b04bc081401d8ad63404000c005006e000406a8005006e000405b88c101fe050c0a9860702e211440d880078882001a000c005006e000400e8013003e056c0ae8a4106020f644e782510471007e3ec815d00f5007600280370002003c117802f0fae0c041ec89cf04a20d92007c02312da0322000c00f0002040c0fa856b002a00745d783bd07aa00b419285ad0b5e106c398873b0e721cd4493863d11fa1d1c5838b73174e287468180f6803b040c000800f002a007c0fa8005006e05740ad801c802b07d42b5833714be01ac35186ab0d520ef447689270cde23f446f871b007a005200fc10303ea001401b856b11261ecc460801f05a62ebc1eb83d5004a21640168329064a2c8406f82f50b5e0bec1c185f106c6106c09e87310e6a126c3a38761077d00b60fa856b0d561aa447e863911be1c6c50e81e7180203dc04289c4804b2ebc1eb82f714c21a3435186ab0d52084c10888ed0cde23f446f80eb03260dfa00fc1030f66224c0fa856b0056062c35186ab0d5223b4493866f11fa237c38d8015943a146c0898357010a16ac1d2400f800a040c000800f02ba14cc29781f5006e005400ec01f09a6007200fc0a9102500760ae80f3023e216c192819100e21a8c6488346802b040c00081f5003d003e299800b860200aa000c10307d20004016801500161f5c3ec815d00c601443e1400b800a00dc00083e9005a00541698207020607d42b58013029e2304269805110b20074005813101f20434240870f0e66003c28f80df07960e0c1888025044201fc01c400f829e04c407c84810e2e1a8401d85f1001e0742005c01300d2002a01dc14f0262050407c8079090200ec142401d820607d40c4801d0596037c07c814c80a3134c16982f703ea298434686a30d561aa4109870d0e5618e410e8108805b14cc00ac02d1021000608180e9020608bc002803712b607d40008013029e01cc460802b05ee134c00a832700a2037a074c7d70fb2057407940518be2014409880f915c61204698805a80a3001401b814f00a203a40c48279062e0bb4092401589a6001401b814f0d461c346a9848107c203e40e681310b0600540c44135872e0efc33b81450cad03261b2893d019101be1d883b902aa0112036c20f00d9002e037800a81b304b409b85d88127036404940eb96e604d450e839b06ea08cc51f40bf8fb202fc42d40b984a602e2017c14f01d60cbc5c28335061a08240178033026201dc01484a114210636081802b13f623020c5c10314be00aa0c4c0e904c5059e1258166830b1814124860683030d246238346800f050c03b800702d505360a6848082fb181460f855304ad05ee6998c1f04ad05e660f831a82ef048442d416f8ace01d20b6c003002e1f5a0a6c717029a1c3a0b3c25b134d05860dc87d8824f30040934037806e21fa024c5330091055e05b81d8811f0c5c0474091829202440b5804304de0d7a05fc2c508ed024e0a782bb07660ad412780bf026203a407181571b66024a0a9c1430c1502662f88171013234ca0a0c14f00ee04c40148059142104961a7813900810486126815f02aa046410c40c78a62228a032c06508ce031a061c0c3060d047e17c82f710de056442d411d816e0ee206fc86506de040a069cccf10b1033e0a4820c8173053c1dc40b18296182a056c17f006d0246040816a811f0954076814906cd017e0958124806f033c01b8801012220cc0f7808f0ace220413b80b110ba0be419286ab11fa15ac02f8476811f024441980371002331c43a81ef0a6621c43cd80ad110209dc047841b0a3e28fc600800d0b5e0f5c1ea83250d461aac354870d0cde23f438d812716e611dc5ba84e5032d023e39d87390d5a23f419282f910ba023c0b840ad806e200404888330742331c0f7853310e21e6c5d783d707aa028c530832510920bd42d782fb1122171c20d86fd0e621cec39a870d0c7a047c3a38463032e0e7c1c3811d02ee1202051ccc703de14cc35186ab0d521c3447e88df0146106c04280ad04c902561ba87ca80d707d43848a5e806f01ac01b8875012220cc07080ce80d721242e3803710ea0f44048883307ca289438380bd0322237c05481410172220202fc4a9070100de02f853f012220cc0358881006e1f1c18088490b8e02a2035c78500bf033429f8013136e1f1c424805f01a60254095806b03f208043a4406b8272082c0a4812b019a) (ReplayFast.packedGroup 6 0xdc00581bb1022076412982950086020400a8333031209d4011400b8002002400b88650016275c081800d11820dc40f0400d8002001401680368017000400480170206001401b81bb1022007c4608dcd00e900260028009006e04b400081570012002c4328001000605bc01040098016001401b8001001a00ac004801d005e040c4eb80298bba159c2fc876f0ed21ab439a825f06490076006802b000200240028037016e12a401180e513ae040c00584b3095a1ecc44985dd0bee37342998baf07ae0074012c5330a361cc4493869505f60bf461483be803b00040048005006e02dc254802301ca040c3eb800d0056275c0058533175e0f5c2fb8dcd09661ecc44985af01460c92004c00b001217742fb8dcd14ad0026432800d10b2002c004816f020500260008005006e12a418480b7001209441b2807700b602040228d5e801b224c3eb800b0bee001401b80011b9a00340178103003a14cc53086a30d561aa4476866f11be1c6c1fc8c010051007601283e90002001401b800d005e040c17b87d70016224c2ee801c804b00040028037001a00bc08182f70fae0d4c00587b31126177445183d100aa07dc38484ad0966062c64a80250e0211e2012c1e50062142c057802480630efc09a80cb0cad00be05b830b01ca008c0b481631622017c06e8334801b219400588930fae177400682ff14122dba011c07700b6022c043812b02922c440118752801b0bfc00e400b8002001401b816100160034096812102ee050c0a986070bde0aca006c001000a00dc01888930056230401981ef198e03fc0a988650a66157c17c83250d461aac354870d11fa237c598808d17ee049a005c1610002001401b8031016e0cdc017812d0266002c6638a610d461c3400688a5017e03342548b7b05110036096814302a6003430385ef0381002e0058812805f0004002802f006d00ce460885901fe17c4013838303a206ac1da829104d603041ae40318206000c017c8c1005b03fc15180c1165100a61ab80950f3202cc09140278be2013a012c1e5032a0efa011c5f301d9007e07f8132802b023c14985f50be6022c588400f800217942f483f2800f001401b8001000e2044409861700170a8c0c285ef02ce02c44d34007800a00dc000800b0006040c0ae80f30062002c0008003000e040c002803702ba03cc3ec82530602057407980bd10b6064403882411aa20602005c00700161f5a003c00f0026001c0028037000217dc18c80b8800f00040028037000e005440888130c2e025a00ac005006e000400383e9002e040c00a815d01e600c200ac00708ba0fa40028037018e00041e88253029e0ebc00f88650bd20bcc4e380150ef6012c639401f829e09c402183850312020408a809d00ed00560a7813b0312072c1454007800e003e0098810800f001400380251145001e00080170206001401b825300e6256c00981471512068c061802b041e1d4c17b800701f2038c0984007904a0d0a000c005006e003c00a822f03d6001c2ee801f025a02dc08e83b3013e0ad412780bb018a00040e381f706e612a4432816b052e05242704001800a00dc00780230206007c0968015000e0574000856b0a6604741f285dd05a61e8c013886517462eec4a882470112039c2c18083014a0342011c01505b6001a00fc00709be005400385f703d600040c1810e800f003c00f801505a607ac000856b002605841b480071149007e0078023000a00dc00f8015045e00044b9815d114a03c44278af5139e026c01f8035006608240d38150804700544b980150206007c29981eb001e00040028037114a220c078884f005a0ca419280df05ea17c40cd83830071007e0028037001e008c0818015000225cc45287a3110603c4014801f005e21942f8819b0616026401cc62902f500be29982d30ad617a417f8b5b1776161401780fd01ea116c5ba8afb0efa1dd435c8c3106ed00be29981eb0e861d3c3a288ed0d2230c40c34029802a08bc002802f006d008e00a8973002a14cc0284015801e001401b80150046036c2b58d01001e00540118005006e036c00a8023001e001401b80010252185c018402581e204a200ac015020607d40008025005214c407740298206001401b8807109e05643af8864802b001401b800f02060054096804d000a00dc007800106a200a200ac01500a500a630b8038802b003c00280370c2e00540008103005215ac01d845d02521ff40da87350e8e16a4163806e802b040c0078001000a00dc00a8049000e204c05e80d901c20582003c00f000a00dc09680b70286054c0bf86070bda001c12b4049825a00e200ac001001e040c0148053002a0122029c005006e00040b2800e802b001401b800f02ba0cdc08186170be2066c05680f302f6155c04980150f79012608180df00760bdc12e403b801e000400280f1007304a440340298a6201240ae80f31149001e51e8006801f000445180c70f66224c2b580290bba003c1b587310e6a249c3b487470ada17e403080f7095a117c08d8d02805300044518005006e2304007822f12e6150c07f8039020600a442c800915ea273c01f82a1006a00cc10f875280530b4c00088a312e607ac1178005006e15ac19b802906d21f5a014c0ff005202640d0403980020d44451400f801e0004451810303ea06d439d86ad0315)) (q (ReplayFast.packedGroup 5 0x840f78005006e004409086170f6e225c0078baf07aa004c17c83250d461aac35489270cde23f446f801680270024007800b000e14cc000800d000600845d783d707aa001401b80110242185c44b87b70b8e07bc4328de11372083c07c8013002a142c2f28561004900561c68891064a1a34355805d0cde2d3a009c00909562c6c3ba874c801f00040028037001a00440908617001d0046004800b000e14cc000800d000600840f78013198e2ebc1de83d5002a004417c83250d461aac35488ed124e19bc47e88df007a005e5678b2516e6287451f839c8023001401b861700020a8c1178865078617c40cd808f029601640e080190022006c0ad80a504490056004800b0201004e004800b000e14cc000800d000600840f78005006e003c0098353002a0ef41e080a11b09005600a8001000a00dc006800f0026185c00487c3067e26cc4274015800200340018021000a00dc007801305f20d4c30b82a30012002c003815d002a17bc085833f002e27fc033401783c6070405840158c0e01640bc40138c2e0a8c43283c303520442007c00d0016004c3ec400d801a002400580070002001401b88c1001e007408b810313ae331c451801510ca0be419286ab0cde2dcc351892717ba23f42998baf002e0f5425484ab1b1e057c0aa8041054a02341cd401d95ea273c0fe8364802f002400580070a66003c00688c1000a00dc00081ef198e2ebc58d88a307aa19a43ba8b73002a219417c8bdd159e0c9435586a911fa237c50e8a3f073500562f88027011e08341888383019e04ac09c812505221d4c08c808102aa0194588400f8002003c08181e906ca0cbc19a830f01b9003e004800b000e034c006c7d7000a00dc0a780090016001c000816d13ae040c46087b31126003442c817310ca0be400784ab095e005400486890eea2b3c5928017075e01140538272802f0004163811900da33da007c0090016001c3eb8005006e23040068859000205b4081817310ca0be44eb800f002b233c192400f801623043eb8001000a00dc0b9886500121dd45928acf0e4e1ecc09f400d800205b408187d7000a00dc0a780090016001c460800f095200544328dd50eea003457d40158be2023c0c48022801f00040b6810305ee0024005800713ae1ecc002800f06421a8c35588ed124e03ec395800d09da05d41f8400f963600040b6810305ee002400580070f66224c00286b10e4e1dd43a6800d17c213b405a800f02ea2d6c0cf400d89a60022005c7850013002c00980088017000400480170206001401b81bb001600344eb80151182011c014401581fe050c0a98091042900360008009000a) (ReplayFast.packedGroup 0 0x4800b000e14cc000800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2266781 : (runProg 6 (evenMask 217) (s2266781,get4 s2266781 0) p2266781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h14 h28 h31 h42 h43 h44 h50 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2266781 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3984,(R u1 Z7 1),(R u1 Z7 1)⟩,Z902,Z1863,Z3186⟩,⟨⟨Z287,Z4077,Z287,Z287⟩,Z1099,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3503⟩,⟨Z499,(R u57 Z1250 57),Z2484,Z3707⟩,⟨(R u71 Z736 71),(R Z1526 u14 14),(R (R Z2805 u114 114) u120 120),Z3896⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4005,(R u1 Z36 1),(R u1 Z36 1)⟩,Z952,(R u101 Z1901 101),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z4109 u51 51),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1127 u94 94),(R u101 Z2311 101),Z3534⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1310 u28 28) u58 58),Z2624,Z3746⟩,⟨(R Z780 u14 14),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R u56 Z2880 56) u64 64),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4029 u51 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z995 u28 28),(R u101 Z1941 101),Z3351⟩,⟨⟨(R u71 Z367 71),(R Z4165 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),Z2371,Z3596⟩,⟨(R (R Z620 u5 5) u14 14),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2696 u114 114) u120 120),Z3823⟩,⟨Z809,(R u37 (R u1 Z1678 1) 37),(R u121 Z2943 121),Z3942⟩⟩,⟨⟨⟨Z178,Z4052,Z178,Z178⟩,Z1032,(R u56 Z2031 56),Z3425⟩,⟨Z436,Z1209,(R (R Z2434 u107 107) u127 127),Z3651⟩,⟨Z689,(R Z1495 u94 94),(R u56 (R u50 Z2754 50) 56),Z3868⟩,⟨Z866,Z1765,(R u57 Z3111 57),(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z913 u114 114),Z1868,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z291,Z4084,Z291,Z291⟩,Z1105,Z2267,Z3509⟩,⟨(R u43 Z512 43),(R u121 Z1265 121),Z2488,Z3713⟩,⟨(R u71 Z746 71),Z1584,(R u63 (R u56 Z2815 56) 63),Z3900⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4012 u51 51),(R u1 Z45 1),(R u1 Z45 1)⟩,Z964,(R u37 Z1907 37),Z3321⟩,⟨⟨(R u7 Z335 7),Z4119,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1135 7),Z2329,Z3568⟩,⟨Z579,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2644,Z3760⟩,⟨Z790,Z1641,(R (R u56 Z2885 56) u64 64),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4035,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R u37 (R u7 Z1971 7) 37),Z3373⟩,⟨Z387,Z1187,(R Z2378 u106 106),Z3604⟩,⟨Z628,(R Z1389 u92 92),(R u37 Z2710 37),Z3829⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1704 65) 101),(R u121 Z3040 121),Z3946⟩⟩,⟨⟨⟨Z182,Z4058,Z182,Z182⟩,Z1051,Z2052,Z3433⟩,⟨Z477,Z1220,Z2444,Z3656⟩,⟨(R Z701 u94 94),Z1501,(R u56 (R u50 Z2765 50) 56),Z3876⟩,⟨Z876,Z1818,(R u63 (R u57 Z3118 57) 63),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3996 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,(R u101 Z1889 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4094 u51 51),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1112,(R (R Z2271 u106 106) u107 107),Z3515⟩,⟨Z531,(R u121 Z1274 121),(R u121 Z2529 121),Z3719⟩,⟨Z764,(R Z1601 u127 127),(R (R Z2856 u120 120) u127 127),Z3904⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,(R u37 Z1913 37),Z3327⟩,⟨⟨(R u7 Z341 7),(R Z4127 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),(R u42 Z2341 42),Z3574⟩,⟨(R Z593 u92 92),(R (R Z1338 u92 92) u122 122),(R u56 (R u50 Z2659 50) 56),Z3775⟩,⟨Z797,(R (R Z1654 u92 92) u94 94),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3930 u51 51)⟩⟩,⟨⟨⟨Z154,Z4039,Z154,Z154⟩,(R Z1018 u92 92),(R u101 (R u71 Z1997 71) 101),Z3384⟩,⟨(R u65 Z418 65),Z1194,(R u63 Z2385 63),Z3616⟩,⟨Z644,Z1393,Z2722,Z3833⟩,⟨(R u65 Z843 65),(R u50 (R u42 Z1726 42) 50),(R Z3099 u122 122),Z3950⟩⟩,⟨⟨⟨Z186,Z4065,Z186,Z186⟩,Z1060,(R u121 Z2109 121),Z3439⟩,⟨(R Z488 u106 106),(R Z1232 u120 120),(R (R Z2461 u44 44) u64 64),Z3665⟩,⟨Z705,Z1507,(R u50 Z2770 50),Z3880⟩,⟨(R u50 Z880 50),(R Z1842 u44 44),(R u121 Z3138 121),(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u101 Z1895 101),Z3306⟩,⟨⟨(R u71 Z322 71),Z4100,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1123 u94 94),(R u37 Z2291 37),Z3524⟩,⟨Z551,(R u121 Z1280 121),(R (R u50 Z2562 50) u58 58),Z3733⟩,⟨Z776,(R Z1605 u127 127),(R u56 Z2866 56),Z3908⟩⟩,⟨⟨⟨Z87,Z4022,Z87,Z87⟩,(R Z991 u28 28),(R u101 Z1934 101),Z3335⟩,⟨⟨(R u71 Z362 71),(R Z4150 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),Z2359,Z3579⟩,⟨(R Z597 u92 92),Z1355,Z2681,Z3782⟩,⟨Z801,(R (R Z1658 u92 92) u94 94),(R u121 Z2939 121),Z3936⟩⟩,⟨⟨⟨Z160,(R Z4047 u60 60),Z160,Z160⟩,(R Z1022 u92 92),(R u56 Z2023 56),Z3390⟩,⟨(R u65 Z427 65),Z1199,(R u63 (R u43 Z2394 43) 63),Z3620⟩,⟨Z680,(R Z1473 u31 31),(R u101 Z2740 101),Z3841⟩,⟨(R u65 Z856 65),Z1751,(R (R Z3104 u92 92) u122 122),Z3958⟩⟩,⟨⟨⟨Z247,Z4069,Z247,Z247⟩,(R Z1075 u69 69),(R (R (R u42 (R (R Z2141 u10 10) u41 41) 42) u44 44) u58 58),Z3449⟩,⟨Z493,(R u57 Z1242 57),Z2478,Z3689⟩,⟨(R u7 Z716 7),Z1515,Z2799,Z3884⟩,⟨Z891,Z1850,(R (R Z3179 u58 58) u64 64),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3985,(R u1 Z15 1),(R u1 Z15 1)⟩,Z904,Z1865,Z3187⟩,⟨⟨Z288,Z4079,Z288,Z288⟩,Z1101,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3505⟩,⟨(R u43 Z500 43),(R u57 Z1251 57),Z2485,Z3708⟩,⟨(R u71 Z739 71),Z1580,Z2806,(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,(R u101 (R Z1904 u69 69) 101),Z3317⟩,⟨⟨(R u71 Z332 71),(R Z4111 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1128 u94 94),(R u101 Z2317 101),Z3563⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z1311 u10 10) u28 28) u58 58),Z2641,Z3756⟩,⟨Z785,(R (R Z1630 u31 31) u64 64),(R (R u56 Z2881 56) u64 64),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4031 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z996 u28 28),Z1957,Z3352⟩,⟨(R u71 Z368 71),(R u71 Z1175 71),Z2375,Z3599⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1367 u31 31) u59 59),(R (R Z2699 u114 114) u120 120),Z3826⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),(R (R u121 Z2945 121) u122 122),Z3943⟩⟩,⟨⟨⟨Z179,Z4053,Z179,Z179⟩,(R Z1044 u5 5),Z2033,Z3427⟩,⟨Z467,Z1210,Z2435,Z3652⟩,⟨Z691,(R Z1496 u94 94),(R u56 Z2755 56),Z3873⟩,⟨(R u50 Z868 50),(R Z1788 u51 51),(R u57 Z3112 57),(R Z3964 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3989,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z915 u114 114),Z1869,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z293,Z4089,Z293,Z293⟩,Z1106,Z2268,Z3510⟩,⟨Z514,(R u121 Z1268 121),(R u57 (R u50 Z2493 50) 57),Z3715⟩,⟨(R u71 Z748 71),Z1585,(R u63 Z2821 63),Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4014 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z966,(R u37 Z1909 37),Z3322⟩,⟨⟨(R u7 Z338 7),(R Z4122 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1139 7),(R u42 Z2330 42),Z3569⟩,⟨Z581,Z1322,Z2645,Z3762⟩,⟨Z794,Z1642,(R u57 Z2923 57),Z3925⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,Z1012,(R u37 (R u7 Z1973 7) 37),Z3376⟩,⟨(R u1 Z398 1),(R u56 Z1189 56),(R Z2380 u106 106),Z3613⟩,⟨Z631,(R Z1390 u92 92),(R u37 Z2712 37),Z3830⟩,⟨(R u1 Z827 1),Z1712,Z3083,Z3947⟩⟩,⟨⟨⟨Z183,(R Z4060 u51 51),Z183,Z183⟩,Z1054,Z2055,Z3434⟩,⟨Z478,Z1222,(R (R Z2456 u44 44) u64 64),Z3658⟩,⟨(R Z702 u94 94),Z1502,(R u56 (R u50 Z2766 50) 56),Z3877⟩,⟨(R u50 Z877 50),Z1819,(R u57 Z3123 57),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R u101 Z1890 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z4097 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1114,Z2276,Z3517⟩,⟨(R Z541 u107 107),(R u121 Z1276 121),(R u121 Z2532 121),Z3721⟩,⟨Z765,(R Z1602 u127 127),(R (R Z2857 u120 120) u127 127),Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z973,Z1931,Z3328⟩,⟨⟨(R u7 Z342 7),Z4128,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1161 71),(R u42 Z2346 42),Z3575⟩,⟨Z594,(R (R Z1339 u94 94) u122 122),(R u56 (R u50 Z2660 50) 56),Z3776⟩,⟨Z798,(R (R Z1655 u92 92) u94 94),(R u121 Z2935 121),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z155,Z4040,Z155,Z155⟩,Z1019,(R u101 (R u71 Z1999 71) 101),Z3385⟩,⟨(R u65 Z421 65),(R u56 Z1195 56),(R u63 (R u43 Z2388 43) 63),Z3617⟩,⟨(R Z647 u69 69),Z1447,(R u101 Z2729 101),Z3835⟩,⟨(R u65 Z847 65),(R u42 Z1727 42),(R (R Z3100 u92 92) u122 122),Z3953⟩⟩,⟨⟨⟨Z187,Z4066,Z187,Z187⟩,Z1064,(R (R Z2112 u106 106) u107 107),Z3443⟩,⟨(R Z489 u106 106),(R Z1233 u120 120),Z2469,Z3666⟩,⟨(R u7 Z707 7),Z1509,(R u50 Z2771 50),Z3881⟩,⟨Z881,(R Z1843 u44 44),(R u121 Z3149 121),(R (R Z3975 u14 14) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4002,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,(R u101 Z1896 101),Z3309⟩,⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1124 u94 94),(R Z2299 u41 41),Z3525⟩,⟨(R (R Z568 u10 10) u44 44),Z1282,(R (R u50 Z2563 50) u58 58),Z3739⟩,⟨Z777,Z1606,(R u56 Z2869 56),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4023,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z992 u28 28),(R u101 Z1937 101),Z3337⟩,⟨⟨(R u71 Z363 71),Z4151,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1169 71),Z2365,Z3589⟩,⟨(R Z598 u92 92),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2682,Z3783⟩,⟨Z803,Z1659,(R u121 Z2940 121),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z161,Z4048,Z161,Z161⟩,Z1023,(R u56 Z2025 56),Z3401⟩,⟨(R u65 Z428 65),(R u56 Z1200 56),(R u63 Z2398 63),Z3644⟩,⟨Z682,Z1487,(R u101 Z2742 101),Z3854⟩,⟨Z859,(R (R Z1759 u106 106) u114 114),Z3105,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z4072,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1076,(R (R u42 (R (R Z2142 u10 10) u41 41) 42) u58 58),Z3469⟩,⟨Z494,(R u57 Z1244 57),Z2481,Z3690⟩,⟨(R u7 Z720 7),Z1518,(R (R Z2800 u114 114) u120 120),Z3885⟩,⟨Z892,Z1852,(R (R Z3180 u58 58) u64 64),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3986,(R u1 Z16 1),(R u1 Z16 1)⟩,Z907,Z1866,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z289,Z4080,Z289,Z289⟩,Z1102,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3506⟩,⟨(R u43 Z503 43),(R u57 Z1253 57),Z2486,Z3710⟩,⟨(R u71 Z742 71),Z1581,(R u63 (R u56 Z2808 56) 63),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,Z1905,Z3318⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4112,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,(R u101 Z2320 101),Z3564⟩,⟨Z574,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2642,Z3758⟩,⟨Z787,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R u56 Z2883 56) u64 64),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4032,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z997,Z1958,Z3359⟩,⟨(R u71 Z370 71),Z1177,(R Z2376 u106 106),Z3601⟩,⟨(R (R Z623 u5 5) u14 14),Z1379,Z2700,Z3827⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R u121 Z3027 121),Z3944⟩⟩,⟨⟨⟨Z180,Z4054,Z180,Z180⟩,(R Z1046 u5 5),Z2048,Z3430⟩,⟨Z469,Z1213,Z2437,Z3653⟩,⟨Z696,(R Z1497 u94 94),(R u50 Z2760 50),Z3874⟩,⟨(R u50 Z873 50),(R Z1813 u107 107),(R u63 (R u57 Z3116 57) 63),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z916 u114 114),Z1870,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1108,Z2269,Z3512⟩,⟨Z522,(R u121 Z1270 121),(R u57 (R u50 Z2497 50) 57),Z3716⟩,⟨(R u71 Z751 71),Z1590,Z2845,Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u37 Z1910 37),Z3324⟩,⟨⟨(R u7 Z339 7),(R Z4123 u51 51),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1145 7),(R u42 Z2335 42),Z3570⟩,⟨Z585,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2646,Z3763⟩,⟨Z795,Z1652,(R u57 Z2925 57),Z3926⟩⟩,⟨⟨⟨Z152,Z4037,Z152,Z152⟩,Z1015,(R u37 (R u7 Z1974 7) 37),Z3380⟩,⟨(R (R Z410 u10 10) u41 41),(R u56 Z1191 56),(R Z2381 u106 106),Z3614⟩,⟨Z632,(R Z1391 u92 92),(R u37 Z2716 37),Z3831⟩,⟨(R u1 Z830 1),(R u42 Z1723 42),Z3084,Z3948⟩⟩,⟨⟨⟨Z184,(R Z4062 u60 60),Z184,Z184⟩,Z1056,(R Z2058 u120 120),Z3436⟩,⟨Z480,Z1225,(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨(R Z703 u94 94),Z1504,(R u56 Z2767 56),Z3878⟩,⟨Z878,Z1822,(R u121 Z3136 121),(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z940 u51 51),(R u101 Z1891 101),Z3302⟩,⟨⟨(R u71 Z320 71),(R Z4098 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1115,(R u37 Z2278 37),Z3519⟩,⟨(R Z545 u107 107),(R u121 Z1277 121),(R u50 Z2551 50),Z3722⟩,⟨Z768,(R Z1603 u127 127),(R u56 Z2862 56),Z3906⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,Z976,(R u101 Z1932 101),Z3331⟩,⟨⟨(R u7 Z343 7),Z4129,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),(R Z2353 u14 14),Z3577⟩,⟨(R Z595 u92 92),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u50 Z2663 50),Z3778⟩,⟨Z799,(R Z1656 u94 94),(R u121 Z2936 121),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z157,Z4043,Z157,Z157⟩,(R Z1020 u92 92),(R u101 (R u71 Z2000 71) 101),Z3386⟩,⟨(R u65 Z422 65),(R u56 Z1197 56),(R u43 Z2389 43),Z3618⟩,⟨(R Z651 u69 69),(R Z1469 u31 31),(R u101 Z2732 101),Z3837⟩,⟨(R u65 Z849 65),(R u50 (R u42 Z1729 42) 50),(R (R Z3101 u92 92) u122 122),(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z188,Z4067,Z188,Z188⟩,Z1067,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3445⟩,⟨(R Z490 u106 106),Z1235,Z2474,Z3670⟩,⟨(R u7 Z710 7),Z1511,(R u50 Z2772 50),Z3882⟩,⟨(R u50 Z882 50),(R Z1844 u44 44),(R u121 Z3150 121),(R (R Z3977 u14 14) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,(R u101 Z1898 101),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u71 Z328 71),Z4104,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,(R u101 Z2304 101),Z3528⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1288,(R (R u50 Z2565 50) u58 58),Z3743⟩,⟨Z778,Z1620,(R u56 Z2875 56),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4024,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z993,(R u101 Z1939 101),Z3339⟩,⟨⟨(R u71 Z365 71),(R (R Z4159 u51 51) u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2369,Z3591⟩,⟨Z599,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2683,Z3803⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),(R u121 Z2941 121),Z3940⟩⟩,⟨⟨⟨Z163,Z4050,Z163,Z163⟩,Z1025,(R u56 Z2028 56),Z3408⟩,⟨(R u65 Z430 65),(R u56 Z1201 56),(R u63 (R u43 Z2401 43) 63),Z3645⟩,⟨Z683,Z1489,Z2748,Z3861⟩,⟨Z864,(R (R Z1762 u106 106) u114 114),(R u63 (R u57 Z3106 57) 63),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4074 u51 51),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1087,(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3500⟩,⟨Z496,(R u57 Z1245 57),Z2482,Z3691⟩,⟨(R u7 Z723 7),(R Z1524 u14 14),(R (R Z2801 u114 114) u120 120),Z3886⟩,⟨Z895,Z1853,(R (R Z3181 u58 58) u64 64),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3987,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z912 u114 114),Z1867,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z290,Z4082,Z290,Z290⟩,Z1103,Z2266,Z3508⟩,⟨(R u43 Z509 43),(R u57 Z1254 57),Z2487,Z3712⟩,⟨(R u71 Z745 71),Z1582,(R u56 Z2810 56),Z3899⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4010,(R u1 Z42 1),(R u1 Z42 1)⟩,Z961,(R u37 Z1906 37),Z3319⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,(R u7 Z1132 7),Z2325,Z3566⟩,⟨Z576,(R (R Z1313 u10 10) u58 58),Z2643,Z3759⟩,⟨Z788,(R (R Z1632 u28 28) u64 64),(R (R u56 Z2884 56) u64 64),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4034,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u37 (R u7 Z1962 7) 37),Z3372⟩,⟨Z386,Z1182,(R Z2377 u106 106),Z3602⟩,⟨Z626,(R Z1388 u92 92),(R u37 Z2703 37),Z3828⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1703 65) 101),(R u121 Z3029 121),Z3945⟩⟩,⟨⟨⟨Z181,Z4055,Z181,Z181⟩,(R Z1049 u5 5),Z2050,Z3432⟩,⟨Z472,Z1219,Z2439,Z3654⟩,⟨(R Z699 u94 94),(R Z1498 u94 94),(R u56 (R u50 Z2764 50) 56),Z3875⟩,⟨Z875,(R Z1817 u107 107),(R u63 (R u57 Z3117 57) 63),(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3994 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R u37 (R Z1888 u5 5) 37),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z305 7),(R Z4093 u51 51),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1109,(R (R Z2270 u106 106) u107 107),Z3514⟩,⟨Z525,(R u121 Z1271 121),(R u121 Z2525 121),Z3718⟩,⟨Z758,Z1591,(R (R Z2853 u120 120) u127 127),Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u37 Z1912 37),Z3325⟩,⟨⟨(R u7 Z340 7),(R Z4126 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R u42 Z2340 42),Z3572⟩,⟨Z590,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2647,Z3764⟩,⟨Z796,(R (R Z1653 u92 92) u94 94),(R u57 Z2927 57),(R Z3929 u51 51)⟩⟩,⟨⟨⟨Z153,Z4038,Z153,Z153⟩,(R Z1017 u92 92),(R u101 (R u71 Z1988 71) 101),Z3382⟩,⟨(R u65 Z415 65),Z1193,Z2382,Z3615⟩,⟨Z635,(R Z1392 u92 92),(R u37 Z2719 37),Z3832⟩,⟨(R u65 Z840 65),(R u50 Z1724 50),Z3095,Z3949⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,Z1058,(R Z2061 u120 120),Z3437⟩,⟨Z483,(R Z1231 u120 120),(R (R Z2460 u44 44) u64 64),Z3663⟩,⟨(R Z704 u94 94),Z1505,(R u56 Z2768 56),Z3879⟩,⟨(R u50 Z879 50),(R Z1839 u44 44),(R u121 Z3137 121),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z943 u51 51),(R u101 Z1892 101),Z3303⟩,⟨⟨(R u71 Z321 71),Z4099,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1121,(R u37 Z2285 37),Z3522⟩,⟨Z546,(R u121 Z1279 121),(R u50 Z2557 50),Z3724⟩,⟨Z775,(R Z1604 u127 127),(R u56 Z2863 56),Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,Z986,(R u101 Z1933 101),Z3333⟩,⟨⟨(R u71 Z361 71),(R Z4148 u51 51),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1165 71),Z2358,Z3578⟩,⟨(R Z596 u92 92),Z1341,(R u56 Z2666 56),Z3780⟩,⟨Z800,(R Z1657 u92 92),(R u121 Z2938 121),Z3935⟩⟩,⟨⟨⟨Z158,(R Z4045 u51 51),Z158,Z158⟩,(R Z1021 u92 92),Z2011,Z3388⟩,⟨(R u65 Z424 65),(R u56 Z1198 56),(R u63 Z2392 63),Z3619⟩,⟨Z679,(R Z1470 u31 31),(R u101 Z2736 101),Z3840⟩,⟨(R u65 Z853 65),(R u50 (R u42 Z1732 42) 50),(R (R Z3102 u92 92) u122 122),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z190,Z4068,Z190,Z190⟩,(R Z1072 u69 69),(R (R (R u42 (R (R Z2140 u10 10) u41 41) 42) u44 44) u58 58),Z3446⟩,⟨(R Z492 u106 106),(R u57 Z1239 57),Z2475,Z3675⟩,⟨(R u7 Z714 7),Z1513,Z2788,Z3883⟩,⟨(R u50 Z884 50),Z1847,Z3158,(R Z3978 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,Z950,(R u101 Z1899 101),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1126 u94 94),(R u101 Z2307 101),Z3531⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1293,(R (R u50 Z2567 50) u58 58),Z3745⟩,⟨(R Z779 u14 14),(R (R (R Z1628 u28 28) u31 31) u64 64),(R u56 Z2878 56),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4027,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z994 u28 28),(R u101 Z1940 101),Z3341⟩,⟨⟨(R u71 Z366 71),(R Z4160 u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),Z2370,Z3593⟩,⟨Z618,(R (R Z1365 u28 28) u59 59),Z2693,Z3806⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),(R u121 Z2942 121),Z3941⟩⟩,⟨⟨⟨Z164,Z4051,Z164,Z164⟩,Z1028,(R u56 Z2030 56),Z3410⟩,⟨(R u65 Z431 65),(R u56 Z1202 56),(R (R Z2433 u107 107) u127 127),Z3647⟩,⟨Z685,(R Z1494 u94 94),Z2753,Z3866⟩,⟨Z865,(R (R Z1763 u106 106) u114 114),(R u57 Z3110 57),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z284,(R Z4076 u60 60),Z284,Z284⟩,Z1098,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3501⟩,⟨(R u43 Z497 43),(R u57 Z1248 57),Z2483,Z3694⟩,⟨(R u71 Z733 71),(R Z1525 u14 14),(R (R Z2802 u114 114) u120 120),Z3895⟩,⟨Z901,Z1854,(R Z3183 u58 58),Z3983⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2266781 ok2266781)
