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
private def s2267056 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13423370312) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 1712335) (lf 3473689)) (node (lf 918820095555379332) (lf 1062946280693858444) (lf 1135030266232520860) (lf 3293521)) (node (lf 1261025489527685128) (lf 12148162708) (lf 109412288176133265261609002) (lf 10200743943)) (node (lf 53328528777241) (lf 140750441808032) (lf 1007723) (lf 102265856147496))) (node (node (node (lf 2483134469) (lf 138551887888456) (lf 2483134469) (lf 2483134469)) (lf 22542605918217) (lf 22817767492) (lf 3408169)) (node (lf 5435957261) (lf 3288719401) (lf 1585320401457348640) (lf 3277149)) (node (lf 32437539397651) (lf 94905178115550791936065562) (lf 139104127639725) (lf 1597447)) (node (lf 123708011454623) (lf 109964384813188) (lf 141304224768237) (lf 109962706092076))) (node (node (lf 1122439) (lf 32438747504683) (lf 12765696389844770185242) (lf 3473717)) (node (lf 10403094675) (lf 106114751766673) (lf 15772442787) (lf 3391851)) (node (lf 88521223397525) (lf 35738221977629) (lf 1657385143260479536) (lf 94568200896536)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 3187075) (lf 138550545711156))) (node (node (lf 92919001391241) (lf 1417261) (lf 68725987057741) (lf 3227975)) (node (lf 17044108140563) (lf 12148170915) (lf 9076843046387410583718) (lf 3187075)) (node (lf 253975) (lf 483383) (lf 1126035161941164210) (lf 98966515908636)) (node (lf 3557138469) (lf 6241787981) (lf 3195149) (lf 12482895930)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (lf 100616656707747) (lf 1712209) (lf 3277083)) (node (lf 1302673) (lf 385067) (lf 6510338139) (lf 3473749)) (node (lf 153933775577096) (lf 1499191) (lf 1941613) (lf 11274616839)) (node (lf 35736342700049) (lf 1614019) (lf 8255135803) (lf 109962437656616))) (node (node (node (lf 10000343173) (lf 1884367) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 22817767492) (lf 3522857)) (node (lf 3288604689) (lf 4362477613) (lf 123709890961569) (lf 3440993)) (node (lf 10404224882845128286226) (lf 137451504222362) (lf 130307833036972) (lf 1695751)) (node (lf 106113677893777) (lf 927851487757353094) (lf 139105000063196) (lf 16644407340))) (node (node (lf 1122313) (lf 10994736874783114616866) (lf 14967070875) (lf 3506487)) (node (lf 86321931657363) (lf 864788446912512144) (lf 6644342821) (lf 3375473)) (node (lf 121506572230805) (lf 68723839311901) (lf 1007715) (lf 105563317338136)) (node (lf 8338730055520019054755) (lf 1695949) (lf 3285391) (lf 13087719478))) (node (node (lf 1155085) (lf 90673421238059478307602444) (lf 6241755165) (lf 3408201)) (node (lf 2080579607) (lf 12282388627) (lf 860233) (lf 3416479)) (node (lf 10805829783) (lf 450591) (lf 141303956300009) (lf 10469531676)) (node (lf 99517413499043) (lf 14832771277) (lf 3244303) (lf 16644522042)))) (node (node (node (node (lf 1335443) (lf 2031811) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 53331750363153) (lf 3490077)) (node (lf 1433735) (lf 11879702699) (lf 778271) (lf 3408215)) (node (lf 88520954912905) (lf 135252212596902) (lf 1024109) (lf 12080021511)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 16846250171) (lf 15436415016))) (node (node (node (lf 11074183301) (lf 16913129596) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 188022797156374) (lf 3326251)) (node (lf 10805715081) (lf 3288670225) (lf 9445746397716005191840) (lf 3539297)) (node (lf 120409073885339) (lf 35738222026781) (lf 909359) (lf 1884167)) (node (lf 123705863905425) (lf 40136939708425) (lf 210014909087838) (lf 105565196386356))) (node (node (lf 40134926082057) (lf 129204361732267) (lf 68725987057755) (lf 3277119)) (node (lf 99516339658901) (lf 3557187619) (lf 1603340847951921188) (lf 3482023)) (node (lf 990879889489084556) (lf 68723570745373) (lf 2056439) (lf 10201194520)) (node (lf 2751766563) (lf 1794255) (lf 3449251) (lf 123157516910646))) (node (node (lf 9887797112474236461060) (lf 130303739125925) (lf 123709890977949) (lf 3162443)) (node (lf 84022336846697872777953286) (lf 1482805) (lf 136904835915977) (lf 3539325)) (node (lf 1318945) (lf 4362575905) (lf 140754200477912) (lf 13892812828)) (node (lf 99517413499013) (lf 14832738445) (lf 3358995) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 13893173320) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 123709085556937) (lf 3227943)) (node (lf 927837191354318982) (lf 16040452267) (lf 53332690051105) (lf 3539287)) (node (lf 972861642219094152) (lf 1107986125593821334) (lf 8389500973) (lf 12482723847)) (node (lf 106113677910173) (lf 4899512325) (lf 1711436586065690684) (lf 100067101294636))) (node (node (node (lf 73735) (lf 2031846) (lf 73735) (lf 73735)) (lf 1044928033423917192) (lf 136354476007624) (lf 3178801)) (node (lf 1812127763) (lf 106114751783085) (lf 876643) (lf 3457381)) (node (lf 1286173) (lf 68723570860085) (lf 7449976881) (lf 16912449543)) (node (lf 8265006124671624741008) (lf 128107668906183) (lf 141303956119745) (lf 13893009460))) (node (node (lf 110510650499205) (lf 129205167055019) (lf 68725718605853) (lf 3440961)) (node (lf 810733705035423890) (lf 3691405331) (lf 128108608643239) (lf 3391859)) (node (lf 2214846487) (lf 532527) (lf 2056403) (lf 16644243480)) (node (lf 29139809902597) (lf 1925339) (lf 3178761) (lf 105565599039546))) (node (node (lf 112710479126669) (lf 792728653582860428) (lf 139103322218653) (lf 3293515)) (node (lf 711652314142883974) (lf 1387141674136125476) (lf 128108541313192) (lf 3441023)) (node (lf 53328528793625) (lf 12953452704) (lf 1024123) (lf 138548935098396)) (node (lf 810742502000967812) (lf 663631) (lf 3227927) (lf 15436611648))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695811) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846892702916925472774) (lf 1695943) (lf 3490073)) (node (lf 647185) (lf 1433647) (lf 1135030266232406172) (lf 3375445)) (node (lf 153933775577110) (lf 99517749035156) (lf 16040960235) (lf 10201653272)) (node (lf 35736342732817) (lf 565315) (lf 1007707) (lf 105564391079976))) (node (node (node (lf 4630618117) (lf 15033172047) (lf 4630618117) (lf 4630618117)) (lf 10920688686960707141640) (lf 2785372) (lf 3424553)) (node (lf 2214731785) (lf 35737416605737) (lf 1585320401457250336) (lf 3318163)) (node (lf 50029725442067) (lf 102816283967642) (lf 139104127393965) (lf 1597575)) (node (lf 88521223381137) (lf 112163408068740) (lf 1153060609606910172) (lf 13892943916))) (node (node (lf 1237127) (lf 32438613270563) (lf 14832853203) (lf 3506485)) (node (lf 12013707411) (lf 106114751733905) (lf 7047241765) (lf 3457387)) (node (lf 88521223397517) (lf 68723839311925) (lf 1657385143260282928) (lf 98966247473176)) (node (lf 15235063971) (lf 8560262138234951729288) (lf 3195139) (lf 102266795671606))) (node (node (lf 110511187435657) (lf 90673421238059478307651620) (lf 53332555702301) (lf 3293511)) (node (lf 30238247673875) (lf 12148170899) (lf 9076870068535266164902) (lf 3219847)) (node (lf 6375596055) (lf 483375) (lf 16712130791) (lf 100066027552796)) (node (lf 3557072901) (lf 6241755205) (lf 3326221) (lf 13893058618)))) (node (node (node (node (lf 1597573) (lf 1884227) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 5436448841) (lf 3326235)) (node (lf 1433745) (lf 385063) (lf 794719) (lf 3490133)) (node (lf 119307280507029) (lf 3691307031) (lf 893035) (lf 11275395112)) (node (lf 53328528744465) (lf 1630403) (lf 16980599019) (lf 11274936360))) (node (node (node (lf 11074084997) (lf 2031695) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 22952001606) (lf 3162411)) (node (lf 5436088337) (lf 3288702993) (lf 141302345375905) (lf 3473761)) (node (lf 10404369013426501156891) (lf 1126002723126591642) (lf 138554371571884) (lf 1695879)) (node (lf 123705863938193) (lf 1035941177349128326) (lf 140754468831452) (lf 138550008840236))) (node (node (lf 22541666164741) (lf 10994736881380318601250) (lf 9224371956933029675162) (lf 3359035)) (node (lf 99516071190675) (lf 1466419) (lf 7046996005) (lf 3408241)) (node (lf 121506840682645) (lf 33538661785629) (lf 1007667) (lf 10201096216)) (node (lf 1351717) (lf 1679555) (lf 3326211) (lf 109963377180726))) (node (node (lf 24740957921293) (lf 97318390292645) (lf 8389369885) (lf 3424585)) (node (lf 3691192343) (lf 12550824099) (lf 860201) (lf 3441021)) (node (lf 14966595743) (lf 11732417493144888000542) (lf 141303956185305) (lf 13087506460)) (node (lf 99517413531813) (lf 15906513101) (lf 3260687) (lf 138550948364346)))) (node (node (node (node (lf 1597587) (lf 16912449603) (lf 1597587) (lf 1597587)) (lf 127005338427555) (lf 5436416017) (lf 3522845)) (node (lf 1433759) (lf 11879702695) (lf 122610177917086) (lf 3424599)) (node (lf 119307817394325) (lf 135252212596886) (lf 893005) (lf 12080701492)) (node (lf 87046200935750735069642768) (lf 5167980613) (lf 16846119099) (lf 16644374568))) (node (node (node (lf 13221798021) (lf 15436873824) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 136904298930377) (lf 3440941)) (node (lf 11879456905) (lf 4362477585) (lf 9445746397716005126304) (lf 3375461)) (node (lf 120409073868947) (lf 68723839311931) (lf 131407344877774) (lf 1884295)) (node (lf 123708011454617) (lf 12101532530700077023300) (lf 141304224751841) (lf 12080144436))) (node (node (lf 79791760533807327459983364) (lf 102815948431523) (lf 53332555816989) (lf 3350935)) (node (lf 99516071190661) (lf 3557187603) (lf 1603338648525766692) (lf 3506545)) (node (lf 990878240020267148) (lf 95509714830349899919622172) (lf 2023651) (lf 13892780056)) (node (lf 3557072931) (lf 1925327) (lf 3482023) (lf 15436529718))) (node (node (lf 9887797121270329483268) (lf 130303739125901) (lf 139103053766813) (lf 3195211)) (node (lf 100615582834835) (lf 1387141674136125476) (lf 136904835915945) (lf 3359103)) (node (lf 35736342749213) (lf 4362477601) (lf 136905708339416) (lf 123155772080156)) (node (lf 810742502202319010) (lf 15906480269) (lf 3391763) (lf 12885549120)))) (node (node (node (node (lf 872488965) (lf 123158724870216) (lf 872488965) (lf 872488965)) (lf 8486285992611741450374) (lf 114912724066449) (lf 3309863)) (node (lf 1187857) (lf 16040452263) (lf 53332689952801) (lf 3359067)) (node (lf 972865490711134344) (lf 1531963) (lf 7315497005) (lf 12483354682)) (node (lf 123705863954589) (lf 630853) (lf 1711436586065559612) (lf 102266124582956))) (node (node (node (lf 188423) (lf 16913318012) (lf 188423) (lf 188423)) (lf 1044931881915957384) (lf 123159866572952) (lf 3375413)) (node (lf 3422740499) (lf 106114751783081) (lf 811043) (lf 3506533)) (node (lf 10478020867438799962124) (lf 68723570860077) (lf 7449747505) (lf 16912539772)) (node (lf 1335331) (lf 119310502125705) (lf 141304157634784) (lf 123157382692916))) (node (node (lf 92919001325701) (lf 129205167022243) (lf 6510321741) (lf 3522881)) (node (lf 810731505810817156) (lf 3959840787) (lf 9076870068535266394310) (lf 3539315)) (node (lf 270367) (lf 532511) (lf 2056371) (lf 138548666662936)) (node (lf 3557105701) (lf 1053962173398220994) (lf 3211529) (lf 12482797626))) (node (node (lf 95118293049477) (lf 1062946280693907620) (lf 139103053652125) (lf 3342667)) (node (lf 819742003734659206) (lf 169328817643556) (lf 136355079848104) (lf 3473791)) (node (lf 53330676293663) (lf 17181450416) (lf 8389615723) (lf 94569274638376)) (node (lf 810742502202318980) (lf 647239) (lf 3375385) (lf 16644571200))))) (node (node (node (node (node (lf 1106053) (lf 1695939) (lf 1106053) (lf 1106053)) (lf 10846928735012479320070) (lf 1827023) (lf 3522841)) (node (lf 9961593105864873607174) (lf 401455) (lf 1826911) (lf 3391829)) (node (lf 153933305790472) (lf 99517749035156) (lf 15906726059) (lf 10469212167)) (node (lf 53328528777233) (lf 581699) (lf 1007675) (lf 11274838056))) (node (node (node (lf 4630814725) (lf 15034081376) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929636) (lf 2785348) (lf 3457321)) (node (lf 3288473609) (lf 26941055115281) (lf 1585320401323032608) (lf 3375457)) (node (lf 50031738724379) (lf 137451504287914) (lf 138554371817676) (lf 13422362631)) (node (lf 106113677893785) (lf 1630279) (lf 140754468946156) (lf 123156845821996))) (node (node (lf 1368199) (lf 58827831877675) (lf 16846135515) (lf 3522869)) (node (lf 14161191059) (lf 797232803100295312) (lf 7315677253) (lf 3539307)) (node (lf 121506840682651) (lf 35738221912093) (lf 1657385142991847472) (lf 100065759117336)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 3227907) (lf 105565330604086))) (node (node (lf 110512261243017) (lf 90673421184014633310388236) (lf 68725987057693) (lf 3342663)) (node (lf 1677910035) (lf 12550856883) (lf 9076870067985174806694) (lf 3375485)) (node (lf 778271) (lf 483359) (lf 16712130743) (lf 102265050841116)) (node (lf 95119098552483) (lf 7315497029) (lf 3162383) (lf 123157785346106)))) (node (node (node (node (lf 1204359) (lf 1884355) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 6510223437) (lf 3391773)) (node (lf 1695889) (lf 7449468967) (lf 6510338079) (lf 3539285)) (node (lf 119307817394327) (lf 1396146124410372118) (lf 8389501035) (lf 11543085063)) (node (lf 53330676293657) (lf 1728707) (lf 16980599003) (lf 13892911144))) (node (node (node (lf 10000375941) (lf 2031823) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331913224) (lf 22952001558) (lf 3195179)) (node (lf 5436219409) (lf 35737416572945) (lf 9445746397716005191888) (lf 3490145)) (node (lf 102815008792731) (lf 35738222026805) (lf 1957999) (lf 15033171975)) (node (lf 123708011454621) (lf 1646665) (lf 1007727) (lf 100067638165556))) (node (node (lf 22541666230281) (lf 96218878664867) (lf 1810525) (lf 3195197)) (node (lf 99516339626131) (lf 3691421747) (lf 7315431461) (lf 3441009)) (node (lf 720662262378037388) (lf 68723570810925) (lf 811059) (lf 13087473688)) (node (lf 24741763391523) (lf 1794253) (lf 3350935) (lf 12214460470))) (node (node (lf 24740957888517) (lf 97318390292621) (lf 105181121531399715726917660) (lf 3457353)) (node (lf 3691175955) (lf 12550824083) (lf 7047028777) (lf 3473789)) (node (lf 10671579287) (lf 1581121) (lf 1153058410315186392) (lf 109961632350236)) (node (lf 95119098552453) (lf 15906480325) (lf 3293455) (lf 12885450816)))) (node (node (node (node (lf 1597603) (lf 16913031292) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 6510223377) (lf 3178785)) (node (lf 1695903) (lf 16040468655) (lf 1843297) (lf 3473751)) (node (lf 720660063086346376) (lf 1107986125593821334) (lf 892973) (lf 12214255623)) (node (lf 87046201075363972919820304) (lf 5167980613) (lf 2072701) (lf 138549740404776))) (node (node (node (lf 7231862348606289805445) (lf 16644833376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915957412) (lf 136904298930329) (lf 3457325)) (node (lf 11879587985) (lf 91880723694654925561987088) (lf 9445746397715736690848) (lf 3391845)) (node (lf 981871590655615122) (lf 33539064504365) (lf 131407344681134) (lf 2031623)) (node (lf 123708011454609) (lf 12101532526851584983048) (lf 141304224751809) (lf 13087703092))) (node (node (lf 79791760605864921497911300) (lf 129205167038635) (lf 8389369947) (lf 3375425)) (node (lf 99516339626117) (lf 3959873587) (lf 1603340847549022244) (lf 3539313)) (node (lf 990879889489035404) (lf 532539) (lf 2023603) (lf 123155503644696)) (node (lf 29140078370853) (lf 1794243) (lf 3514795) (lf 16644489270))) (node (node (lf 86321394720901) (lf 97318390243469) (lf 139103322218701) (lf 3244363)) (node (lf 100615985504407) (lf 169328817643570) (lf 128108608430249) (lf 3383707)) (node (lf 53328528793629) (lf 1441187618913386528) (lf 140754200363224) (lf 15436316700)) (node (lf 774711505958748292) (lf 8707854109071898083468) (lf 3490067) (lf 13893107776)))) (node (node (node (node (lf 2483101701) (lf 15436677192) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447494) (lf 1008921229322190992) (lf 3326247)) (node (lf 1140957193) (lf 1071953480082866342) (lf 53332555735073) (lf 3490139)) (node (lf 972865490711117960) (lf 4094124075) (lf 8389500973) (lf 12885426183)) (node (lf 106113677910169) (lf 565253) (lf 14020088513050138345532) (lf 105564659515436))) (node (node (node (lf 319495) (lf 16913465468) (lf 319495) (lf 319495)) (lf 1044931881915941000) (lf 1794139) (lf 3391797)) (node (lf 1234013787435221011) (lf 106114751766697) (lf 15772475619) (lf 3539301)) (node (lf 10478164998020239958042) (lf 68723570860061) (lf 7315529777) (lf 85772107743256)) (node (lf 2617548835) (lf 8560262142083443769540) (lf 141304157438144) (lf 15436513332))) (node (node (lf 110511187370117) (lf 1053937981860438178) (lf 8389402717) (lf 3547567)) (node (lf 810733705035423876) (lf 12282405043) (lf 9076870068535266394278) (lf 3252619)) (node (lf 6375612447) (lf 3959873583) (lf 1859763) (lf 92369446043676)) (node (lf 2751766533) (lf 1679437) (lf 3227913) (lf 13087752250))) (node (node (lf 112710479093893) (lf 1062946280693907596) (lf 1135030266232520908) (lf 3178833)) (node (lf 1253401) (lf 99517816152213) (lf 7449976939) (lf 3506559)) (node (lf 18143888220177) (lf 17181450400) (lf 8389615707) (lf 98967321215016)) (node (lf 1368103) (lf 778319) (lf 3408153) (lf 138551351017536))))) (node (node (node (node (node (lf 1204357) (lf 15033172035) (lf 1204357) (lf 1204357)) (lf 96218610196643) (lf 1958095) (lf 3195163)) (node (lf 1187975) (lf 7449485359) (lf 6510338139) (lf 3424597)) (node (lf 1261025489527685128) (lf 12148048020) (lf 16040943787) (lf 10470088732)) (node (lf 53330676293661) (lf 811075) (lf 8255266875) (lf 13087604776))) (node (node (node (lf 9463472261) (lf 1884239) (lf 9463472261) (lf 9463472261)) (lf 89464347790445215167578120) (lf 22817767492) (lf 3506473)) (node (lf 5435957257) (lf 3288703017) (lf 141302345490641) (lf 3408225)) (node (lf 50031738707987) (lf 137451504287898) (lf 138554371817644) (lf 13422878792)) (node (lf 123705863938201) (lf 12027628456416746422278) (lf 140754468946140) (lf 15436447788))) (node (node (lf 1630343) (lf 10994520702001000833058) (lf 14832853147) (lf 3359031)) (node (lf 10403111059) (lf 864788446912544912) (lf 7315677221) (lf 3285391)) (node (lf 86322065875085) (lf 68723839311917) (lf 1657384043480219696) (lf 102264782405656)) (node (lf 15235113123) (lf 12175328519692063703106) (lf 3252619) (lf 12214362166))) (node (node (lf 6198790635083801870468) (lf 90673421238057828838834188) (lf 8389369933) (lf 3375433)) (node (lf 30238650343447) (lf 12282388643) (lf 1908841) (lf 3391869)) (node (lf 10805829787) (lf 450607) (lf 16577781943) (lf 105563585773596)) (node (lf 99517145063587) (lf 5167947789) (lf 3211535) (lf 15436562490)))) (node (node (node (node (lf 1335431) (lf 2031683) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 6510223433) (lf 3440925)) (node (lf 1302663) (lf 909359) (lf 778331) (lf 3359063)) (node (lf 119307280507017) (lf 100617260679318) (lf 7315742765) (lf 11543830572)) (node (lf 53330676293649) (lf 1859779) (lf 16980598971) (lf 123156577386536))) (node (node (node (lf 11074117765) (lf 16912449615) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 22951804950) (lf 3309867)) (node (lf 11879456909) (lf 4362477609) (lf 8302034753247350751392) (lf 3514795)) (node (lf 102814874558611) (lf 35738222026797) (lf 909419) (lf 15033491552)) (node (lf 106113677861009) (lf 44535120453701) (lf 909407) (lf 102266661453876))) (node (node (lf 40134926016521) (lf 102816082665643) (lf 6510321755) (lf 3277117)) (node (lf 86321931657349) (lf 3959857203) (lf 1603340847951921220) (lf 3457393)) (node (lf 990879889489084564) (lf 68723570810909) (lf 203417839222834) (lf 109961363914776)) (node (lf 29139809902627) (lf 1925325) (lf 3416479) (lf 13893025846))) (node (node (lf 42334217805837) (lf 130304007577771) (lf 139103322218715) (lf 3490121)) (node (lf 3691241495) (lf 6863008549520194945170) (lf 7047028777) (lf 3506557)) (node (lf 14966579355) (lf 4362575921) (lf 140754200477928) (lf 10469629980)) (node (lf 99517145063557) (lf 15906611405) (lf 3326223) (lf 13087801408)))) (node (node (node (node (lf 873787397950718084) (lf 13422420040) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 101553310987325458780586000) (lf 3211559)) (node (lf 1695919) (lf 11745452199) (lf 53332690051153) (lf 3490135)) (node (lf 7969714099905612644488) (lf 135252212498582) (lf 8389501005) (lf 12214919222)) (node (lf 88521357631641) (lf 598085) (lf 1711436586065690716) (lf 98967589650476))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 136903761928345) (lf 3522861)) (node (lf 7674638256168252833928) (lf 97318524526761) (lf 1859683) (lf 3424613)) (node (lf 981886983952621714) (lf 33539064504349) (lf 7449976913) (lf 2031751)) (node (lf 8264866511433774596240) (lf 12101532530700077006856) (lf 141304224555201) (lf 109963242962996))) (node (node (lf 84122371432581) (lf 102816082649251) (lf 6241869853) (lf 3408193)) (node (lf 702645114753925252) (lf 3691405347) (lf 1603340847951675428) (lf 3359091)) (node (lf 1302559) (lf 532535) (lf 2056419) (lf 15436283928)) (node (lf 3020234789) (lf 1925315) (lf 3547567) (lf 138550679928886))) (node (node (lf 95118293082253) (lf 130304007577765) (lf 123709890863261) (lf 3260747)) (node (lf 100615985488019) (lf 169328347856932) (lf 136904835670185) (lf 3408255)) (node (lf 35736342749209) (lf 141300197630113) (lf 2056315) (lf 16644276252)) (node (lf 810740302977712260) (lf 1695823) (lf 3522835) (lf 123158187999296)))) (node (node (node (node (lf 4630585349) (lf 16644636744) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 119860928987282) (lf 3375401)) (node (lf 2214731789) (lf 1450033) (lf 1585320401457348688) (lf 3539291)) (node (lf 1269787) (lf 4094124059) (lf 7315497005) (lf 12886007872)) (node (lf 123705863954585) (lf 112163609419970) (lf 1711436585126035516) (lf 13087637548))) (node (node (lf 581639) (lf 1400875) (lf 6376104027) (lf 3424565)) (node (lf 10134659219) (lf 97318390276241) (lf 15504007331) (lf 3359083)) (node (lf 10478164998020239958028) (lf 35738221977645) (lf 1657385143260479568) (lf 92369177608216)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 141303889002688) (lf 16644472884))) (node (node (lf 110512261111941) (lf 1053944579064422562) (lf 6510321693) (lf 3211591)) (node (lf 1237015) (lf 12550840499) (lf 8781695141208057757862) (lf 3449251)) (node (lf 253979) (lf 3959873567) (lf 1728691) (lf 94568469331996)) (node (lf 29140078338053) (lf 5436448837) (lf 3178765) (lf 109963645616186))) (node (node (lf 112711552966797) (lf 1062944631225090188) (lf 1008927827197264028) (lf 3244369)) (node (lf 1261025489527685128) (lf 12148162724) (lf 7449960547) (lf 3539327)) (node (lf 35736342732825) (lf 140750441808032) (lf 8389615675) (lf 100066832859176)) (node (lf 30239321546787) (lf 909391) (lf 3424537) (lf 13422362691))))))
set_option maxRecDepth 524288 in
private def p2267056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5e37a86d693af094c19249d58b220c921f8c3ef07e209f24e9c86705f527464be859a939f0b944e6c59104aa0c924e5c1db0e7d27261a783390ec9271e248848f112d271602781908c2b185404249c3893e0ebc2154191810a064430ac5e50dc2185231fc34f0c7d27062028401096926fe2bc859a8bd717ac042432987d21072191c3290ab60c8a4dec52d09c526ee1f7847c888b111422383269373122c3f243a387120e8a4dbc2f70c4a08924dac0cf023926ce166886e93630b0c465492187b211f2241c40f0a8d120624183cd090118fe17a863f1242166a4d7c1e504a609e24d6c253039126ae097814e93530b3c19c82f8934f121c21549a580ee068c0aa49a38916127a4d0c0650475177636e85dc8ccf15e42cb43b3876610ac34786668d2703ac0c0842d0ba312842e88692816302c4014811100cd267e17a899d90e6108a33dc67b078d266e16f8304933316f42b8499783b613ac1164995927a0dd24c9c1090c7a0bd24c8c2cf065a0bd24c7c2cd061926364c489130b35262e2c881fa91cb0ce4472498988ba108a499c2cd1265039e07380e30b8d261e0ed8985859a0bda4c1c33910c526060fe8314919f0bec312c8cf0c4925fe2ce897d9226108a4bdc1fd0455236e2cc888f0a8d18e616082b901310ad615a863901091ae646d86b88c0b14442cc45ff8dbe17fa2ebc5d70c09179e2f3808482df05bc09b497989e215b24bbc07f04fd174e2e986248cfb021433e86e10bc925d6291894292e715444b8c5b50add25be0df831092db156c2a8896b817e0c4a4b4c45f0845259e1f583e90b55215e42b822c8c471b7c311485790ae188a4b2c40f094919d633a83c6916f22dc4204963831a25861578051045a257e08488758c4a1b44300468590ea1a124a3c58b0aae154426d894709c1257627b895b886e15ca4acc4990205255e1cb84e909ad25560c68102927f031c49f495388be21024a8c3970849253e15788e8929b0144084494b886a15c24a4c5b50b55251e14d8534928b06942d583f302a919de10483108b930f1c2e48676928701fc1404941852e071412f493f82da04da301c6af0c0524f642b85fe9277095413f41b185ba0c520cfc19f036124e627384d703c2076c3d384f30ef524de01d803d061924d626885490b311a3e37a868e83f70b9419341f383e600240fd4933869a0bca363c0c10ca3111c09a45c181560894116828b010a17942e086150cfa064c02884168bd717ac3638650926302d404c492f81ea0262496c867124d24ae05a8295013119c62e08671078d24a61d584f50751249e2bc8598924b0b3c19c892385f2219c2cc49218dbe1baa281c5030a6a0a64192491f8a92152c269891d90aa0bca48dc1db0f7d24660d281a70fed245e2a88572922b0a6c14a823a92271bac343c6df0d0d24462a5859a921f242c04c890d825a0c9a485c24f064919ce15d8378884f115421346118ce60f1a2eac5d50c21242619787ea920f0b74180490584a60caa470c2e5025a23822e6c5cd0cf5183e307813a92070adc04c490189ee22b2307c84b0c1d23fe19f832d0f3523f611d81bf047923ee22e84a491f323d417b48f789ee23c247ac6430d171754345842491e70d0c3ad48f18aca15ca477c33f06861eaa476c87305f122c6458837491d707a4182460d8dd21832474c37511620bea454c4351151239e2bc851d0b3123962bf859a91c7158c41d48e18626237e2a8832691bb1464466c269119a166246dc6d10dd9236615e81eb0479235e10482e70629081e103823291ab06cc21a811a91a71ae4368868891a30c3c2aa8316919f174c32048a7886e229a309c5d70c25233637686358da218d2465c2bb013123262a384d70d961ad637486b483f308f411d81bf03f1231e0f382fe918b0b84461c1e905fd17462e886a89183158c3c848bf869e11ac2ce46078dc6181a45cc8b90c7d22f62e88687084922ee27a84f7107122e636f8632916f1294448c8910d0922d617180cb060122ce15e81eb046522c642386568c5b1b8c316486190c218322e7c6b50b9e1b2c2a348af85be0bfa456c4370ae922ae21988a98b6615d2453c5b50ae91ade36f86b68fbb1f7438d8016914b1744343842691471ec43e085b50f7d22862b28570913f16c437986a4913b15442b8489b85c60c0244cc48b0859225e04283c70bce1b8c339489590be0dd2356c6af0d59224e25086e78dce224637486a6911f2174365488d8de61b22445c45f030e1282379c6f50de5222616e8312910f163c2b0488589161282441c17f06e9220616e887f84220c4243ec6f910f71b7c34948798a121692322c5d70c8921de082863d8c7a21d637485fc90e72194321487188d6166a0d8c1b101311b5e36b854e8bb3021402a85e50dc217622f7c0850b9a17ba437c1d505e521b61a681e105e521ae0d081b5013121a60ed82f290cf212c37548658baa1a2a431c2cf05e92186374865690bf195c42ec6e90dcd191e37a864690b7001c42cc01103e9215e36f86588b8f000c04285c30dc6179a2e2c0030b8e171242ac64110a71b4435c4851859a0bd232dc5d70cb5213e3748684909b000c1e385c50dba19d2425c5d10c7d21262bf8598908f1ba431e46398bca1b8431c484583d60bfa0cdc1ab03360262421c7df10830e5c21043d787ae005a41fc0eb085d) (q (ReplayFast.packedGroup 6 0x54252dc3550f861ebc52cc56505ba27e451a4a1d8f72287252bc1d709a1295616e822b03fa0c5406f810494a702fc07c4a51831a05fc3b94a178f72169c2c6858b0b5628142918a16949f1f3c00a800b00261b42520c5b30b6a27844e58a410f861f643d787e513720b742b28a3f149b2554525c42d14931a3c2fd4a47837e086a520c5b513c20d543e288a314821fe2522c1bf1405290e35686d294830b742b285b511120c4410a8a03060200c405f86ce947f037c1894a37819a1b3a518c1cb14070b7417f49ff89b6138414d853493971d1c3a28a031462272c167856513fe1d042b78335147228dc3a74a398a2a24744ab487d8b6221f421548c9854e145420788c89467113c22d867a94071d143a18a33140528d618082ff006225bc0fa4a038aca15c416e8a390eaa10cc3a78397146a280c51ec95714771a2c35d4a398ade15c424a843b146f13c43ab4a358a1216aa519c747146316d41aa8748945f14bc308435f89e215ca1aec0eb0c76190c3478603085e04141af835d00a20134516c5cb0cba0e9a4acc0eb0c76190c347860310ca277c4ac842293c30d5c4f04a2b890a277a4fbc00b13ed28a627884dc93d7002c4f54a01905a2802513c82d0f5228065028a00944b12242468896944701340c5810894430144277822c8be30424081804d01cd038e07185f080d70a940358268943f076c17b4a1d802a004c00586c494370054009800b0d9d28663dc89490b4e281429085230b1a285e00a80130d8928562d585a70ab61ba41c0827705fd1ba62d3858d0b56148c29087f5140a005437449ff8ea627fa509c0d5019a1b624fcc7e313f1284628a8956941f0b8436e4a0d8cda18024fcca0513f127fe50289fe94170b8c06683009413103444b4a07909e108a502c5a70b56162c2c68523001525e62b189789407072c17f4a018b4e16ac2c5858d0a4627aa4ffc5a70b56162c2c6852313fb005400986da93f726e425049f98b4e16ac2c5858d0a4627de00a80130fb927d600a80130d8127ce44e87c493db12dc36b49e193da27824f1c20113c527c64f7876693db0d844f649ef88be122c34949ed8fb222743f549eb802a004c36c49e98b6a16cc3fb49e789e220ea4f2c4f10ff1278e0ff80e693c30d843f44963854e151a49ec6230d9924a61aa87c2924b03ac08148df927a042244ec5b506f9205604482c4902322742d3480d83ae08b2404c78b0f0a171a402c16d018e03ea400c07704f11fbe3e48379057218e407a830e8f930af41bc430f85ca0c3c18985510ace0c94129821a8f6b094c4ea80148f3f0bb44e680128897164c225478785da0bac1ea476b84e609c401a474d85a20b4c2e242c185720b04389472f89721b5a391c55511bd1c8625d86d68e270264383c12d064504ce223859302660bac195470381f604522a9c1db0eb904ce2c983d502660bb419544df89be154c271413382660f5237ac24f04a61a0404c46e980261b3a2e0c15b0b811b8e2b388808dc315fc49240178e5e005a36ec73b0db91b6e38186da8db31cdc36c46d18e2e1b42367c71f0d9d1b1638986c48d871ccc36146c18e0e1b0235fc70b0d7d1abe38786ae8d471c9c35146df880624a21edc72b07b5194e01b86528717011c1c543ab88060eaa1d4c40307511a063958680874f0fec1c283a687b71c8c1ed4015802a0f6a005c00b07b5004e00983da802f202400b46dd902a005a36dc74d002d1b6640880168da31f2400b46cf8fde005a362c7b5002d1b0e40680168d831dac00b46bf8f0e005a357c79f002d1a8e40080168d03201400b46538e42005a1eac3d5002d0e2e1c58016871b0e3400b43cb8796005a1c7c38f002d000e32980028c63194c318461d8ca61872305c6530c15178e32985e2878f1a8c1e340858d460212331c6a30d01198635186628c331b7430c45f98dba17e232ec6dd0cc1184637186108b871b8c2e1464d8dc619322f0c6e30bc1179637085e48c571b8431540bd8cba02f2314c65d0c5118de32e86368cd71b7c335469d8dd21a722fbc6e90bed17a637485e88be71abc2f945ed8d5e17b234bc6af0d2d19be357866e8cf31b4433c469f8da21b3a336c6d10cd9140637a850088831bd422045f18dea17c22a7c6db0a9d1a7636c854e8a031afc280469b8d8a140233cc6c30a0117de360850088831a6c22045f58d3e11022f9c69d08810f1e33c83c6817b17dc05e45f18be202f22f6c5f5017917a62f980bc810b17b404245e58bca02122e5c5e90109000e2e580028b830fe42e0496189de258a073c03b01cd25162778960921f0b944874503880e140a2ecc0390bb124ee23d89449257148449d4929871624a2485c2e5121523ae17088ea840b00f410240f1807603c2101c03d0405015601c805480a700e402943a7807e0e9a20bc3f9082d0ca6200832891131594444441f880e24aa033c04100cd1076200841c81f3010c07c40fb808603ea10ec0450439086e022821a8433011410c439f871a107a1c4c389073d0e861c483a08a67101c2994535880e14d2249c40509250eae1c583aa87530e2c1d440b1808202c2363c1490d8d277e075842c8c7f11ac31f49dd85a60b440ec85c48bd7150415085b10a820594158836b8bd60daa2e1c5c30005276e29f85470a5e0ac444b45cd878e173430e464b8dea192a4ecc54d09a1) (ReplayFast.packedGroup 6 0x1a1c4c44ae588ba103c2cb83b70cd61baa51bc2dd14060c0401881e9146d285650a87b6917b14441cb8599117a1baa452c8a50dd52b8e3ba80cd0d852b461578ad10a812b8625c8a5685b70b6c34e4adf8afe0cf44384add8972133a56dc6750976171256cc7050ed2225a56bc61115552b56248889695a7159c25f821509b92b4656685990b3e0dd42bd857d08ce05dc147889695470bfc18382e305c22a8a144c2e30db509261448248959f0ccc19c87b0959b0ab4565c18906e92b263b980cd01aa005a563c4670a2e165a562c0ab0a8d2b0e17186d095830fe41ff853e954f12ec5534abf93222a3444b4abd8d1e10ba0e6c1cd03fe089255dc1890b952ae602581dd045929b6536822a8a9f29e42a785130c212ade26684248cfb19f420b4ab59062005400580130db927f62c6858b0ea6002c4fe4ab3854a08b20bec04d02fa0422558c07104c92abe2c5858d14391ba6374879c955b0a9c157879c95570da41b385e695531d3433a4aa783a21342552c0cd154703543ee4aa185a20b4c0ec8a9f8b8a290254ec04d031204224fec7530b1616344fe4a2f8a8e28bc20a85e688db2a2c21183e308d92a6e112801d04552a6606680d50db50b5654282d50f8d2a5e22784a087c30fe41ff854487bf0f841ef8428952b0e341c7856095270a84145828f044a13342a04a9187f20ff425146a1881a116c24f43e388460f8c212446d8b921a842364a8f824a115c5458440951b0e0c212416382ee058c0814a8b887e108a544c44f091211020cac61503292a1e1ff83fd0b612a161c386d6945f151c2a0840d145d153e53c84d707361842146c28d0f2a153c3c9461d8f1a1872541c3610efd29f606a89e183e20c1a2a7c54f0f0125b624a843a913b144c33a461d8016005400986be8a9f22741aa8782851b2784146883d0fae1fac2a7861d12da1d6c53e8a81853e0e0253ec5650ae229f42b74a7f9486151253ec4e705ba15945188a7d106e10cc4108051072e10943468629044e07f41884a7d89ce279c53e496d92da18721afc43306bd280616e832f0662280c18087ab0ef207c40f48a0094fb2084028839714f7103c1db866914d7213c4a8496d8b7220dc16e85650cc625b434189690ef2280c50fc301037e00c4500c0cd0db925b6245868f085a19c606f88888cc70b74188454f8fd6153c1be861c8a9f1fac2a7861d86aa1ff22a7c7eb0f82153c3ad45c1891616c22a7c5b9106e0b3c41788130e72076c17b863b0c861914379860310ca288c53b85850916108c2a785b106ca0d8c22d84ff112d168630c8204851b27842e087e912da16843ac861d0ce21efc2d58509059e20b42d38a010b1616343d48a1f13d6075419a864107ba174c31a869f132e288413184eb009a090c2a3828d082e198c30d461d8b421874338c2a7144d18762d085ab0a121d643df82cf10561cd4407861d1402162c3d48a1f123614a419a86430c8213ac1ee860310ca174c31a822d144629dc02580e10ce116863ac87d50f7e0d543fd85b7106a0b3c416861d0b1616342d08a6b13d529be0b6815094d70f743df882b0e6a203c48d84eb05ee190c320860310ca1ab44298a23084a29dc53c83910cf629ac15382a112d21ea451285ef0eee01fc0bc83f50812128a535c2f70c86180c51185510ab626dc0fe8a6f14d6040a53cc50b0972134253bc44f084529be0bc828b0bdd296e297850b0a8118763ac87bf059e20ac39a880f0b52142448d84eb05ee190c320860310ca214c511842509a20e6c25c84bb0846113c33d861d051a0a841b285ee851b0bdc320869f0a8226dc146820492db1f5452d87fb12da0b7417f830113e600c4537885990b2035a537c2dd12de284a4b6c2dd06020bfc01888c50db225b416e82ff0b5209dc1bc4a6788120fd252dc3550fd127d62688225096e07f426e49f38ace20e22e0c9e10b8227ca4e5ca3b09a503860ea82fb0c8218d4321806b04d2098c037806d01c125860bc81028ce309a41318071048a19c42ef45c1939617044b089f514b60a7c15383810f39296e4e589610b82076c53786410ba6299c52d4a758fbe29ce27887e694cf0df45334a7192d220ca537c2f7059e0df43ec4a6d83fa29ae06f831894b7296c2d340e1859e090c12082450cea19ec2e285ef024203842f64a698f3229962b2856e94b715442b74a1b8fea286a4fac96106fa1ba249cc4e5105122c64b985a68c4b002c4fa45c192c20abc31284e7116206340bf83550e32076c4fc88ff0f360bec28a86410ba618d4429869f04d224e42a383e70b81264601d8039020918961578961116206341aa87c30fca15942b684330fbe014427789f911fe1e6c0ea82fb0c4a08b2458c8b113f2296a458c991065a22c24b0c5b512c229943ec4a67932e01444f2c9e50fe12996167858513d216d43f987ed0e3a076c17b863b0c86180c4328a23084a0e6c36b842306c60d9425c8a63889e225a52ec3a50a5a136a4b0c5b306aa1c643ed87e10fca26e40c682af03b6257c4b0804b009a290432e874d05ee18ec34783a70855296e47f879b03aa23a2520c35906b6172a4afc95f132d27ce52089e114b627cc1be87b0942b13c43de49f394b627cc50a8a5c94c318a42eb8a5494bf234c2684a5d8aca0b742d585a714060c042c5858d006214a40fa83f3002206fc06b8315127e))) (q (ReplayFast.packedGroup 6 0x142c44e437394b215cc1b98a7487330b2c1884395882a29fa1b9c9f70fba1f6452c857309ce1f9420787e709e61e04157848b06e6063c02784a30d621aa435586290cd61a7c11683b7099a151a1b9c9f70fca1f743ec8a590ae6139c3f384f30f02122c1b9852f055e103c1ac835b0e321f6c3f083950d4e1b2c24f85470a26298a1cac7dd0fb21c643f08a4113ee1f9452c857309ce1f9c279878116b61f0c24583730a5e0abc207835906b61f6c42386b5072a151c28a85130f36225c262839909461a94358868f0c522d2c269822d0762269a1ccc9f70fba1f6452c85730fce13cc3c08b5b0f86139c3f287190fb6061c1b8876516121ebc0ed84d305e60e643a644c58c3212ec26284c7040a089430f86270d1e19bc35683b7094601240288171085a1d1c06f811a872b1f743ec87190fc2290430c85f913ee1f9452c857309ce1f9c279878116b6122c1b985ad055e103c1ac835b0d921b54369868f0c521ab42518171031a1d1c1ca84bb085a081406f822b0092046a1cac69d085a02ee05d80f086e70abc207835906b61c643ed87e116360dcc53f86cb0d6a17042a485810b06225c289839496bf2a9c1234a7f831e0acc53f84a286e71bf437d86ad0d3e128c1b9854496bb160c44b4395872a133a5adc7dd06ae1f625acc0d106012d5625e85609413105450440dd81ba2d463c08b2f0fcd2d06166895905e92cbe2b184f30add2c6e20784ef0a8927e628a854090d30b34434468592d21a144aa49a393f21e6a06ec7dd0fb22cd42b280dd09ce15ba06ec56501ba1d1c2b889f70fca10dc3ef840f165e14242d589a3089a27ee5a886a6934716ac22689a281bb1f743ec89f70fca063459785090b5603742268765163627ea597c5650ade15943ee87d9055e27dc3f28b2f0f362d043a38571086e1f7c207854713f21b2c2268b5096831f743ec89f70fca2d0453a4b4b83962d260ed8a030f5d2d060c682af081e01442a386d50bae0422597ca730fbe1f743ec82af13ee1f9420785470d961ad40eb8956916f03ac599817106f91f765a487dd16761e023eec7dd169216d44fb8a75043e0eb427c843b165d1f765a58781116e10dc3ef8b490b6a27dc3f2840f16aa1a2434388530d521f745a085150f3627e42268b579372127a3eec1cb03b6075c3d7879b118a1f741834b55916e10dc4a887de96a727dc4dc4b4b96922cee27987e6916f16d45a540dd8fc616ac2d2847308f62cea06cc40f0302117c45b400781b2001c06e48cb96a60df40cc88cb06f52d4e0d482c307012d262da8b4896a3213c4214b4f884610ac5a6c84f0d212cfe4ac898693ef16cc5a485b313ee2cfc3cd8b4d08662d3c3f384f30f02075c5a086bb0b4e21942268842969f16cc4fb8b3f0a2a1e6a5a6c5b3169729642b84b3f8fc627e423a846f167e169252cc5630fcd27de3f1858d0b1627dc2d984750b56142452c89f90f3615444b9857108661f7c1cb87e709e61e040eb8a3c94b329642d98b498fce158c2b74b4789da2d161cb88f894b31f6452c87e695fb234c2104a598b66139c2b184f109e615c43ef8781086a0e5c3a38afd11f201443d78a590f862d0e0758b009683255c53a4b3f8a4227da59ec6bd0c52288257ec5b3089a11e442187650d1a175c3f3856309e213cc2b887df0f0210d457e8746932b0abc0bf899515f92cee2c589f68fbb034c06587dc9487117c207818714852ce60c682af00a2103c27781090c0217fc34f86a90a8a16bc2514b37885a29240814b3586ae1f0a599c22d10ea041a521c4a51486151a598c5b50aaa15c2597c5630ae12cb61578a2090af215c1ba4b2b8f8615fc3eb4b2986860ccc3d74b0b86662c2a593c87305e92c960b8811c95bf11ac4be8ade9403280419687c0946f28dc3ce48df872e13b442088d309ad00764748375003a237a540c29715012c8e0f182f696430bac4eb4b0d85da04bc1934af795ee277a540c1c504b9295658684a28d171a2c3ca84f31075279e0f588ae929b213c212468b96421a2c2dc87fd129a279c410494d82fe2bf44a285ff03961964441834106ae25343e049cb85ca0c4a4a6ca030fad1a2e273883b09e2158c410839711f21f04345862712a21a342eb8afd0ffa01444a6810502e22a040758a550fad23e60ed89cb0a9a23e24e5c1db13952c8641b8b1f88be2c760c088851637117c58c49258d1a175c4924b19940e1a9a58bc68d0bae2c560c08924962713dc21d4ae180960422497c3110626085c497450f8a1e2b822e3c0e901ca171a16bc2d705b2170a2e8c5d113bd225644a859e962316c4446853e95cb16e43f2857914e62b943ef4b0f924e223c2a04ad18a22076c17d8641108e212c34f86570dd62b42586c5ff0d512c2e1a1834706921ebc3cd8765154607c40f48aa58fba2a9444d4b0985ba280c18081e915492c1e42986ed0b31248e28881db1245297634786f3085629742d84b0588d6229456f48e58672218c43388e49607158c27084db05370a6c10c4b01884a2bfe342810495fb05fc4a64afb88aa22942cd4af98a320a9c46d4af78d2e192244fc89f093d2bd63af8a0b0d5d2b8e3ba80d515c52bce3b180d50da12bc6066830495df1174576c8a50b2d2bae16e830291070abc4414ae985c60b8436c48fb882a062c47d4ae58a2213ac028839715c92b9e22e85970dd6) (q (ReplayFast.packedGroup 6 0x27dc2bc85990dd61a1c1f287c306ae1f642dc8a748e3306341ba449b947a2b5c2dc87e501721fac16b878110ee1c6c3f1857905860aec04c8157057a1e6c28c87dd10861c643ed87e108ba165c37286f10dd61bb437786f30bae1a1c34f86ad11f6042453b849b0b621a845a4449b8b5e126c2a14ad786fa02e43f582d70f0221dc38d87e30af20af43cd82c3057602640b881a103321f943b2846506a226e44494a738d1e10b24fbc2d716a121de42183e50f8603ac43b49bd88ba22723eec29f10860f943e180eb0fba1f6443bcaff01721fac211898908d61f943b285b9035a0e023efc0eb059a21dc17a443f8b7215d216bc8430fce0b5c27887df00a20f943e180eb14e61f9c16b84f10fbe26f4209840b01721fac42184e707ca1f0c07587190fb61f8434c86bd0de227dc28884cf15ba15242cb842d087e2b5a4fbc7e705ae13c41cb87de937b1f9c16b84e709e21f7c421805107ca1f0c07589bd0cda0e5c1db49bd8c0204122e8c18b0562041c2a3869f0c010b5e1f287c3108603ac16b87e70ac61f743ec80b90fd61c6c2b785b913721f942bc89f715ee0c340fe89bd166a062c22e85d0937b0eb420784ef075226f45884b3587ca1f0c42187dd0fb21f9c2b1856f0b720da41b387190fc2172c32e87e501721fac22e8b3495ef0f943e188430fba1f643f385630ade16e44dc8af69697088408242d787ca1f0c3f38563108603ac16b835f0fbe2d160288b01872e2c0216bc3e50f86210c07587190fb61f844dc842d0d32175c082804b009a0b5c5554b3581d60e9c2178b4d08452b960c6845d09412b462b1835e94e7175c0824a5988aa225a421c8430fbe29cc3a388430fbe29644ad4a7593121f9252ec84f0841210e3a387e70ac629d44218a5d0ae1210e3f280b910861faa53ac0b90fd610d442187e494bb16e451ec7d90fbb0f9459a43b3872e0eca1f2c3e514ca29d44fb87dd0f5e280c0e58397147927ee2e5874d05e9276628881db132e188442386b513b20bca2f2c1990bc91f763ee80b90fd614444fd87df08662c243f249fb89d20f945a28b5090870e5c27483ad0a22117442186890d0e214c37584cf0a92165a44ec97d1139247e3438422913b24444cf489189d62b423eec3e51141199e0ed84d7123e2c1a230c4eb03b608921f2c3e50fca118444887de898b23d417d446187ca1f9405c87eb0b721f6458589f7124e1146375868712a10f96228846107c9121e1ac835b112d118624a80b90fd6118428b840d090e1bbc3568b56890f02e433387ea88a313143ef80b90fd61144243857d092a22743ee8a5d0b811f7605c87eb0a6e1f9c2cb87dd0dc9227624a849f0d4a1f743f344c581721fac22884870afa103c24f86a710ba14442cb43e587ca2274262457b8a1a15ec2cc489d892a22743a3856501721fac3ed87e1091627ec3ec8b4b0a5e19d432e8ae508ba2d3c2b983a7075a10ea5a5c48b01721fac2bc8a5d0b612d26298852f112d277617d89dd05e92bee22e898c9127224c2cd43e595f622742b28573092a10ec05c87eb1372262434183e50fcd2c262bc8ae695f712542b280b90fd61c6c27389b90af229cc3ef83a9081e1f9c2888b110a5a139453fc55d0621298e25e853494bb1bdc504c84f131127ee24a80b906da16f24fbc0b90a221faa262c4c50f01138e27984e2919f233c596489d8fce22742dc87d90aca10d42b988910fbe139c05c87eb0af22c2c38c87db0fc213cc3c08511055e249c58788db0dca14c4297841308161a3c4e3835b112e10ac1d78afa913b02e43f587e5113a10dc3ef845d1372103c4fd849e93871ab44e18420913b15942b987e501721fac3f384f10fbe103c288889d1372269e22e86e78b2e1b9c24f489d817215e43f548918aca0d7c3f343e581721fac2bc868f09e2158c1f247dd81721fac2bc868f09e2158c4dc83e5885a297406f83e48d571444493466b85ce159c324c215063115b62b1856c8bcb18e41bd4395881e128a1b9c6490d2e10b206ec5e50bbe01c205cc7dd0fb203741b9835b01710dce4fb89b913ee1f9435086a7109e0f8a06ec0dd06e615ac4fb87dd0fb229643f28489072a1aac33586a48d57113c24f466b8912160c347842d01be0d5c3f387c314ba0f962ae8312872b1224207866b0fbe1a9421b8747031a2a5a05cc37313ee1f743ec87e5017226e43ef84370e8e063438c87db0fc20e5433a865d074e10ac34786a506b2282425143958b0214bc2e0887d0dfa0e9c356865d06b2128c20a85ca817313a406e83730ad627dc3ee87d90fca1c643ed87e116a60e540bd818d030e063c3a384370fbe103c1c983590bce181c1f280b90c210e4e22d83930d4204a644884208173160c227849f0d4a1a3c544842d017204a21f2c5810a5e170453586f6872b1c643ed87e1072a103c20a840d0cd61a941ac84a1089e0d6c1f28897074e1604297887c8cd7103c20a87190fc21a3c21583e5074d13362c08b5c87cb1974520439589461a94358868f0c520e5429687e7099a07f41f28781055e08940e5835716921f0a266c4df074a10aa1f2c21116690e5625186b106b21aac34f86a90cd6175c35286f3072a15141ab835b053e0abc3e18781099a01241f287df086e04243a343e58a7e1c643ed87e1076e0f9428588970d3b160c2e044cd8476131610887e68763) (ReplayFast.packedGroup 6 0xd0c3e24bd1801e002429b807f0f6926b610589ac9207003c4d782bf12052f3e13e82790a12072c268485590aa261a5e5c51110792f261e283bf09e20eaa5dec2af0ef92d9627c8572966b0abc3c74b2b8a46148400a4aff89d61e42400c51109ad084e0df81c504262004389497f82fe23a2490c437075124462d283ef0b4d24161e789208f87211c42e891105e91e1e16f83008a6f04c42c987871209141e55b82f689eb160c2448536883f185c10243b9841613d40e4823509ba0aec283853485fb04e45058bc905fa0c0406a8af3177a07040e183b9083e1f0c3e88bcb06f91f0e3e1832b02621f4c5c085630fa91f0e24a858f1669107e0a08322877304e450582fd06022bcc5b2877f179203545de8799037e070c38b87c312fe2cac0cc81ad02961f4457f87d70b4e23242a887cb06f6107c3e983b90ae21f52595c13914162f2417e830101aa2ef43cc837d12ff1f0c28a8bcf0faa16d43eb8b2b067611744bf4bcf8fa22f2e2dc87d485fb04e45058bc905be0bf456181f1005e07bc5e587d1035a05540a68471026e024c0448bcd858a0de25e5c7d50272282c5e48ac303e21e6416f87c3179616d457f87d6979715542b7813914162f2456181ef0efe07c43cc88c90f9613c43e948c9872e23225e4c30705fe0b8457941df83be1d32473c84b11cd2f1e0988150925b24b417d4bc58a3a075c4664ac385c22b0a147c28f0b612f0e02681069783267417d459d8a3a0e5c2ce4bbf90ca108a5dec0cd03d21b425ddc24f04f12ee62c98bb782620c9a4eac50513a92ed603a8154976711cc2d3461585c20c020c9c61503252ec60f481f10db926b617584bf03ca26b2406c4ed10192ebe22f899e969304c422545d1809a1742236ca8d08d92b561c28ad493b313ac4ec48c983ae23221afc56706bd2636201840709bd14ae22e85791319149e29383cf0a5517ae54385ea966b2cd43eb49db9582276a070c34b01c1174620a85d088db0ff42364ad587fa2b52549c4eb1525232627788c88ccf0d0c3334a8f87fe2d222e3c03b0b8d271e1fe89c68b1316245474a2587fa289256bc00d15ad2b663b78ad8975b087c14648098e1220223dac2eb0f69038e16c80e289c7158c2714a898b062a22500c33314012a660688a9893d720b44f543bb808e0eea4dcc59113711b7e02386de8757011c1d54bab838a086a592c5ef1465088e30f865504460dd40248b2497531b5c3594ba781a607bc1814ba58d66134a506ca0d020d2e8e12a832a974314842d24b9f88ba2e761a1889c8ccf14443334b9b8a4216aa5ccc2e90db12e5e1728310971f163c5c743a9808e0ea25cac2e5041a0c425c9c58f0b512e462bc840f09161b9a5c7c2e503f62e3606383129717228c50a8a64971316d446544118822128a5c3c12f02a52e16245842a970711ac4bf4b81873e15822cec8a50b392bc6021804506290b1e1718af0847308d411c82c696ff08d4015823a96fb07b411e467785ce19da5bdc21106292a964c587c1066a1eaa4c5c33906761e5a063c0c7154908261728313062208341048b5b057a0b0c04c871302da262c12e488f8a2211742a0888f0b2d150e284854296f30fac20e4b77830e117c29e4289860e0c040f381ef05112dd622e848b0af21bac35486f90b2e14de24f85370b812dce4578b0a887f13dc21f4b7194162dbc00b88c785c2231a5b7c0d516cd2db62b187f8887f10cc21f4b6b8a222c3a4e8c46b13a12da62b187d28ee3163c3b84b6783de0c1a5b2c76314160bfc18081e715e52d8e22685a696c3119439e4b5d87da0e8a5adc3e506f12d362458989169a10b25abc379053a0f92473c6eb11cd2d4e4f4883696a329cc352453d9632128229dcb2f0ead14e62bc848b0a7a170429d85390dcd14f637b86fd10ba1ab42cb853d093d2cee2b98b3b0add2cd659a85190f312b5e1748ad6969f1eec5a5c51115cd2cee21985bc95af2b5c04c469388be1a4a59ac7d116121f5a56bc0f706252a960b680f8877313741dc84e494eb11ac211488185ce0e2a11cc235016608e21afc21109e62cbc2b9888114ea2a9418888d10aba0b2c17382e5008613841c580b9074a0ea41dd843706be08e411d891501f2072c0f68089058e0db42da8ad70ee61de4245845d169d2b5e56b8af70f2e228c57fc5850a2a2b9a57bc33715b70be4321886512d12b5e3d288370f761b8628a86e0954b08442798a7f09b929d61088a7495470d3c1a087fc94eb0ba418843bb87760ea23b8c2df064d18963b88624947b16ac2d4856b128d04a6094849e93ef158c27985729263059c49849b98b1e164c55a42ef802a004c00583db05de2a52497cb4b061923ee0ed82d305ed21de207849e908712e456d431785860aec04c80f5062d1fa61a782fa88a7114c244849e8fc3159c4974781823a05a408c476583a6171238dc1db09ad0f960d483e4893702e43f443e583320262052c0a5014e151a16bc0a70146128a05cc2d70f022cec05c87eb0e362c2c3ec89f70b721f841f287c30936012405c87eb05ae1e0438d8b0b0fb2210c3b2879b11b21ebc16681cb0c760bda3b2c2d70f0202e43f58351069a1d943d781e703de2a92421c0b90fd60b5c3c08b0b0fb208f415e879b06a20d343b28aa30f5d1c6e05c87eb0a221c6a3f0c84307ca1f0c4dc87dd81d629ca38dc0b90fd6)))) (q (q (ReplayFast.packedGroup 6 0x86e389821a915b228445648b98ac620a2456c21f105208e4389c4f10e0f2d1c40c461f8c3e1b1e40c85691159187e24583d107a60f2420783970252117c31285cf834a0df22b4c4f11051158606f842c814f0abc401872907ee13ac2b085790686199c28889d91246236c00f874d014e29022b0c82903b60d5c3e78565055e0f441e983c910620d541ac835b09360b944dc85690ac218944bf87530ade0c4418984d901e62e022b0c3570f9e0b9427582af10061cac39483f7012a02341e983c905922c3419383250b4a169c412811f0d8e142429485610de915a61ab87cf05ca13ac15788030e561ca41fb83d1012a02341e983c9067e0d0419383250b4a169c3d18625023e04bc36386f50a120b2441285618ac2187c3118a890d9a28ba2b0c2af0792265c230804903fa1dac4c684f10711107e298841e8a6f076c17d45338a2619ea12dc43504b5140e1e883d307920d245b9862514160ee2260c1d505f5110e16f8b58877707b40168280877307a40f8868084b706cc4e042398806025c203856309b6263425f821884270d0c49341c99172098a0e2c1c904260714007882917121fe20e2c213039220a40e3836d0166163c1758723064a04c40e081c504b6095c00a89110ad208e20e3c829038d0b262d984790b4d071e175858f038e0b24260856107b20ee20e3c58f05d60f341dc8561038e0c921dcc011073d0c3e274840f0b9d0b26059858f002a11cc29485a8842720ec0e4c563097e082c27984dd131a0bac109858f0ac2140c0e442138416158c25f84f309c2084c2b9827f88660ea2109c2130b7a2cba129c95709d21adc366840f0a7d084e2b184f30ae612fc10584e109ba2634175800f07520eec1dc88fd122a0704161871283930bac2ac85a9088611ec00a825b064902ce059811314ce084c47182eb118502ce0e48b57016508760b081028167019c29b83cf0a660874590857717ae094c0048bd103921c1c4818537179e1e441e78533043a2c842ab82eb0022072c13f82c916ba0fbc1f5808b016602d40aa80db12360c3c0858917179213e25ebc7f90f7a0d0c17d884b0dd618125e7c25317a20724590855105d625bc13c4b5783d2280a0e4c537079e0724299821d84a62f4400782c104f206fc5ab41c98392094c5e88323025a240c3c841c9843e094c5e882eb179e07a413c821d0392155c192421d852608725e7cb110ff2019c3de821f15fe14445e74b1183b61ef243ac8650c4d077627581dd073a2002164c27903920a4c16443a180a20e5c115894d0c41070e028822b10ea0412089cb1103b60bac129806714ce2c440e183a1022614242758bcf86862d3e17d8b3b8c82212c42986eb1269044e2b18bd104a609fc0df811287430d0c3ea82cd0742248a0e1cb110426094c5e88b3b053e09e40e187fa9677094c1098b1109d6299c3e282cd097e0bac3fd81c3039207f44db43c5886613c41e241c3837e084c2b181c29623084c4d68a6700ce1e0c3bf85110686249c378864510a1299e1758a298ace26be10a83108f6b29e42e442138426003c12982c106f114de00780090a6e1ed231ec45d0b2d084e0078253058226b45e8827903d209f4284821305d6019c0b881ad034a2c8419185510aee031c18c863c92fb25f42cb463d969e2b9c3c787d10eaa03ac4c382958c7a040a0e1c0670b2a070c5e8806703d2044c13b89af0a120a5447149af85d60c4214acbdb09d6094c1a18b210aee166449186eb0a9a1adc5e741c389e22cea089cbd1052a094c0e1827d139e2f740898ad2874315dc192429583d2094c0078bd104fa0b0414f80090a6e070c0e5806716421ed42bc859117ba137427883a109ce0a54471c7b1107f0d5c3d64295852a0b343e287cb095f0e5c33342958a22248c1a187f112ae1adc37586cd0b2e151c2268a6680cf003c004853704a62f4414a8b2b107a2f644d782790f2a06fc0e181e90f82019c14e88e3095e06941bc44af8fae1d6c5a38987104218ec347883b09e213841f8c3a5107d0a762b28b968227139427883a880cf0bac129806717a22f6413c81e9038606fc0e589af001e002429b8295165620f428480110a062f5c3ca87c10fae20ec4c3856309ba1904278885312ae2082033c00f001214dc14a8b2b04a62f445ec827903d226bc3ca84eb038606fc41e8509002215442bb89b907e20fac089812d00ce055406d8493035620dc2de8571086e24842b784f910421394245840f0a5a2c420d5c435095d019e5e8800f001214dc14a8b2b107a094c5ec827903d215444dc83f1022604b408f83eb135e1e543e087fd038606fc0e58b5d0a12050414e8b47104228a40d5843300ce2f22514c7950f822d1c41085510372022c5f08a2910750a7615784eb102620bc0dd800f134a069c04c883705060a7429685410d921b543658a890c521ad42a782250c2e0d5c1024113801200440a8815301b6069c089899897b30024007853704a60a5459582c104ee1ff412982eb1642155c0e483570fae085441d429597b220ec5e8825304fe2f6441e800f001214dc13e81c3037e0bac008856317be13c426e8295073e2f842b0487390e6261a5f0c5910a692f7e5ec8bd104a609fc0f2879503d21f045a3882097bb0a5429a4bdb968e1fc25ecc2530b1e0bac1924bd78aca2e022d0c5a114812f56423898697a7) (q (ReplayFast.packedGroup 6 0x66e046819a8c4b20ec1a187f88ad32f4c3eb4561829a055422381368a7b23bc3fe834d0f3914e6551877906861d9a281c5a712221694164846f0c4a14843af44d3811a273c3cf800b152912d642984ce880f13cc2788788880b162c2c689ea86e713ac26840a781be0b9418a408d905a023441480a70c99025e2458372811b025c41885b5011a2cbc41444038b6a1692200c5b30ae10fde1598aca87a714bc33c43c9831e08e61598374844f000c33241ab83de089a04bc82d1052025c3fa808d165e16e441285790a2218f404684f3080e158c20184db014e1f3c2bc855d0aae12dc27186e506c21f8c0d587b9059a1b5a0d5c08d07a6279c5408324812f025c2b4408d811a1e32053c08d0f1a0844279898c812f02343c68403080e20a410884e310590236046882c812b031c468408d814e02343e78095106216d41ab87f4812b20a410f808d047213c440c8511012a20942bc840f0916269a04ac0970f7202343e782cd014e16cc2dc88310fea15e41a18922811b0fdc24581ab0ea612541e4844d0aca029c10f8095011a117441885b50fea06e4526828d01be272a1fbc1ab0ea6025c3dc80a710061ca41fb88250b6616e441887f5068622421e4c0970f72029c1e488250b6616e44188b9d0fe90f262458401012e1ee42b2840709d6076c1e488310af214e42cb86e70de21bac20788290c521adc40c84f113e90f2604b87b903b613ac0d58753091610042b280a7080e16d43fa82af031a128441486b10d4e196c31486b506ea0f244fa440183561d4c0538511106216cc2da88250fea088e0c6848b0a7906ae2b280a7035615ac21b84351032209404b87b9081e13bc401872908060fdc203848b10520e4c26d84b70aae076c1cb84d302521acc35d844d089e088c347866f0d5a094c21683b7094614c4297815905e70b5c44b42238a1214442d488308357159417980970f72029c3958095011a0f4c0d588310b6616d42b988250fea122c15781db07920d5424d858f05ca2c34192831106262a0437a81fd01be033c53982228793029c2da87f50b662094245882909e2206420783c906e2128a1e8c461154e08121e4c0a7012e1ee42da87f5065a126c17282af0aca1a94358868f0c5211840fe8561062906ae2b282f3012e1ee405381ab06860ce41a687f509361e8c2dc81a513960a7441280f30a2220a410a8681019e01ec08e815500ba11345c888188357025c3dc85950aca0bcc0538401080a0f243fa85bd055e069c0d5844d137e1bc4314835509360b9418881fd08c10f2605385b90a562092179c0970f720f241e883d30c4a0bcc4188399869e13ac0ed851116761fa2179c3c907a20f4c31280970f72029c2d985b5104a1fd40c382af06820dd432b8659108e188c414856303b621a423082f30f9e07f41cc4097812e12d43fa88b9043e15a41dcc2dd1469025e25a87f5014e0f441e983c90a0620c42d98825012e0b74501830107720334312821989162dda04bc829014e140c41885b3104a12d43fa88b9043e100c04b8407047213c44628819043213942ae82ff06020ee40658b390ea5140e25a87f50ad20f441e983c905ba280c2bc850306020ee406689d10c4912d605385b5106215e42dc8b4b1049089e0698306843709c418240a784361fd42b4821b0fea0f241e883d3044e189405387b9055e19c43a9817f0aca0b74532821f012e02545018301096a294c40c831509e2291a338c5650ae2299427383c907a20f4c312894b086e209423f8819030e117c2078a43094a1424358865b06ea0d242d588308c9b15a43fa422784361fd4113856986ae1f3a113c0a70f72089c12dc0d1120d089e5328569044e209410d87f50ea6063405387b905ba12d440c422784361fd405387b90802101412d81a70ea6089c40c84330ae212b42aa814b0601089e1138171096b0bfc0e5894484b7029c3dc821b0fea100420289c1096610cc21a88190ea6096c113c555044d096e22682ff03962cb443a8422844f087c2018097080e157416e82e1043224e210dc2270ea6086c3e780eb168a089c3a9825b04361f3c2008405103210cc25a84ad02e21134492842284b7089c3a9821b0f9e029c3dc8825043e0f4404b808d07a60f2424583610d26277c24d862510f622bc16f8a0b16ea0c041dc883113720b142d3814b0701089e12d86c71049086e450821b0ea6096c21b88250c9a206210dc0a70f7229941e883d30792089c41286710c4a15a40c080a70f7229944508227104a139c2b2881900a2086c24587a3072a0a9c53086b08ce30b742b28a0b120e280c06a896f0d01089e05387b9114229942738565086620640288397044e05c4338422785ba087c04b808d080210142598381089a0a7c162842114060ee43468907039602fc3148981044d19c61cb84250d1a175c33881008d8f1b1c326c0a70c9a1ee2389c3970a222bb2383c9130b2d193620783d107a60f2424588c9072e1e8c094845f116a18941dc861f81a20c1a10dca03077222d421d40a7814e1fd410d875304b6187c412421b814e22b410d864d104a10cc383464d8f9e0d8439483f70e260134555864d01d6122c349895916822d344c281d506a51c4e3e780eb0916292c082421b81fa087c04b809514ca1c4c17382e901f2086c4684713843e03f42b28097012a0c4c18880f90022) (ReplayFast.packedGroup 6 0x1d82106c1b1082208344d344398196034c00b41978872065a470c1e703de1b3a0cbc1970131083621c88e1041910e603081a3022910460878838841b1f8410688d08363043c3fc8439082228042b28a03120e032c069810b0362005a500c835082310e40878b55082228045abc52b107528062b282dd14020c0424d810b139510462b28411118506c60df81b096ab10e412d8a4688230b7418082ff021606c40df84108873043c3fc810f1066043c3de810f08722d4e41d86250a552d465cf883c9683122c5bb877496771a9c4424439821e10e4087898d886e20e205dc48b06b20d6c15186570d220dd4216818f131a29042f785f90e9a02ec519899e887310e44d384390aca2ce62c782e5064a0c44596c29717552cae14784a1093e056c594c0ab032108b616b822c95e3065c0a64431807600fc2184aed94d61db256bc3450ec12b3e1a8852a959707c400b4a7f85460dd2208c2dd15e2163c48380cb01a62a52053c48b0422159c34786f30822161421680a70fb129ce06786c48823122c10885670b6214b4188855d0dbd06160c28410855b0ab4520417382e6060c2e546618cc2186a05dc6f30b02170427f835b01761b5a516c3fb14590e161c28b8494cf00ec01f842e94a716fc2d348ff8efa0d0c3ca47af91fe1ebc197879680fb01f40aa410f821e0b742b384af106a1fec5298777030e122c22f84a10d4a1a3c21680df036208541808a618196034c36c4a5d8b1e1692529c25b021d292e51d8a10895f0b74180810b1111043e08784af11961fea523c2190eed232e108856706aa2e5c24d464989c2137c25e8bdc895f08442b3892109e6232a087c5670c9212bc08787bb0f621d84245818708be1284352868f085a0d5406f89cb0f5d043e2578437021e1fdc3f8876713b7122c22f894f88461a1c3548876821f10dc087878f10361dcc1a084c48ed715e44e844c583b60e5c262410f973e10dc328810f04321de2328c2190ed9043e47983550172253c2c7856705ca2bc4490843716420c4c192832701e603d4085810f026a194454a83cd0dce0e243b5494f8f46253c1a0833f0ebd253e464875f030e253a479c2190eb912be21b88f30f761e3c3fb89b1106e206c27584ae91e7248421b856711e61ec424589db0a56117459482e506e2290e18984a101be2d424edc7b70efa1f045de840f09de0e5c46481290f2e113437385090a4614842a38aaf0d96169c35a856b099e12dc4ff48f3924210dc479878302b21ff42bc845d13b528f61cb8a5c93871bdc37e884f0d2e270a4edc7130fe1056624587f10e3a1fb420784ef0726076c1cb8129089a113c373850904a6255c29886b30d761adc34786ad0d9a10b41ca815913b523ce47989b1173e1e524d8c9a70ace26961728af1134923ce47989a786aa02e2479c9a7067e0d0c2b382e515e2122c4d2856705ca26c421b88210f56023450288f30dba01ec0aa814d089a28f402b811501be10b4347840f0d4a127a51ec12d0ace0b945788099042e0c424d8c10d0625269e2b382e515e214ac4d38a3d134b26c4471c58f05ca159c046864d134a032447149a580ee068c046858f134a0534239847b025e0e7c54a8923001528f63d5808d0ace281447986dd00f6122c172831301be04342168155146b1a442268a06940b032406786dc93a7037c53949b18b1e0b942b38b0d064e0c44192813113622a02479c2e501e60c4a324c83509161fec3248b770eed1926479810b0c9123ce3df87fb118620d43fd8793173e20f42c789d3067e23cc4e0c9c10f51274e5cf883d0b1e1cdc4d387a90c9a26944e0c9cf1049269e24589a701be10b4347898c93630e7c49149a785ca159c189498d83aa18ec17d46498ace032406787e30c9126062bc834308ba274c2cd49478c8a0bea4a2c931121a026249cc155006a11ec1c449318ace085c18c46498c921b62492c1e703de1b6228dc8c70602146c17f49238b162d5248bc8c90e81243e024811489a7002c00a890e822f033c02b81a3022d0f6e1ed84d2862f084418b451b80621b62037c51b00de09a211dc211062e08ea48ac1af033a0262489c52313f9243e00986da8f9f1d743e7877a9207033c47ec0c90db117362e6820491e70cb4435849b019e032453386d891c7033c54a486b8e6e0cfc19687a910d6126a465ca7f09c1230e1aa849a9173032436748ad8ba608aa440c8f30e9121d63c18b530fe223243ce486b934a193236fc4e50dbe1372418c52113d520b6178882d159e0d0c3ec482d8ffa0cb43f5482988e611ec527482588e611ec4f548198a4627aa104c209008a2e5a401c55d042213845bf8802841b083404c480385d222023fac0130016005400b47ef8026005400586c28fd3005435147e385ce2e623f0c043008a23422f2c5e506f91f3e23985210c391ee615487188f4707840ed877a81670bb400b408d811a02ca089c08d02251e7e04689b08f1b02345954067811a019a3a9c08d16b51cae0468930862f023418b4729811a2e22177c08d05dd082604682088deb023456b46e7811a28f2363c08d1195179604685e487cb02341f24693811a1f82005c08d0015004e04680128d0302345024679811a1e7a31cc08d0c710b0604682c0802b023400a4671811a1fba337c08d128d067e046819e8ccb0234435464d811a243a04cc08d0131))) (q (q (ReplayFast.packedGroup 6 0x6f60de820291e70d5c08c4655873a23d4591438980b607b432a430f918e22d40d586ce83471efc4638a61060e0c041718924832f07b402d807b006a001432a819707120adc4ba411982b202ec3e281190f5a23cc0d14119934a056405d87c502321e6449481e1061e1f2c27b8b690ae524a621b87cb03c20c3e28a82a9061e284208cc0bb0f8a046410c8762823302ec0ac89a512521f142ca893902321b440e281a28f03082c270411980b6033c07dc78101f604624a2c1ed03ca1b4249cc0bb0f8a15a40d149298f8a122c5bb87631252269c21b89210b2a019c2b486d100b6033c03d892b006a1f4c41483890a461b9a494c7c509162ddc3b181ed03ca1b442b489a6923f0adc5dd48f385be231c1808ba701961b420bdc1e703de1b420acc1590fee02ec0bd488b8ee62b24505887795960c1a35cc51109d6165c35c871a8667122c43b430b8f560ccc3cd415982b20c2c437c7fd0d63117448f8b748617056424580bb0f8a0d843ec88f30f621e0c1b3836901fa222c1d684ed09d6076c1b4836706c21f642c7871d0fda1fcc185844d089e16a42848bd50d221b2c5c28a2f056228b2185c48b06ce0da443789290d1e1ac42168b850c520c2c51682b10449222e3c184eb0e3a1fcc3f8840f072e29ac44586690d4e0edc4e2839490df1a0c211415982b202ec437415984320562449c0d313c11b4e278895a82b30d5c0ac45698b1e2c32179c2ed025e2e8c009415981761d8c2458158831f15e422e859b0de20d6432289fa82b3056405d81a30ad2068c4a281a30b1e13ac157835906b61f343e3871503b6063c226845b089e16a42848a2f0daa1b2c36986290d6a1ab44cb8a7905e5063e58c818e8657163c12a8271105216a20c7c1db03460abc1ac87cd0e2a1284195818f0f32290449c8619140e1af431083d189d614541e8432b8b1e0234250889302e21b4406482ed025e0cac0a782551051224e06784a110ee05c43e5805d023915a64a287d708ba15e43e687c70e2a15a4449818f148226040ec874d133d291e199834709361ea44cd808d03e21b62521c787093528f61158a9b00a5056605d8159133105ee1ab87d082b3056405d817b0f8a1d9c44587b106c21f6416f88f30ffa14ac1a882ff06021e744e0c1f1019626c60f486ce91e70b7c2c7830105fe0c9406580d303821b3a445c7830f8a13b6439896882f705644798159017626c421b817b06ae1f2c245888b14d61a9a0bdc4370eda13b40bd49b182b2291a4d2c0bb0fa9056605d815913331f441ab87f682b302ec0ac878310df0d5c3bf415991c610dc09c80bb01fa21bc3f9871d0fe2122c0ac87fd0af211744e18b2b147a1a9a0acc8e3086e02ec43787c5124205643d880d106020b7c4a3c3610fb105660ac87f8926f1e1c585486f86ae21ba04bc03b012e24da437c48b086e1f2c1ad8359034621bc4a2c4430f5921be27687cd0f8e1c5453586210d4e1b2c157899714b621bc43b4939867e251a471c8e30ff524a62508b29093d22e606788b891c702ec0874227844e0e9a14dc4e109b606fc14d48d78156064a443c2df110d232e290801300161a8a25ac6890a9212d243ac5210f3121be0278b248cab01ec49c4393872e1e820d1c3571251043e1ab87d4817702ec087865503460ba64fb87f88347043c05d865513ee20cc5a080bb0346016c03080bb0caa15943f082e901ea21d404c42e98aca235c18982e90d85068e08780bb0caa15943f0886f01ea0e4c46580990346047406786770d85232e2b28875972a269a437c3930aca046446b80cf0d8519563fd80bb119620e2262c5bf0b4e16944ea8824872703cc064811881770e4c05d8565021e26621c9c3930f1e02ec2b2810f0ae6131416e883309e2206c32887a5118a0bfc48380310196005a328c39703ae292a262c393017615940878573098a13c441944c587261fdc05d883310361e3c3dd84c5068226c43b943938176159408785710b7a02ec2b2810f0ae6139c1c987830e3a1fcc07e86510fb21fe427887f1072e103c53586690d4e0edc1b283630916013c1ca849f08be0642328c3930176159408785730b2a15c438f87f909e21fc443a8a6b081e1a9c471848b0ece117c24f4393821e02ec1c9856513310e4e05d83930f2226c44794393821e02ec32a89a70aca15cc27884e710de05ee2458651072e2ddc57682af081e0e4c33486a70d9604a41db83590946296c22782d702f62b62437c565134919562b28355167202e205dc8350ff620e405d848b05ba159c12d8777030e117c52141b18cb6191415640bb8f7e2d4441c82190eee02ec06780c9022f1f8c08b40bb91861e4c3df8839021e0b942c780bb161a045e51486d88177122c2c782e50e6e00644e080bb0caa1a3c21680df022e251205dc735101e20ac18480fd14fe1ea40d880bb031e211c520874d10dd29fe39b88e29383163c435833f138110460968af0855b0d044ee822c854b0b4c17a422d86b205cc1568374841b0a9411641c789122a5a0d8c33f14fd043e0878833082212bc20885650362043c0e3810b11ae1fe42458b770eea033c06486c2838f043c3fc810f1682083408680f501e6010c06f8411086e15940d8810f0f7a20745a9848b085a1a3c352835509362e5404c8877038e11345da86c2841b043c3fc810f041a2d02500c331065a) (ReplayFast.packedGroup 6 0x113438e87ed0fe60c6c5c988e70a1217f431086cb0dee288c54984f50c82214c083854f054e185c55583d089eb0bdc4c2854b0e9a17ac2978674894b25643e243c9803a02ec25287830792163c211868d0c8a0bdc4c282cb0f8a0c9c04a84c984221fe2252c7f7140e1bdc353871d0fda1fcc27588f9073a0e6c211868d0d12191442982f714f215343a6837309ea19d21e4c7d9059e267417b42db85b6132421240098e3e16a42c6858b143601fc4bb89430522097c008800901b6055439581528713163c0e5847b08e60e240f0879d12560bcc03d86ce871311ec2398a1a86a700743fd41c78b1e169a053c0a70ff1063e2a48372820f16543f687f308be116c1a9864f09d61ed2041c2d7020d01563478898803b01542ed835b06b200740c785bd106e071c1a1872d100e208c3c78b35010607641c482130de2196c3228acd13f50e261a185170a1a0e1432b8acd13f6225c42584550dd626fa1c2c8470f860bd422a8aa881070d0c2bc82fb11d2212c0c486eb137e2b1c2bd8a58803b176c02a835b06b2063c2de8b9f10261ce44178083003a073e3ca8b2f107500760c682af0e32007432b8659108e17fc51189fa810701542ed835b06b2063c2de836f01062e7c4178813031a0bc447f8385039e07642458a4d0b8e105452a8a22870b2e7c417873910260634275895f009601342f385cb0e9a0bdc321864110ca214c53b854e831f16f405d87510e961c043aa875b110211744df86f10cb614ec39f83c9130207640c741c7965e20ca041cb2f0c49015605d80550eaa176c1ab83550fa202e4172858f064e0c9408f823f0106071c1ed877314a2159439688071046077c2fe8a3f0205077e3068847140e04ec17a82fb089a115c23480210a96153416882d30b5217142848542838f1e9415483550172163c1ab87d105ca1e9404183250aca1cb44038823038e195c1ba81891482077c32188650f0227545c98219889a108a0efc2f503be0bea0e3c8470a65020e1a0833f0ee60f6c3d2406788e62f1a02ac5db00ce063405d80830dfe1bdc37e86fb0cb619142eb884f0d5a1a7c1c4895502122a3406f884f031a071c1ba82f5055e01520e3c35706aa02e41a0833f06de071a041c38506ae176c03383550172020c2fb85fd12aa037c10c84a48bef163c423884f140e0bd417d8a8d14ee113422f845b0596152c2a685a90e0a1dbc19284250a1208fc012874d0a8717dc33a4083870a0d641ad83570bb6019c0c683550172163c58680830cae17f435386cb0e320f243dc895502122a4414f82af01be21b404683db0da21dfc00c807b128a1764140840f072a13a428485af0a7d020e1c28847010614ce0f082fa870b0dbc19f834106ae176c033818d06aa02e405d870d0d2217f435386cb0712255408480df070a071e0e384a590521d8a0e3c58f161a06342528a91038e0d641ad835710da02341ed86d1003214ca252c41505ae150c25245338bde24a45178a5b0a6524a627484eb0bb121b63cc88298aca272a386c33f06820d5c2ed80bb01061c343b14543889a16bc2a185a88e1b0d54337c0b9048f163c17283270aca2e32041c3570bb60d5405c80830e2a0f6c38640838bb60d5405c858f161a02ec4278a8d06ae091c041809b10da023433783db0da2006403d88e7039624ac4148a4f02620c9c0a8855f037205ac5a448e7909e29dc423858f140e0bdc226845b0596152c2a6874d0b520c9433a8509047e17de29785f690db213c2c787990aca0b941928423089a16a44ea878195020c42123c3550172213c53b835906b60d5c43688e707b6074c3e6884f06b20d6c2f3862d156e091c3c088f388b6108a1edc58f0cde02342b282e5139e0c9c09883da91cf213c53b88470b1e281c17b844d08b60b2c2a5854d0b522a3c1928a870a1208fc2fb889690db0d5405c858f161a1e642b282e5121a239a214c39b085108d62658424830f13cc108823480cf176c05d806706ae1d141aa80b905ca163c1938187139e21b42c7866f0262134a0c3c3550172163c1ab874505ca0c9c08f874111e61cf40c3845f027a183432b82a906e923ce1ab874506aa02e4172858f0aca243458688e781f20c4a471c47b08e6134a436c2190e79019e2ed859501760d0419f832d0e7a1d0405c80670b1e19bc1ab8b0d0e8a1b6c17289cf176e002a3c0c4cd112e2a3c25c85f68cdf11ec29185a88bb7088c5a8883484470d5424d858f04461134529422381761d6411188348ad31a1c354888480ab0b441698951084a0e742e185db00aa122c16b438980762554380430f89e612fc3c04237885e197c1d341ab83ca082c11b4119918e06ac45a8016817702ec08c899882b3239c436411982b20e2408c830f0f6104660ac811911c60e2405d87c5059a1ff422e857901fa14ac55185690b7a24022b4c48b0e3a1fcc3f883a913861704595852d0d4a1b5c25b87f909e6158c26d438982320d5c0ac80bb0fae0e245cf87ac8713231c0d588b50da10ba641e87a9068e14aa0cbc6870d520cca08cc11911e605641748928823323cc0ac8929061e1ec408c82cd086e24843f8848b0ff2103c27985630cde0e5c094844d0b5214241b087d90712117c3ce87670ad226b40cb86ce871307841298a110a5a16b435989ed09b5065e0678389021a033c0cb44cf89d2133a494c8f30ff5)) (q (ReplayFast.packedGroup 6 0x96012874c870b191456682f515420bea0ecc34306ea23a432b81d9070919f602680510cf91a16543888d07c119be238847705e70bcc2c88012858f1d8c1638af3133517162e2864f86ae1f4a2e2c7910b8a0db43988827101620ec2bc86070c2e1ef431288908c9321742bd83848c2f0b742b28a03120e25bc57146078692220c42f84c88bef0abc1ac837506b6064a2f6c47702a917163c8883b15fe17141b687bd162218942888b4e8bd301744da45db8af206c437884c88b8b241c3c88aff0b8a0b742b2875701a2034c06583110bb6291436e45db83fa15e42ed8731104e1dd4157851116d611ac26488db112a14c437880ab02e618a42ee8a3c8bb70d245b981bf0d81171617483ad0aca2d9421a87568b7f0cac45e44d589d213522dec8bd0f1116a61d183be8a8710d44fb453b91fa1dda299c0c914e5146e0f881e90db11436371883889eb214c50844d5872e1444583880089930d2443844c78b2a2f2a262ca03116a2ec213fc21109e615944fb827f071b19244018310818b221c4578787018a00c41c644a5894a22a2261c2111075129627987d2893311ac3bb445b8ed61d8221ec0570132085c3de43db907a29842c783d183820c921cfc7e105ba159444484350622252c20080f311e206fc11786dd01a600ac08e84ab033e085c1cf43c9924a1e4a182c30501710e7e0fa84f900662f221c4c56710fd0d4e16f85651112241c18880bf00620dbc06b4305916a0b7c18080d105fe00c42b28311037e274436042e986da002402a87bb06aa1f9416f83570fa220d450185651112241c1888031017e06fc00b4223860a1de20dcca130eed029e3d482e90eed01561b680a70372002402a822301761d6c1aa83570fd61f5c16f856506260c4406f83530d0a1de21a9c2df143e0bfa195c347069224dc1958b0a84470db4111835308ba2c62111c1b90012029c02a80bb0eb6088c295436f920e280c0df8a9884470d2439e8347161624dc111874080ab02ec3a1835501720d5c3d682e50aca0c4c06f836f00aa1a921b7c7c106a7122c57242e9811a284a0dcc009014e1efc0dc835304c20ba21a9c3550f52279c24d430581aa1b72111c08d153106e605d80a70eb21e4c41e845d037226fc378865b055e1c620dcc36f08ba15e428884eb0b2e223c37785af0d5a2b92053c1b9014e0c14111431f847e098a182c35706aa1f4405c82dd0b1e1dc41828324856b04e41308907140600c442c42a3885e2924082418d918a222a053c2a3014e06340dc82b506ae0d5405c8771023e0d4c22f82a9063d0c1648380c106090d4e16f858f064a1dc43c380c1060a2bcc0e082fe856b0a8c0dc80bb06ae0d5405c858f05be1dc419282b502721e1c060830501ae1e640f882fe856b0b7c2c783250ee20ad406083050f322c8457943058aca280c3f0803103822a5215ac2df120e0ad4182432b86a6231c4f3832b05fd0d4e3ae877b011a033406a86be865700c457a431d918e0c1c18081ef03d60b8c35742b58f320cac3b142a386aa0d5c0dc82a308be1f5424d877705ba0e2200dc01b01b90a8e15a80a706aa0d5c0dc87d509360b743b883530f260a8c18e43898b1e13121a9c2dd0f0e030428d431d8b1e1dc408f818d063a0c7e1a2837510c204f218ec4c50eed0b6e2d3858f13450ad61aa835703721f5424d87a9139e163c3b88a53088e209423f85bf12210a261c3838309a906e60dc800901760d5c1aa866f0f590716172839f018e248c335893104b906e600487be82d7163c05c40a7817600243a1816b014d05860b0828882d70d5c3a2856505ba2224188830105fe02fc0df80310db505864638a98814f02ec3ac401d86ae0d543a2874705ca163c3b885a50b4e244422389d509a5002600e800910de1fda033c9591309002605380bb003a1fdc3a4835300ce041c3ec836106ca076c167858503961d2438e87ed0fe60bc40f0879d02c2113422d844f001214240dc884702d60c7417a41b9889e116c3c187c50e3a1fb42fe86f70372040c06f84c911a106e60c58499151e16c20b5c1e303a6161442782db0b8a210c2a1416183c20d941b182cf0b0a1c743f687f308461a0c3468689109e191434f8b3b03160ad436b82f50986131c18f8a89145d019e3fb874900ce041e58f876680cf163c18d85950e921c743f687f302722c340ed8783038a0e2436781d303c607845c9879d0a42148c1ed807b14361f1421e813100ce0b341b48367064e05c42af8b4902d606e404d85e701ce181c2e18103025617a42fe40a7817600743fb83c9089a117c3b387fb020e0bec31d81610f060f443ec8361014e1f120b0c0bb003a1d243fb810705f6190434f88530ba6190c30183c9089e116c226871d0fda1fcc51181610fb20d8c1b285e709d6153a0b0c0bb0e921fdc3018a2310ca1c743f687f317261424275837311f229e4553854d073a2a4c55f86750b8a057c0b085ec820f007405d87f707921fec22f8767089a041c3c183d10fb20b3c1b082f70f8a029c31d43d18b2a1d243fb81c5172613d43fc8563094a163c17283db064a27541e844f58b1e0bdc4c282cb0f8a0c944ea856507b60f465ca825c820f00743fb83c9089e116c05d87490fe6041c3ec8585059e0d8c1b282f70c76190c36b860310ca12e45118abe820f02ec3a487f709d623e41ce844f08b6) (ReplayFast.packedGroup 6 0x1872000c9a705d200dc02980010b660074219897905d216cc0e1816b05e20abc588897f0ee9014e01b82e9003a10cc00080fd075a269c2d9858f0386169c2d2891108de03140c482df05921484009800b064a035c10d4001806e0ba42d9801d086625e41d689a715fe16cc0e1832b02d61dd40ed82fb0c821a7c2e982af132e0d5c23088e907c20d6401c818302e6177430c805300020812195c5b30b1e169448880c503120b7c164832504e222ba164c5290a0a0b22062c2610a52141406282c985be0c92062ca150ada1ef200ec2c905d200dc062801d03b605ac2d982af06aa25fc05c81c30ed90b2600e82e9006e03140b585b3119e26540ea855308f20d5416d41778026002c3f440c582ee03143db42298f421e3446540c5858e0ba401b85b30aca299416e84f9135e03120bbc01d006e0ba41ab8176844711d429185aa82ef13ac2d9822302ee08a419580b906620cbc3b1879908f20b245cd85ab0b1a148c527432b8b1e070c2d385a512221d8c2378a4f068a21d2114c2af00a203f42d98595132a1d8c23c81c705920a342d5858b0b1a05c452788570a46075c3cc42238b662ef4114832b0172088c3d7432b83862b5c0c4422980a203f42ca89950ec211e40e3828d02e2215c0eb8a170f2d05de2b2805109d60b745018311039607f41148a6b0c4103162b287e105ba0d5418880b909b2031200ec2e9006e00740b585b3065603dc0bb82c786ae1f2a0b5c32d02d60e120bbc32b09d616cc07b849506ae1f3438a87c7072e05dc1aa86bd058e02e21c2c5b306820cfc281432b89d616cc380874b0ea21d3c1aa80b906561af40d881c30e790cae1cb82c78e3608ae2848a5c82ef0abc32d8629036217dc0278996803b0ba401b85b3003a05dc2b1894a8447280423c82c9042716ac2918aae83131e5c18d858f14ba0b6c48885210311070e23c81c6831311bc50e417789f222a200ec2e90b6600743a140ff957a18ea07bc5651295015e0bb8aba806f03fc02b80370f2a17141aa80b906ae1f5c17282af105e204c39c856305d20db45a384eb104203dc477853906e2273c3578419031201244af4189878a0e4447c40f783b613ac1ad835906ae0abc17d80f7031218ec32086bd1482179c2e986190a9e118455c8583040a1d3439040ff806e0ba42e2879501fe015a0cfc779019a088a07fc7c1055e158c1aa835701721f5c16f888906222b4406f81fd104213ac0e14057806e1e542e282e90eb603fc21a82af0e7620bc40987390ac60d541ab80b90fae0b94188831303fa085c10a80f501e611840cf86dd013218843118057108e196408e82ad019e1de207fc2e9006e1f041ab87d7140613141cf40f78cb60e1201bc5c5006e03dc07f877d11fe0d6c1ac851104261bc432d864505ea0bec16882d303c60fdc40440ff85d215e41aa80b905be0cac56885bc81ef15e415780f7006e0ba407f834307bd03fe01b85790c0e1714174835506ae02e4213834701fe1eb43b1879905be2ee404682c703e21b44066866f0cf201fc5c340ff8a220d5405c82e506e20d1c1ad835906ae15e4157856305d21254275843d0f661c442148ac70b2e1154205804d0f6613ac1578563045607f418c80df01fe17f430086b50d3e2a9c52d85cc8457013411586270c062a72214c4eb0de21bac21485d70d6e07f45538319040a037c30d8bc3010910a627586f10dd61bb431486870d3e08ac2a3867d08ce10a221ec563111224dc501831115a2037c05f803103fa08540e186a2884f0ba41efc495060b144415785790b321bc432d8acd0dd61adc343862906b60d641ab84eb154e236c182822b007a1682182c03907be19f201bc579006e1e2c15780f789d61a1201bc5c505d200dc39f84350f0a1c242bc856306aa0d5c05c877f05ca1f84189831101ea03cc10b82150d7e02640cf80190136015c520811d01a6033c3be875d0e9a18fa01bc2af0af217142b182e906aa0d5c05c80f7007200f401b87010e2a10d41728313062203d40798217042a194c04c819f09d6015c115811d0c42033c42e84c90e0903de1aa80b906ae171407b8343068e0d2418287450f5a110c3b1430586aa02e415785790ac60b9418287e106260c4407a81fd042e026404d8a410bba144421384eb06a6119c22a840a884f1ecc221876888170d641ad85e70c5a0d541578487151e296c25c86c90d96140435a8b5e86a714442cb86f10dd618a43438a9b04562104029430585ca1d0c1a982fe81ef0d5c15785c505d203dc3a283050f5a0dbe28881db09d62d3a182c43506ae1f1c1aa80b906b615e42b184430ae62b443b184e70f9613242888b6b11b60e5c375841308161a1c2138a8e81ef1714174830506aa02e4172835b06b20abc2b184950fc20c4c1888217042a03dc07a8099013610f42ed836f0326119c28b8894887b0e0c275866681ef0d6c1ac82af092a1d2c2ed80f708ce145c44a81930146276207bc7e10e960d5405c82e5062207f418982af092a0dbc04d809901ee1b6c21e862108c110f600c874b0c910dbe2ed85790bee195c42e859b0af61154243430586aa02e417285790b8a158c17487e106260c4410b8215060a1d0c21a80f501e6067c362843d023a033c22d43058ac602e4172831106de0c144e8873c8d5f26e45db8ab483130624566804d0cb217fc3118a6d01fd))))) (q (q (q (ReplayFast.packedGroup 6 0x267a0e4c4eb03ae08920bfc15b043905ce42880eb052904f63ee863a82772dc43c741178afa11542f940f18b1a004a04dc591174502561858347121101ce04686c280af003400286da80a7113444240258aca198a010cbb10f55007e36c816b1071007621a80ba803315944f9400391860d5c001801d0b1e027c02980fd05d200043df87770faa05cc1728b0d064a0c9c11f80190042007c3d4833f03c214540e482fa803f0b945dc858f161a1cdc326808d00ae273c15f801e80430b945dc858f161a0a7c15487a9011a015c4e7801f8db220641dd401986ae1f54415880f0e6e1cd43df8793055e246c275809503fa2cb414b89b7022e026416882d30032026c54f4003813e00940298341003e195c42382f505a215342a582cb054a0bec306865b000220ac407873502fe00742c78325064e08fc08f813b027a00842348457000619ec297850b0d35009600087be803f014c0bf8359013e00043df834106ea000439a882b00a6027c3df8341101e05fc00e858f06ae1f541728327023e0c9411f81df0bfa0acc5208053068205fc078868d06b6179c2f082a9021210941f18025003e01cc30741d18fb6161416a40c58ace2dea04fc09f018907161e48306813f000404f850d0f25043e3c888c715c5027e04f80c58002043a04fc355093607642b3801d05ba1dc402980fd018e0c640fe82e9000203143bb80011056203c39a835906b6081404f40c58ee2031c33582dd0b1e0c942b38b0d1772284c02b81c4813f13ac02982af02fe027c2eb8ae10189027e02984eb055e1a3434c86d507c6108c52d8457013e225c300804d115903162eb8629018a05f411281d10b8d08162758053055e0e8204fca9d07c6027c0c1842a83b3000441c41c3837e0c5201bc903006d068e3c981a30eb102761fc809c8073159c11d401b8072006a012c3830049027601c867c807f00fc56a401b813a006a0d8c3871085066e2b3831683270fbc3e741898aaa200a0c1c03f145905ce172890c82d70b9c514416381a214ca089c563061d03de2c7840280fb0b74561405386ae0d5400e800109361f54172807d00a61e4a012c2fb004a0bd2078c6450c260bec17a813b00421d3203ec0010eb20d5424d83570faa044c3df82e50b1e20ac39a880f0e6e0ba424a80f10eee11e419381a7025e04b4098832500fa026404d8a4101ee17dc32b884713b903de19f886b0f522c84481407d84ae096448186d900fa27aa078c0010eb20d5424d83570faa044c3df834101e2195c423891b05f503c6000873510561d641aa849b06ae1f5408987bf101e06c43468341055e0d6c1ac82ad045a0dd431d85f9030603dc0b180f105a6267c1f186d708ae12e444b416380021cd441582af06aa126c1ab87d502261efc1a083750306203c0d880010e6a0d6c1ac86d50d321a34157842f085a10942d78a2d09de0ebc2a2411385ca165448383db05fd03de1f184cc818b05fc081401d803a0d5424d800106ae1f541728052813f058c5458abe80af023439b8bb9064a2c3412782550db2066c4f5807b0bd9014e1c48838803b000441e801d00021e4c00080530686203c39a882b1121014e157835b06b20d5c1aa83430af200041748495101e1cd4415875909361f542ed87771072014c0c9809f0136015c3d481d511b9015e0d387370c9a044c4e7859313d611dc03f890302a9014e15783430af20dd432b885d0af62b1c0ec401d800220f40008793003a000417484950f7e2f2c2bc86070eee20e44158735055e0d541ab835906b60c1424d87d5068e0dc416f80a70ace2ee43d48429139e165c4f5844d00fe2e1c523401d80021e4c00082e9092a1efc5e58759107200741a4877704b6043a01bc15500f61b6200ec4eb10561cd4157857916d60d5c49388db0a621f54378856705ba196c1ba835b01560c4446b8a4103fa11ac2ee83528003015c00e800105d200dc02982e90b660b1c21989790c9d014e062827f103900de174816b000200dc07b8357072e253432b82f10f9a2544346864500a503de1748001006e0d5c2528744806f0e5c0b582f10b66159407b827f0eae209c4a689510cae1a3432282f5059600da02bc2e9003a00040b985b3165e015c40e417385d200040b982e90b66000459781890fa6070c1b080b8838716cc597839713ce22bc3d381cb1495062653282dd0aca0d5418880b9045e22ba02bc4f7115500de1ac835b0622084402b401d934e007401b800106ae1f5c2b282e509860c42062c43311ed014e1ab835906b61eb438a87c700a500de01b800105d203141a181738f7a09fc41f40c58a2215e400082e9124e1b9437886eb0de6196c3228687150e0d5c1ac835b00ae2b4413f89510f95015e398880b0f7a014e17d82f503c61d344fd8057047100de00082e9006e1d6c21a89f7107500de00082e9006e0d0c3a185430f7900de00082e9006e27dc21a827f06ae1d1201bc511124e1bac343800105d21d5c21a83570fa623dc4a8881c803b000417489a7003a13dc2198ad111e2193a00ec01d10761b8c1ab87d6803b0b7c10f85790b7e207437182c680030004174803700a603143be816b0b66269c0e1801d0eba1dec3d182a912fd031617480370b6600044d3858f003a169448882c880a7000439f800105d200dc2d98435118215c200ec58f14ba088c29085a708de) (q (ReplayFast.packedGroup 6 0x6940a7812d0c720de20dbc4950175061645380ba82eb00fc3de879115fe2c445a7416d83da247a0a0c40f08a60ccc2458463094606140ba8a8f050a151200dc14f06f205b43cf4007800e20e2004ca8f050a1502003c03f0f7a209c12e80090eae001c09c81411076071c02a87e70b4e16ac167886301621424321864107ba148c30188650c6a1e9c1b1836514ee07840db801b1326062c55f84b9046d06de13482670556091455f41418012000c3fc803f000e09743de8733137a0ce41a687e70f4e022c187807b00fe06dc06d408b800e022c096863906fd022e0a082c6801300241484055807e1ef42d381c70b5602c43f38523066a1e9a004c00904ba125405d85a70aa225cc045857080130154039800880ab14ac004c83b04ba240440e8295072e139c20789510d1219b41db86870d5203f424a803f0f7a209c39880550012122c19981ef072a0b5c22f87e706ca0d8c0c8429584ba125445880ba852320ec039852a84cb15e414a4073807e1ef419c834d069e1f9c3d387750192033c039425d80060d043fc42078b6a02ea0f7c58f0b6a169a0f3c3331039070603d807f0d8606de1868b0c826b0f94163824f028609f208bc2cf064100fe01f8316822314644b1410f81d6226207dc183142102c62c6858b0fdd022e21b84f8807f045c399803f01621d5c04583770f3e1b1c0d080fa811702c43ab81170e66022c1f2866501f70d143ba409f8af2059a045c37b013e0c1c058803f043e045c0458139021d027e058803f022e07bc0f386c31416022e049808b036e027c41c40b1807e045c3998915057602c40f781e7116a1b0a058c30701a6032c08882070d8500fe01f87a701621d5c45a88c506560cba058c839007e1e9c05883190ee902c61a187d301fa00fc3d381170e6604e40588665024e20ca058c1170116024c15c81b7013e0dea01fc791022e05c41a187d30e66075c058875701f620cc33282831072027c1bd80eb053e2bfc5998103166e01342fd85fd0d1e213c35a842f07c62a2c287803e824f125458b8a7081f712541a187d30162098408b81350a2a03ec1bd80b5058a024c0db8b091076169c0a58787029103ee0a38b09107502c61d581170f2206943ba81b31066049c22f81af03ae04d457f851501f602c446f8423103a1a2434388530dd6135c16a839110760efc0a383290b4d03ee1a18261060e216c07d802b0c2a1b0a093c45f024e263440e412783ae048e1cb842109ea1a2208bc37d06f2051c41d812710720a7c1a187d3013e20cc08b8791057a0cc208bc51108d615e42cb86ed0d3e1bac35b86ef104e202c39884eb03ba2a9c4478a5b0a8e14c420a840d155628942e186110246045a093c37d06f20a7c0a3883b06861f4c413880b0e621dd441c809f065a282c419851103960cac22e85790f4e165c37886eb0dda1bbc31b86b70d3e07043c88aff0a1e07745538801111e151c1cd8531082a2aac51285e10c5a170c308811700e2049c125826483832dbc46386c282cf0cf457d413586861f4c09a814986c21f9a0a3c5b5107104d62ad830105fe164409a80110196282c0608ae30646051c1bc837b0b220524127834882930974045809302ce06da0a3c26b0522097209ac58f1076164c186855b05fe0c04018857706561b0c3d381e70382147419181350282051c0a4837d06f20a7c57f852706a60e441cb83f5103a102420c854710662824365435395de20cc0b3c5b9107104d609a80930112059c5e64345906629c40c0834486931ccc0b88665106629c41a2c45f0ad10d0e41c83170686027c1a0883286870b7417f8301006215942b884af0c2e04e406b80bf11110d062da833f8d6220ea198cacf0f4d027e2dc809f0ff10cbe18380d30d850cb618382ff05c22b8a195c1f103d21b0a18cca0b118a2b8c4f086c2862f000c3fc430f858e0542186c5930b221fba185c55b16b1096e42e86b503ae096a182c511099d0c0e3fe85190af20d342cc86f10c8a130217ac42d08560394113428b905a14f404688b9011a05540a7807b025e1b3a11bc585048a0f4a0dec0e5046d05be224816e810b03ac16686830d1a191c32285d7061a0bdc082810302fe0a2c05180850c3606f216ac46505a9088628f826907ce135a0dec221037908960ea822482b30b341a68158845308a458a42e7837e0092158c48b13be282434842a185620a8444b4095812a0ba43fc40958176025417387fc812b1fc417a80950af213540e5830315d60b7c4a387c485eb02ec0688767072e0b9c3fe809508d622944df42e7886a2db42004095812a22d417387d9067a1d9c30f81f1136102563ce859506a20254221876685d3158c36942e785be0c044e082fe85ab14641a8859e85932ee433c42c787ca093c19142b38b660022157c6eb0d550ab62d585a70b1a1e32061c0c10186026a154c2f90d6e0a962a683728307234c4a840ef885a10ac077818283930a9c0e4429793d2169214ac2cd0c7d0a162d88285099909fe00187a90b6a1e7212dc51d126909660eb8782812b02543fe879d06761f6207cc16901f1095e108838c8477148c418423990ce260a0f1c1e30ec908be06a8af4831f063c2cb422d836219d4072865d074e10ba114c5fd109e29d2111c7a10a4608a210ec81b168e1e3a10dc7a5103608160f0895683bf28341da41d9859e) (ReplayFast.packedGroup 6 0xa5600282c6833700140cd4291800a245201cc0050071099e002879e841700143a941c1800a1b1a0dbc00507c905be00282668293001431c4133800a0e3a05dc00507a902c600283d6813300140994091800a0b02045c0050795021e002867080ab001404c404786961302022c20b02dd010e246815b094101062b58294801f0a9c2a0400d89d214440e04005800a1cdc0488047008a05d4103829105ae065a002c005001e003405880410d46015439b800f000a00342da86dd0af2003c002800d036e005c22e87128083003c002800d036e005c39b808b00061b3c2da86dd008210dc15886da8083010c0db8087083a011c02080050b5102c605d800f000a003419686db0d7e003c002800d065e1a8c0a480b10d890526045887312a102c6007800d000a0e5c0db801705e20524360845f01610cbe39b8043000a10dc1d1832e865b003c002800d065a1a8c04381b70086011c02083a3066210741e0433184061cda197c1b70086021c0238041083a0efa196c0fd036e1cdc1d6843b05d106de39b808b001e0014006832d086610d435186db01d606dc5a286be865b1cdc05d85b905d3081c2b8400785d2001a12bc257000d0cae4bc8006818b031400343298712001a0c3c187000d06ae0d580068227044c003429b8536001a0cdc19b000d06260c48006807300e400343218dbe001a18cc407000d05ae0b58006862f27dc003430d935a001a16bca63000d0b56373800685570d7c003429593fe001a148c4e3000d0a16581800684cf1a4c003425d95a6001a12ac9f5000d085e10b8006841f083c003420b8416001a10ac215000d08de25f80068423084400342078ac6001a0f3c4dd000d065e2708006811f136c0034057897a001a021c1e70e6e010c001871f0b72015c0cb870a80af003c0f38737086a015c04580eb040e2d143934043801e00140068055011e0f340f3804307d60fbc39b85b9092612b2103c1e700860fac1f68737008e010421983be83cf010c1f583ed0e6e011c02081e70e4e0f04101c4f1000d079e021800f000a003400b81e70e76148c387873700061c7c2da88c901821c2a0f3c4e90a1207061cb845d0e2612d4210404380861c2c1e787370122011c022853509c61cca0dbc73700061c7c2dc819781821cda0bac4f3000d010e0078005001a01540ba87370e6613c4393800f0086015c028808b01d62c02021c7370082003c0028043001a235400b840f09160e5c094844d08ba252439d417581220f3c29a8047008a05be26f800682c711542114149834a0104007804302c60452093c3a70cc2080a041c18b010504362da80c1965e001a05dc00f001a001402a408b8fc21c5a039c4e5000d015600186ce807f03040b74007907200fc00187f900e6001c41981b306f900fe41c803f0f7a015441d807301161e4400187f9017604343ba846b11390436045879100061fe403987330d8d02ee01f87bd0e660d3c3638774811701cc02a883b000e20cc01f87bd0e6602ec1a78339069a18943ba87e70f4e06b40e0808b08ee11c43f7825505820dfa045c15501160c3a05dc21f00aa05d441d4073800e20cc2dc831680ab0c5c00388330b6601cc21988a10fa610fc3c88757007e1ef44138731010a108c22681ef00aa1f9c1ae885080e7207401f87bd00e62d1c3c840738eae00fc3de88270e6201cc3e98085084611340f7814880e700fc3de873300321ca45c787750fce25441678337164d001e19f81270eae20e400387d30032065c24a82070ae201cc3fc89cb021a0df2039c495024e1d5c1b680ba800f00fc3de82cd000e01cc226899e832f01cc5ab8839024e1d5c01f87bd092a081c3f380030ff20b3c0398baf0b9e1dd20a3c58f0ce2242c48a40b1832e1082039c1270eae00fc3de80b10c4a20ec0398007069e1dd40d283390fce0d343d381c1029a111c208808d025e1b0c0a387330ce218e41f787ef04aa09e40158702828f1ccc31c81c1000e125413e828108fa093c01583e9016e0262058c1270eae20e40038147007e1ef42c780b10fce11ec19b8774828f00fc3de8495040e001c2d28911028e15540db87ef17421e9c19a89d50fcd06de01f87bd08e61dd419b84450fcd051e24a82070916001c2268571086e253c40e4127824e0c5c0a3833e831f0b9419241458dde1aec0c74127824e1dd424a8344824f049c0a2883b000e113401f87bd08e611ec05887ef0b4a14843d381e11781049e18b803f0f7a06dc3ba834b066e1e9c3f38839028a20ec2c7800701ee244429087ef088e07ec09387d2836f051441d8007089a00fc3de8733036e1e9c19a87e70d8e1e4450388390c4207240fe8b3f053a1f4a0dbc00708f611cc3f780b117410516003803f0f7a1ccc2ca81b70c4a0d3c19c834d0eea1f9c3d3837d028a0b1a003c007067d070604681c0836f00fc4de87bc82eb14440ba40079072001c2da8316800f20e402a80070eae00fc3de882710161ccc39880030ff207bc3f382cf10c618ec32186410de6180c432869f14ee25645d783e30fa61dd4532872909ce1e442d58a230a12122c1b28008800f20e40db8237107607bc3f3800700320d843e94007907208dc41d81b7092a081c003825d0eea25a434386a908be15c421b81e684bb24ec05885a6846f06dc003852b007e1ef4399834f06720d343ba87e70f4e))) (q (ReplayFast.packedGroup 6 0xdc6048854e86db024455f435f81220f1a1aec0910b910d6e048861086b3024433d4357812217ba1aac09113c50a360488674826f02442e540e7812217c2064c09101cd022604885d880f305bc0d2807902aa02240d4828d02a2032409b42c781f20b1a1a9ca8d07c6271a159c5b505650d3e07c85aa8127024c40a433f8006286a192c4eb07261e840288a7a862b0bb42da8b4b0f550bb606680d50592000c46286ce85af18a42eb804d020a042406f80a912f60c52164c0030f390246048882f07fa0ffc1fd857910f904661038118858f06b42d540918122205c4158003040e1fcc4b884e707fa0fec1fc83b28123024441582070583080c4b84009958200220a2c5110289081628a8204857f12542dd42b7892a11fa157c49508f90a5624a8480801f12cc007426d8962003a0dac1b5001d06860d0800e84d711c4007424f88de003a11cc4a9001d06ce0d9800e843b12ac007420b894e003a0f3c477001d06b623a800e834f10640074185834e003a0a1c479001d04d621a800e824716e40074101835a003a07cc5b7001d02f6219800e816725c4159856e8123000c3f9403389ee22a40c24017840e15ba007c1e70fca040400187f7002e00cc3b9800f012204d41bc409184d60242007c1e70fca000c3fb803302021dcc00b8835001e1eec091857902861e3c2ca826d053e052405e812d089a24143918bdd043a144427581db0406165c37886eb0c521adc12a4033906a003c3dd812302860e643c74017906a003c3dd81230af2050c3c78509002e1dcc1a788bf0de2191429b401780061fdc0f387e50202005c1378090802f079c3f28017020202cc03d82ed0aaa000c3fb8835001e1eec0a18379041624640d4824f16f209e40158033043a080c07c401783ce1f9400187f702020b1c0468835001e1eec09181430b2a08e44e68bb913761fd405e82c107da0fac1bc820b025e2464127801704f20c94015821d0aa203e42b58bc881f320d400787bb0eaa079c3f281430f1e0f041d280f913961f444c380eb01fd08e6080807f047109b60808281128601ec05982398202023403d82c9002d06764328a7482db0afc15b805482d31a242a4833e8287050c3b9812302da1f942bf81690f760b3c31f416d833a05b40dbc2e5065105b609181430ee60d3c3e8885110961bac35581228287040400187f7057a079c3f28379020202340db8295025e050c0b68016845b26a442582ae83cf067409181e7043708e404e41e78a22048a080c101033b1eec0b4c00f1069057e00c8b96827722ec03280388233080c2b941018f4a0b5c09140e583fa065a05ec091029209b409682c0813b0ce4424400f801e1d5404e82ff060e034c09d409d801e1d5408c878f116a048c0e580bd0276005c5ac88c50ee61e94235851d11be027205ec1cb001e1d5409180d303e20c043d282df017215fc19d800f0eaa048c26a809d800e206a007c1230af2048c288835309d61cb4403882306aa086c0e58357073a0e6c00786990d221a5434b85d70d6a1a7c0a28aa706e629e422a854d109a039405e815f1046201c33d860b0e5a0a8409585410a8e0d8c547809d01560402007c0030fee048c28883550436072c0b4835707360e741a984eb0e5a201c411800f0d6e2a9c1b982f5091e08b2007c0030fee048c28883550ee6086c0e5816910360d5c1cd839d04060d4c27582070e5a201c41186eb0d9a165c22a822d033a2b2411b88c5037e1e9400781e6845b12e4116435782460d4c2758a3b10010d56197812286a7048c3c78b710ee60d262bc83458a220cba1a1c519065d0cfe4298304865f11ac3838a74855b11ac2ce413b85c20b8c00b41238246000c3fb4123906a20dc09187bb0b6a04ec22682ad023222d43c7830f10360e5c210868910a60cbc185c1d714210ab641a88370b6a0ba441a843b040620d441b818d840e25c209dc13b02461eec41a88370b6a169c2ad85510b1625cc18082ff055a063401885b50ae2035c589885a831b20dc09187bb106a16d42d3855b05fe162c15687a5039615442b8843701f6206a09dc1230f7620d441b85b5027204ec10d818d03961e9419f85a70b5625cc18585090eaa0a9c101881b06832cf44ab433f906e11ec23987f5106a16d409187bb0b1616942848139089a086c0e582070ade080c40d839715fa255a197c7a5118a21dc09184390f75048e0918834865b0b3c1964225854e089207ac0f511a102ce17580b2824720dc0918001800227a2091c001106e1fdc0918755065e206c3968823067e1f44042834108461e3c22684f711610d064c3808506ba108c24d844d03dd0cfe1018a64865f0eb4060821c8247048c197881b0b4e162c15687a50663078407d432f886e2042091c44d0246051c3d2432d866e0be2091c1e1061e048c40d430f886e0caa156c2ad0d0225242d380170a4603c216bc1e105270d34288892c833b0c1c18081cb02760b2c5d4837282d315e40c1845102d1003e296800e82d314442cb846b0ee6115456383970e5a201c41184e912ae2b740e5867512a21a342eb8169033a1eec10dc30705fe0b84564419d83c603940824169875a0124028878f027605d43dd823d057a086a05ac37b06fa0a4c0b480b500a9051e1be837b033a0522002c005028d006e002801a858f00142f24135800a04d2160c005061d) (q (ReplayFast.packedGroup 6 0xf8c2838a7703161a7c37c84cb0011097e22e8820848f000c3f8856b06f9052e04a87488117052c09188c5052a282c53e808a82970df40a5829504720ba20a5c8c50202282c0a5830703e2022e04580bb055d084e24586f30d1e170434e854b079a10aa074c7bf0107020c00187b10426048c060877d09de1ecc388827f04be1d0c2bc851100a205a4197839714d6113423384550ec21a4433486cb0dee04041db84090826003c242842d01d20022109c2470006020c20787c11146122c060877d072e23240298129089a084c5b14247801a020a118c9cb016a2e5a041c29905821f0416485850936020c12387ac8107000c16087c10592228c11887b7017a15dc5b185810b06122c14c87430f661c4407589df0d321a4434785d7109e1a94210839b06b6020c1c242c984621edc05e848b05321d0c3d9871105921eb407589df0d321a44347887b0bae213c35286f90b82020c14783690a5e0d5c1c684228593000c5c582c184621edc35880bc85331edc21b823084cf1444241425f84ce097a13fc13504fd099e13384e90f820e5c14c844d049e06b42108aaf143a1a2443c8ba110a6135c02980c103ae1df214cc2670f82254434480c110a61df41858a1900a505a61cb842102d21c4a13fc2e904fe048c12f427f84620ba400682678006228a12fc0030f6108c608c87b682f71eb445a823106020bfc069817b0da21dfc46280531192097c3e5423185fa156c03e88930faa16d4118425f800e1f5212bc1b3045f03e41be410d821a1de20cac2e30161054e0ba80b2804f009c3ea40578aae015c2d289110a51036e0ca837c8153083c4d0409d95c2039a03cc0a9158901ce16c86d680370de401c801b04ce036c0168a6e80a7095c02987ab00e602743cc407380a61eac12b87a90aca054c039898b0936272c06f8b4c80e7014c3d580730f5215e412b8907062a0b743d4807901fa054c17f89070062159402987ab0ebe035c19e80bf1396126a0a9c0530f5614ac12b407380e6014c1a487aa81ff15e4197407380a61eac039877b04ae0f0407f81530f3103fe3d4879714060b9c07f415380a61eac12b809d856201e2029c2c90b2a054c3d4822f043e027402987970b2a054c12b82310aa2163c1dc879b06c21e62118c5a5076a169a04ec07904ae014c3cb82310ef6027419242318272231c5b78af4813b1ea410382c10f51014e2ca81530f52014c5348231013a2d1c3bd405380a61d7c12f859502a6070212fc07904ae2cfc3bd405380f2095c0c0859502a62c540b985ff066e1aa402982da84af1ea4164812300e61dec03c80490f4201441038393168e1e5c5a183b90f3108ce09182e88463080c3d0422f81821dea0efc08512a1060e09180c081ff1e5c3af822f120d01e63d4807901fe01e40a987a90e82003400387a080f301e40ef87a903061d04001879d0f32173c0a083610f3505060f780f707de0eca03cc1df0f52060c2ca8741028215942b88921086e1e841c9840f0006122c3ce8129089a117c0f7875f0b4e0b542ad858b0b1a01e429441df8e821ea409a818300061e740d7c2070275060e3a087a9030604d417441838f561d043d4800d061e1e820a9c27f0f5505063d481410f4210dc18b41418f5205d40a0809d001a1eaa0a0c7a9026a15d407fc1230591027613f807381821ea2024c0bd0655008e19d86ab0dca1bc437586370d6e008a013c1410f2606bc0138049103d009e01387a9036e126c00c82111176198c19488d104ae1efc16580df066a0e940f080ff05f101260d78793004e1ea40db849b00921efc0c18a311421012616781e1066a28e2013c211057a0ca43f181ed0466009c14083290fc60af410881ed0466009c01482310032198c3df88d11176207c0db849b0eb2012441e83b1127e142413c8505013a002c37583ef0d0e054c24c884080930ca43f182bd042207b411980270092234406f855d003219dc11888bb103e139c0db852106f209e40b8825f053201cc1cb83a503bd08c615e8019031308440c48310835f1e4c01c8140818b0b74062419b80b62df20c3c1ad049e004a09dc5b50ae101860918570807308440cd8039030e08cc02d806101471f8c0b74039833600e40308231031205ba01cc039035e066c1bc40398336084400c816f0aba0c842968379007205d40db813b036606943bb881f09361614245845f081e227a044c0a3011103b6076842c879f02ac0c884a0879b1bcc1e683a70b82197c2c0835a879b16b436b84ff074e197414643cb93be11743ad419585760a42055c0ab094102460488191072902ae055849e820b040c0ca810487931eb41e3c2fd0ec50efe28e83be878b048c1bd43c188ba076c5df8144877f07845a7412589ee037605e857480470cec2bc851503ae0a9c2758af9178a143c553822109ae2c3c050836300460d9454780dd024211642d7844082430484092838e87770dec1be81a104cd0ed648883b38a520f6415b43b1879a0f6429243af834206d402a433f849e06b419f4195814606521d5c5b50aa206b44fe83a3826a15c21d0c2cf15ed050600187fa812302440a04085812202121cfc09107610a8604882a0871f024442641b1812206c21b5c09106d506460488190871b024451940dd812203721c4c0910b8d06560488194870b024455540e1812203821bac091112d) (ReplayFast.packedGroup 6 0x165409e810d01761d741b780990196048a086c10d01761d741b789c9040e15e42888595027a0a744e580b515ce048a030c13500c104f605d875d0ef214e41b7410d8e7a03c43b687630562000c3b3810782460122078c0bb168e1d7205dc08d0176060a076c2bd078902ee08680bb019700343b640bb8176081c155876312ba0ac439e40bb89ee06343bc408d80061d9a01bc08d120626ac01b409f89d21e22043c29d010e085c1484099869a051a03ec489051e0daa020c13d10a1008611c85a6802f1b64008c041044e004406980cb04c2010407880110196089c03e8a9901a6276c3604011804201f400880f1002e1d3c1038099001a1d6a00bc011002d01f6008807d002f080c00b407d840e03c407e801112da15c2010c00301e2052c02082ed020d004607880110006008404f807d146e041a04fc5b500220bc404f87d706920f2204fc5b5044e010407882dd0aca280c0f886b112d61b72010c02101e20a54358875a80fb000c3e2402181fa00842da809e8043004402080cb00fa1f5c0108a0280fb010406980cb01e2089c14b4011808203c4008807d09360abc4578227039607c454c8003029616d405d88b5057502ee380874b0eb61cfc123857909d6144400681450b2e1a5c37586b703ba2a9c24580ec80fb004403e809f8006052a03ec07d0022010407885b5044e2a6404f88b50b0a1b740b386c0813f01041138a9901e21d6c04f873c80fb004402080f101aa034c39e8295013e1d6a008c01100fa07c4457832e802303c415880f10006010406689f10022010407885b513de067a045c7f10b6a208203ec0fd008203c406b822705da16d415886dc808303c417e8307060207c42ae855505c60e2c05882710dba01f400686a30082046203ec30703e20c0417182fd04e21b7403e80bb0db603c404582290d81022e0ec827101160c1c13b8275029206640aa427786f60762138c1d906020c1c2ad85b50b4a09dc1bd40bb83b20bf418381f106020b8c05d855b01e20aec2da82710b4a069413b838085771b7414bc00d04c3001c35141d980060bf418381f103b1091e5b0875a833b12dc182418780061fc43fe86cf0a22255c50586bb033a1d9a078c0f104c20ba2078c227017a061c2aa82ff060200c412386a301e2282c41083490ed9091e0c3855506220c020c3c2bb067e0c44130856f057602f419f8247044e20841d980f10d460ca412781ad001503c61308297076604d4505818701e10cbe1b0849a848f15e405e829706220d143b68101048d0aee1978261057615c445085510fae169c48883b3049e293a15dc0bd05761f2c1888301060e07c403e432f852e0bc42bc82bb068a0f2215dc2bb052f098400182970ffa15e41e687c5146e0cba1e6c261000601243f88311067f0d84521431184c2000c188829705da1ff419f87668767162c1d940f1865225242d380d705920b64078433f88d605a2188c26106fa09841d782b906f50aee13082dd0aca0df415d8310852f1ba419f858b05b20a5a130c0010246000c3fe857904c2126c3c382ed065f1444197876684c3000c09180010ffa0d843e28a3715be1d9a0ecc89b0d9d014e0ec80528117022c029419b8336014a0a0c2610281015e1308056812709840494147828e014a1e5c89300a50ee64eb805282db05b402943b584c20ee20d5c1ab00a50c36186805287672e840294005800a014a061c0c300a50ec6130885a847708ec029409b8136014a01bc03700a50eae28d8052811b023402943939736014a1bbc84500a50cae1308aac86531a0402943258f92014a0a4c14900a5021e04380528643273c02943159216014a17ec8eb00a50bce46c805285cf22cc02941f984c207e203bc07700a50946128805284e709cc029424d849a014a13ac27500a509be137805285730ae4029427784ee014a16cc52100a50b56130852880f701ec02942bd857a014a0fac26103e90b1613082c484fb09f4029407f80fe014a164c52300a507ce13081f284f709ec02942818502014a0f6c1ed00a507960f2805283d307a402941f183e2014a0f5c1eb00a50b060268ab28577085c1d742b78b1a2eca157c9e700a5036e06d837a84f309e4029411b823602fc08e416182c216d43ac41618eb2026615b874f0532169c0d7809911c605845d089170e7d02660d78099055d0ade101856e8533154414c42718b4e244415b4099915e050407b81ef03e2148c1388099056d0abe3a3827f06c21d1214cc27f0e8a163c1b0874684ff06bc3ac829504fe04ec532820312d90a562da827e850f0a9c4fc41af8eb206bc13fc0030e9106be000827f035e014c4a489130b4d06be13f81af017a1d3c00085a70ab60cc43a182ff039603ea13fc1af017a1d3c1cb8001089a09fc1d5842117421a2402988530616030439f427f849e06b42694227918a014a104c547050e14fa0ecc185105a0a2c046826b03ce0bcc36741c191c61cf2076cb8501da089a099c24f035a27aa00ac0150016004c1c54113846e04ca012c29f06f5006e410840f0752044c245801b0fae13a41cb812914d6117c3bc86910cd210b41e583b701be0694502890e80370aac1088565041202e40e0827f004a0af41bb82c30576020c55288d10dea006c22681d884ff15940ba81888013122c07589df059a02144ac8369166e1a5443d82f7084a)))) (q (q (ReplayFast.packedGroup 6 0x23dc3a487c5128e023c05f8049020a017c0f281ed0d9d017e085816d020a02f427b857309ee154405a823d00be1b3a05fc31b00021ec438e80bf010a108c1a4844d05b61ff205fc0010f620acc13287fc811f00043d881e1003a0a4c3fe4049800e1d2400087b10e3a02f447b87c5010a108c2268425072213dc024830d011e02fc1e183bd00be069c10e820b0d9e018422580c3143502fe07583f10d3202761b383690bae03ea047c55f0ab20c9a02bc0070e910006008814d0002280c0b5803103ea1b3c05f80c48003015c0e5814b040e004428a8001018215bc3c182030656050a000c14d00ae00c40e587c5013a0c5c463814f011e02f40008186811f27bc0a5405782961f140a6805701820c5c46382ff029e0b7c3ec808f0fe227bc05e408f872e036458280010ff9015e0a5814d00221e0c19582590a2a0d043f88203013a012409c814d040e004404780e500ae1ff204ec14b0f060044195851506821fc410184eb0f8a081c3f68139011e12dc11b8a57029e054435e87fd0bae18a400081cd03020d9c04e41518022081c3c18203011e08dc1a4814e811f065c04781fd0a5a072449e80ca81cb28245678621029e072411b80e4829b0c1c0a58907040e00440e5814d0f060cac180855d0a2a0d043f88203053604e60a58011065614543e2815107e2032c34a852d027105463e286c90d1e0fc20a7c0d5019a1b3a0a6c30105c623820a1c3410fe104e627582070ba6214c51089e504a9035e09c80d6810304e40404051829a01420a0c15100a104d60a180508263079c028412f84d60142096c19900a101de03b805080f701ec028407580ea0142067c0cf00a1035606a8050825306a4028411d834a0142066c0cd00a10346068805080ff01fc028411b88f6014208cc13100a1042e0968050820b04bc028410188620bd207dc9910209034e1a882ac80df0d2c03740cb89d60a1a05cc34d077d02d617583b8814f0044053409580220eaa049c5a314ba06b4177403d85ba198c05a8312807700ec01e898f0e29024624e838d0a8a13f42a3403788ba1134235803700a1021e0aa8050802f0f2c45a8227002d01860a7805080a711cc028402d83e20c74014802d05ce0af44a08278806f061401b404f8c6e1a6201fc793007e0044027849b0b0a021c17082ff0396014c3ca833b00c1014e04382e105fe072c008820700a625c2043c0070e7e021c3ca8091012a072c2da804f00220ec40fa8031005e081c18089710ab60c642d380d91422113402886bb01261ab40b88964812b072c00881f501f600c43c48301017a2cc2048ca030efe013c1974087809e126c0438a031505021e008804f09360cec2c281cb00c313543c481190a5602f2027c0110f0e22bc01881f5115e072c0df829d0efe013c00882070ade014e07d8318809f001c39f85b502460ac43ca4043800e1cfa01fc0030f0500760008048800f000c003801d056616d404a8082803b001c0218207000603f400e8083018200440a5803f0ae2126c027836102f5013e48382dd1406034c08581c303e900760038043003a051c02785cf0281013e0038043003a013c0a381db09360cd41678166809f010c103897101820c642078397091604a4226845f03de014424d818b07260adc4a482c90c390076103801d0ae1010e1038135000215c201fc0fd0022052c2218140800f00fc00385110af218f437786ad0dd61a1c37286f30d1e117400180fd14ce010c2458969051e0f3a003c03f000e000c0ea87fc800f00fc00380030ffa006c15e8175033610dc03289a10356083c06586dc800f001c3ca88130e7200fc08d80831042013c02d87d6809f00fc39c88130f2a2084535866909d60e5c37b86cb0d4e000c3fe840f076e013c00180fd010e126c1b1836500a5016e535866909d60e5c20783b7009e1a9c02d85310a5e01841ab838d066501860b2815b0729016e53586f70d96076c1298b1b0d3a142c28983690541014e2458090807f000c09a81d900c202e42bc81350236020c0018053007e0dbc3c140538a720614029828b019e17a4226811d0fe2016c1cb86b90f0502e6114811b010604d400180b9060600fc3c140b98a2a07841a686ab0dd61adc14486f10c8a081c2bc84d5024615d4101817506321c9405c8100845304d400181d984661ff208dc00301fa052c08d8061840e018208dc0fd0006052c008811b03ab001c41088c9031b006c3ca411b802214ac19d83510236126a0c5c2cf03c20cd40b3cadb028b173c028411b88860142086c2bd070104063c488690f9503c60c580a50211032e148811a807f04d418b400f807e003a037c2a703aa01ba05dc10100a1024e2b0809306f1026624d81db065901460288776811b161c3974051811a081c2b782030eda139c05d875d00061d9c04c808300220a9c0eb88c907461cf41da8051116e1d8a04cc207011a15bc10180f10ed9023604c87790b6a023204cc08d01321cf4003876d01960034091409981761d7404c80830022075c086876d023202f422e813d828a21944c4410d819602ec3ae8099010600440eb84eb054e2884310862304b61b341a3826702461d9a065c20701761d7404c808300220a9c2b782030eda032c39e8051021a203205cc231004602e2086c0bb0eba026404180110c421ad418540cb801a0e8a04cc10d000e) (q (ReplayFast.packedGroup 6 0x12441b380888057000c0008045020e1cd440780030002011405d803500be018c10f8023093600ac01783c70032057c4e58215042e0de40dc82c5015e031c028402f80060004022805f00c6087c01a880f0e6a008c015875909d6075c05d83ad0a2a0134298852f00960c1c038802e809703ac39a880f0af206e40dd804b00e31b9437886eb0d1e18a434389df05820d4a017c0eb0046075c10f85790a2a165c2268087005e07d40dd804d0a6214bc025404d81d601c2025c2a7158e165c22a835b06b2197c2f18631074e092c21782a30d3201340258637156101c6065809d0da9018e021805f8e6a203c01a85790a2a03a40f0834d0c0a1bc437586ed0c8a18dc35b869f00be0a9c27581dd154e143c08880cb0046233413182210a620284038824b0c56177a02fc0e903c216540cb404f82b203a2022c515161200d60018001006a041c0018001006a02ec41e80f9026a05442d381c7080a069c007c3f3001d00d60018001006a018c0038045007e01d40278203040e25c439c881300be0f1c483816b033d01d63ad820702c1011627b88c7008a000c00085b512e602c2031c003000200d40278043043e00ac3ac8063078e241c0b581b880c71cd4407805f8a2a122c08780eb06ce0da434886950ba20d5c34f82a7166e0244503404f89d600fc4638043018216d4022c19f16ce050c1804043807e231c0664035808600d407481e10a2a011402788f907060e6c03382f70a9a0dcc35e86bb0d6e175c43286cd02fe288c4c88a77151e032a027c0e9006a010c022806303c2081c101804e808b078428a8309130a017c31d86430c820e0c323860310ca214c34f803b0089018e07481e10a2a203c39a883d00ba0a9c47c839d0736018c03382fb05ee23ec09b82cb0a9a0b442c7832706e6047c35986b715121b3452d838e80cf078428a86430c8221942e988530d3e29dc1128aa701960dc420f406391f20e741668987136e18ec3218641040207fc323860310ca214c064817901cd01760748735101e078428a80270326190c320860310ca214c34f804594ee03c41b88384808703a401a8043040e13ac27381e1008a013e02e848b009d01760598794809f081c0a981390fae0bdc108863b13a62342022c0e9006a0784033404389d603a401cc80f0e6a0024013403581d20eb401c8045008600d43ac875b040e09fc0328744806b000c0008039075a011402182a703e603a40f08515000e047441e848b00ca1f54067805d022a037c079842d0d221ad402784d7026e0e44172801f02de01d401a404f823a045406f842d0d3218dc027858f063e063a02ec00700ba018a027c11d022a053c06f8069085a013c13440cf82d6062a032c48b054e0b340f08987136e18ec321864104021a3c35685d3041a03ba022c4eb0087010c3c9403981d2035407483ad043e000c00088bb03c200e4003811d00ca20f401382cd0916011417c80cf026d03563ac875b040e054a067c58f019e045406f8805085a28d403040cf8006000408e8673019e062c0fc82eb05860532022c48b101e000c000811d0c76190c34786ad170a10b435083a501be084c08a852d008a062a068c35d071e182409580e2819b06e444d81c4814707f407a406380c6028a064ca2311e629dc1b680c9125e29e2016c011007e07ac1bb88af005a2ba2042c75b0e7202143eb402b823a03441808787060e0b840fa802b005e04540438051088e24fa058c9110b4a0b5446380b106022d9c0ca40b1819a0354058419781d2009c499883c832703a44c280268317033c29d4165859205920a0c5a50326169a007c135010e003c0a0418794ba244416a418592220bba0bdc34314ea152452f416d8a22086a0b3c011002e1d620b2c2d90c39024e111809282c706bc3ad4101954e0402000c0010ff5027e275809e824b048c092415d81760df20aac119028209cc1914085810a108a0a8c1350b55053e08e8087022a0144029893e829b0c9c085805482970df4096814906f504ee1bd837d05720eba010c0110b6a001c1dd837d01ae15542ad80210275020613e827b005e02020a1c2e3141d02de274881e80b3016420d80b6815302a41484139859e0b343f581b70fad04de24d833501d1035e17f8301076200c406b40fb967e1f52072c1e112a60d2c47640c5823207ea061c11b0b55026e0f7800080af093c0e3404983b6247438d4033820a026a000c05700661e0c00087b103b6030c28887fd056608ac3ec82cf05ee190c43285150092108a061c0010f6200cc3c18b470fe2076c27587ed0e3a030c3fe82b3018a0dcc26b8a79154e00742a6839d07360bdc31d86430c821a3c30188650d3e04045118423144a125c10440c58d7a1aec322886505ee0b3c3ec8219038d030e019878300021ec41e08b4703b613ac3f6871d11f20e741cd80bf130e0bdc3e282cb0a9a0b443a6856506e619fc35986bd0d6e1a3c2eb82d70d9a105c1048389026e040c0ae842c817f2d1c0ed84eb0c76190c320868f10ca214c0b1837306e206f40d8408f81920da407d405f83c223d44c2403380be00cc3f880010f621c740ef805680bf1f142b280330fe20e5c00087b10752254434481750422214c0598197033a1ff2024c44d0dd100ce02484f700021ec43f6871d00be1ff4019874900121f142b280b280bf1ac4024c0bd000e) (ReplayFast.packedGroup 6 0x2ec18480350246043400d8b47130e18ec347801d1042021405e844d145609b200ec123026a054400e85a70b1a088a00dc01b0f2900d60068003000200a441e802f81f204d451340298006000400680350052131c07f4029800600040068029005e00c401ac123027500c641e87d501f2163c011818f075e0dfc190826f02660d3a017c163001a000c000802d005200bc5a382f1061200ac091820709d600c404d858f01ee007412782d9012500c618489870c76191c01d864110a6190c30181db1026021422b837102fa0e12017c00300020034017803101da1e540b2824f013500c60068003000220f411d80f900ad00be0018001001a00bc07680f70f2900be0018001107a03e452e4029893600a40178031073203a2018c49b005e0cf42c28b83001a0044263802f893600a42c28003000200340b1802d03b6026419b82cf0c76190c320864b150a180c2ea886510a600bc275804909a22a9c1cd839d0972108c19b845706be264431781210492045a017c00d000600040168b47066e0bc410f8509005e03e41a782c7089a093c1be8003000200340b881a1075e06d409f8149010201a412682510502002c0fb402f8006000441e882102461a2c06e402d81d20044015c83d01f20ecc0998a26805300a4235802b11ca03a2015c00d00220d840134029800600040068029066e218c3218865005a0034001802b000100b63ca883d024a2544410402b81f204ea014c0e9002220f407c83b3005900961b3808f014a01e408440238b1e0c52010c1d303c6170c1c7839f0a5e296c29f80ad0709007e2c880b4801f03e40864009801e000c000800d00121e4c3ca873f0b6a2c7c00dc3b3028216340b280c30c39002600d800d0022003c07480030002081c0a9875b10261ce415e8009040e054c0ba81890fad006e007880f0e6a009c3ac801f01b2006a00fc0030002003440f88bb003e03a418e88c7005a0ddc17980290329007e00780390eb1006e021800901d1003e00d8007001e000c000800d057a165415f837a801f00340018001001e1e4c3ca85b5028d003e00789db0006000400682bd023a0de2007c00f0037001c3c9400f8006003c015881e801f00340018001057a22ec0548378801b145400180010046006c0eb84eb001e0034091817b02b90036007800d0036003c2ca81d7003e097c09e400f803619440118025003e006c10f802f01d2001c01088210f960ad4007402f80362d1c0108023004a006c153801f0a2a208439287ff0f96003c2b2800704fe011c31d8643171e219424d858901c1008600180010046009400d82a703ae007c28a802f000e058c1a088210042003a017c0e9003600bc42a830a805f009400d801f10421c94025800e804b008c01780030002009400d801f1192081c045803d0f9500be00d88c9003603a401284eb03ae008c00f8003000220843ff808b00ce0bec17b81370596163c01880f6804b000c0008023004a03a400d801f1192208404583610936163c07b82df0061009600d88c9003613ac032401b8046000c0008025007e060c28a8b090046009401f80030002060c012803f0046000c000801f018216d400d402b81160302012c02501d2078400f804f005613a405c402b81d21e243e581b70dc2126a012c0030002008c07480250246073c00180010046007c198802a804b0094020402b8b6a00ba012c023000600042da801f01d200ac28a8035081e081435b86cd004a151a007c0230006000409180bb026a05440f785a70b16003c16a40418006000400f818d004500d6011801f0006022c017c0c10f1100ae274809f040e054c410400f92ce003a011c01f103e02dc39a880f0006000428a802b0af2003401780e9006a087c0eb82a70616008c27d84d50d6e126c1a886eb0d9a02ec56385970222032c52d844d08aa104c2968a8f06b6055c1c287d502be097410b8379037201540578086806b007c40f802b0af2034c015801f103e15e4017804301d100be0f0834d09a900ae41e802b054e007c40f88c903ae000c000851504ae0d043ac402b907a000c0008793006a007c40f802b05e2010c06c81a28057007c40f840f004e02dc00180010a2a03a402e8205059a1d6435b80e5023a1b342a3829f06f1007e00f80030002041c358801f00060004083801f0056000c0008203040e001c4b88b1f0eb5007e015801f0af20d0a00fc003000220f4020802f01f2007c24d858f05be2974018c9d5030d00be020802f043e00ac00f849b05be00c43ea890701ae05ac53040318082007c24d82df107a163c017802b101e00c43ac88af0f0e0f44530403188be060450385fd0c42288c0818ae106aa072200fc02f0082087c1b087d51406241c1d88031003d010601580e9069600bc15381d7107a1cd428a80410c66098c11f804b0faa0114015880f0e6a14540eb834b054e0104319826900da098c035806f0b0a0cb4120824504861914090836506ea115c24785f4809714540eb834b054e0104319826300d613ac4d982cd136e190410081ff10a6143c1b0824b0c5a0e12022c49b0b1e063a020c84b055100be3c9883d0056000c000802f05e2068c58f803581f20eea017c83d01d200d43c9802b0696009c1d68041005e1d62020c003000203e406d403581d200ac1a58027059a078456d402f859a01043ef81730caa))) (q (q (ReplayFast.packedGroup 5 0x29dc53c836c8037163c01180b503f60b9406281050216053419086d9029201dc094805913d50066006801901d2089c0dc8301060e0b8c04a4019801e005c00480fb000b00340b380e90032003c00b800912361d6441e80030002006c00283a10935006e00b800d02ce03a40078009003213b43ea40198eb2000c000811d001e005c004800d02ce246c074883d00321f54002849b059e006c3108379001a0a7c0a480a308c1006e42382f6803300343ac80030002047400b883d00321134197858f016a062c00e4019940e003c39a80030d4e006425080ab02b60d9c0c840198916003a00bc6b1001f003c0038018801f003400c801701d2000c00081b3001e006c48d801f004220f401b8030804303e409a815102aa08ea00fc00d0032005c00d80e907320034001802b0001006e0068019000600040d983250f25003e0068019002e126c007891b01d2006c41e83390459006e0068003000200bc0068019002e126c00780e9000600040d9822f073220f2007c00d0032005c0748003000206cc3c9800f107a2f2c10d40198006006400081230052057200cc01b00060004014800d0042009c00c8025003e03a448d80318af214442cb86f10dd6191435b82a505ed00960108027001a00640148003000202ec226801d014e246c074801b08ce115418d8735101e15e42ca8bcb09d623e41ce8025005b13ac26886b70d9a1acc37986d705a20b4c1c7852f0bd5009600680190052000c00080bb089a007405380e90eb20084013891b003613ac47c839d0b2a2f2c2338735101e153405f82f68033006c00c85790b2a2f2c4be4019893600843ea801b005200640b680e88033000c000844d05ba02ec00c816b03722e340304021901e1d6400d85950052000c000800d17960cbc00f80e9004213ac4c386430c82180c429869f03ba2a9c0124021801a00a40018001065e007c07482cd0eb2006c2ca8bcb101e00842fd863b0d061b240c98b23046a074c01240218d1e191c01083ad001a00a40018001065e007c07482cd0eb2006c2bc80eb085e1b5c4c783670976049a010c00d00060004014832f003e03a416687590636006c2ca8bcb0e6a203c2bc881f016e0e5c0b488f508aa119c0c98b2300421a0c212402183a600b425c8add00e61adc3668020805b0da4068401f81760b7c053801d026204bc4f58033012a0c1a00ec08700c201fc03d8105023227ac00f86d88037003400180010052058c00d801d0246052a00ec00d00060004016880f004e20f401881db168e03e40a8849b09d6142416782f70c76190c320868f10ca214c32a808d08da040200dc163001a000c000802d0052) (ReplayFast.packedGroup 4 0x26dc32182a10c06258200cc00b09360b940078017001200340028015000600040a585b50e72159418484eb0b06113c53b8a070d1a17f437b82d702fe01f200ac00d00060004002814b0b6a001a005c00f002e0024275800d000a004404181db00322d1c47c83830736006c00582cf05ee18ec32186410c8e180c43288530076004e1b18365144629dc53c83748017000c00085b5001a0ecc10f849b05b6163c07b80b50236014c11180130016005410181130509006e007801700120034002801101062cfc3eb4019801e005c00484eb001a0014008808303b6000c000800700320c6c00d8383070e07445d2401b8036000c0008005000e16d40a287448037003400280110106000c000800700320b3c18d85b50766003c00b8009040e006c2c68299061e007404b805a803b05dc11180c28037169c0298184803316d41d982db028e0702003c005002e001c3ad4005800a006458f800e803300140078017001200340018001107a006400f80fd01d2246c5a3881f0036126c16782f70c86180c511863b06ca219427588f9003a0e6c226844f175a04b40948055050602341b6401f9406241c0f481b8803b003c00b800909d60064002883d0006000400681db168e23e4503881f073617f4511801b09360b3c1b2836305ee190c320886510a6)) (q (ReplayFast.packedGroup 2 0x5c00484eb001a0014008808303b6000c000814b0b6a1ce4409801511f20e6c00582cf05ee190c320860310ca214c009400b801e005400b800909d600340028011010623e41ce839b00060004005814b0b6a204c39c85650612076c24d829d139607f406f8019003612e42c0850b0059006e146874d05ee) (ReplayFast.packedGroup 1 0x3c005845f163a00140018001001a00242b280070b6a051c13f40098006000400280070b6a003400880830016003c00b8009028e13b43a2400b801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267056 : (runProg 6 (evenMask 217) (s2267056,get4 s2267056 0) p2267056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  intro h10 h28 h31 h42 h43 h44 h50 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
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
  have good : Claims4 f s2267056 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4080,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,(R u101 (R u71 Z1988 71) 101),Z3436⟩,⟨(R Z295 u69 69),(R Z1128 u94 94),(R Z2378 u106 106),Z3694⟩,⟨(R (R Z568 u10 10) u44 44),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2722,Z3895⟩,⟨Z771,(R (R Z1658 u92 92) u94 94),(R u63 (R u57 Z3116 57) 63),Z3983⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4112,(R u1 Z41 1),(R u1 Z41 1)⟩,Z973,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3509⟩,⟨(R u7 Z338 7),(R u56 Z1189 56),(R (R Z2458 u44 44) u64 64),Z3746⟩,⟨Z605,Z1472,Z2788,Z3912⟩,⟨Z794,(R (R Z1762 u106 106) u114 114),Z3186,Z4005⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1025,(R Z2299 u41 41),Z3568⟩,⟨(R u65 Z418 65),Z1222,(R u121 Z2532 121),Z3803⟩,⟨Z679,Z1512,(R (R u56 Z2881 56) u64 64),Z3941⟩,⟨(R u65 Z843 65),Z1867,Z3318,Z4032⟩⟩,⟨⟨Z184,Z1076,Z2343,Z3645⟩,⟨Z494,(R u121 Z1270 121),Z2644,Z3866⟩,⟨(R u31 (R u7 Z722 7) 31),(R u63 (R u31 Z1566 31) 63),(R (R u121 Z2945 121) u122 122),Z3962⟩,⟨(R u50 Z882 50),(R u37 Z1907 37),Z3373,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,Z2011,Z3446⟩,⟨(R u71 Z320 71),(R u31 (R u7 Z1143 7) 31),(R u63 Z2385 63),Z3712⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1341,Z2753,Z3899⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u57 Z3124 57),Z3987⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4123 u51 51),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z994 u28 28),(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3515⟩,⟨(R u7 Z342 7),(R u56 Z1197 56),Z2474,Z3760⟩,⟨(R Z620 u5 5),(R (R Z1497 u94 94) u95 95),(R (R Z2802 u114 114) u120 120),Z3918⟩,⟨Z798,(R Z1813 u107 107),(R (R Z3209 u94 94) u122 122),(R Z4014 u60 60)⟩⟩,⟨⟨Z141,(R Z1046 u5 5),(R u101 Z2317 101),Z3578⟩,⟨Z467,(R Z1233 u120 120),(R u50 Z2551 50),Z3826⟩,⟨Z685,Z1516,(R u57 Z2923 57),Z3945⟩,⟨Z859,(R u101 Z1889 101),Z3324,Z4037⟩⟩,⟨⟨Z247,Z1102,(R u42 Z2347 42),Z3653⟩,⟨(R u43 Z500 43),(R u121 Z1277 121),(R u56 (R u50 Z2659 50) 56),Z3875⟩,⟨(R u71 Z736 71),(R u63 (R u31 Z1572 31) 63),Z3083,Z3966⟩,⟨Z895,(R u101 Z1933 101),Z3385,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4098 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z2029,Z3456⟩,⟨(R u71 Z328 71),(R u71 Z1158 71),(R u63 (R u43 Z2401 43) 63),Z3718⟩,⟨Z583,(R (R Z1389 u92 92) u95 95),(R u56 (R u50 Z2764 50) 56),Z3903⟩,⟨Z779,Z1712,(R u121 Z3149 121),(R Z3994 u51 51)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4129,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1012,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3525⟩,⟨(R u71 Z365 71),(R u56 Z1201 56),Z2484,Z3764⟩,⟨Z635,Z1503,(R u63 (R u56 Z2815 56) 63),(R Z3929 u51 51)⟩,⟨Z802,Z1822,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4019⟩⟩,⟨⟨Z161,Z1053,Z2332,Z3610⟩,⟨Z478,(R u57 Z1244 57),(R (R u50 Z2563 50) u58 58),Z3830⟩,⟨(R Z702 u94 94),Z1520,(R u121 Z2935 121),Z3949⟩,⟨(R u50 Z868 50),(R u101 Z1895 101),Z3333,Z4043⟩⟩,⟨⟨(R Z269 u5 5),Z1109,Z2359,Z3661⟩,⟨Z514,Z1288,Z2681,Z3879⟩,⟨Z758,(R u31 Z1609 31),(R (R Z3101 u92 92) u122 122),Z3970⟩,⟨Z907,(R u101 Z1940 101),Z3401,Z4067⟩⟩⟩,⟨⟨⟨⟨Z35,Z4104,Z35,Z35⟩,Z964,Z2048,Z3501⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1171 71),Z2439,Z3724⟩,⟨(R Z596 u92 92),(R Z1393 u95 95),(R u56 Z2768 56),Z3907⟩,⟨Z787,(R u50 Z1728 50),(R (R Z3180 u58 58) u64 64),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4159 u51 51) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1020 u92 92),(R (R Z2270 u106 106) u107 107),Z3545⟩,⟨(R u1 Z398 1),Z1210,(R u57 (R u50 Z2493 50) 57),Z3780⟩,⟨Z652,Z1507,(R u56 Z2863 56),Z3935⟩,⟨Z809,Z1852,Z3309,Z4024⟩⟩,⟨⟨Z180,Z1064,Z2339,Z3616⟩,⟨(R Z489 u106 106),(R u57 Z1251 57),Z2624,Z3835⟩,⟨(R u7 Z710 7),(R u63 (R u31 Z1562 31) 63),(R u121 Z2940 121),(R Z3957 u60 60)⟩,⟨Z878,(R u101 Z1901 101),Z3351,Z4050⟩⟩,⟨⟨Z288,(R Z1123 u94 94),Z2371,Z3668⟩,⟨(R Z541 u107 107),(R (R Z1313 u10 10) u58 58),(R (R Z2696 u114 114) u120 120),Z3883⟩,⟨Z765,(R (R (R Z1653 u92 92) u94 94) u95 95),(R u63 (R u57 Z3106 57) 63),Z3978⟩,⟨(R Z915 u114 114),(R u37 (R u7 Z1962 7) 37),Z3425,(R Z4074 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4082,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z940 u51 51),(R u101 (R u71 Z1997 71) 101),Z3437⟩,⟨(R u7 Z306 7),Z1129,(R Z2381 u106 106),Z3707⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z1338 u92 92) u122 122),(R u101 Z2729 101),Z3896⟩,⟨Z772,(R u37 (R u1 Z1666 1) 37),(R u63 (R u57 Z3117 57) 63),Z3984⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4118,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z991 u28 28),(R (R (R u42 (R (R Z2140 u10 10) u41 41) 42) u44 44) u58 58),Z3510⟩,⟨(R u7 Z339 7),Z1193,(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z606,(R (R Z1494 u94 94) u95 95),Z2799,Z3914⟩,⟨Z795,(R (R Z1763 u106 106) u114 114),(R Z3205 u122 122),Z4007⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1028,(R u101 Z2307 101),Z3569⟩,⟨(R u65 Z421 65),Z1225,(R u50 Z2545 50),Z3806⟩,⟨Z680,Z1513,(R (R u56 Z2883 56) u64 64),Z3942⟩,⟨(R u65 Z847 65),Z1868,Z3319,Z4034⟩⟩,⟨⟨Z185,Z1098,Z2344,Z3649⟩,⟨Z496,(R u121 Z1271 121),Z2645,Z3868⟩,⟨(R u7 Z723 7),(R u63 (R u31 Z1568 31) 63),(R u121 Z3027 121),Z3963⟩,⟨(R u50 Z884 50),(R u37 Z1910 37),Z3380,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4093 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,(R u56 Z2023 56),Z3449⟩,⟨(R u71 Z321 71),(R u31 (R u7 Z1146 7) 31),(R u63 (R u43 Z2388 43) 63),Z3713⟩,⟨Z576,(R u31 Z1358 31),(R u56 (R u50 Z2754 50) 56),Z3900⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R u121 Z3136 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4126 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z995 u28 28),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3517⟩,⟨(R u7 Z343 7),(R u56 Z1198 56),Z2481,Z3761⟩,⟨(R Z623 u5 5),(R Z1498 u94 94),(R (R Z2805 u114 114) u120 120),Z3920⟩,⟨Z799,(R Z1817 u107 107),(R (R Z3210 u94 94) u122 122),Z4015⟩⟩,⟨⟨Z155,(R Z1049 u5 5),Z2325,Z3589⟩,⟨Z469,Z1235,(R u50 Z2557 50),Z3827⟩,⟨Z691,Z1517,(R u57 Z2925 57),Z3946⟩,⟨Z864,(R u101 Z1890 101),Z3327,Z4038⟩⟩,⟨⟨Z261,Z1103,(R u42 Z2348 42),Z3654⟩,⟨(R u43 Z503 43),(R u121 Z1279 121),(R u56 (R u50 Z2660 50) 56),Z3876⟩,⟨(R u71 Z740 71),(R u31 Z1574 31),Z3095,Z3967⟩,⟨Z901,(R u101 Z1934 101),Z3386,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,(R u56 Z2030 56),Z3458⟩,⟨(R u71 Z330 71),(R u71 Z1161 71),(R (R Z2434 u107 107) u127 127),Z3719⟩,⟨Z585,(R (R Z1390 u92 92) u95 95),(R u56 (R u50 Z2765 50) 56),Z3904⟩,⟨Z780,(R u42 Z1723 42),(R u121 Z3150 121),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4148 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1017 u92 92),Z2266,Z3530⟩,⟨(R u71 Z366 71),(R u56 Z1202 56),Z2485,Z3775⟩,⟨Z644,Z1504,(R (R Z2853 u120 120) u127 127),(R Z3930 u51 51)⟩,⟨Z803,(R Z1839 u44 44),Z3302,Z4020⟩⟩,⟨⟨Z163,Z1054,Z2333,Z3613⟩,⟨Z480,(R u57 Z1245 57),(R (R u50 Z2565 50) u58 58),Z3831⟩,⟨(R Z703 u94 94),Z1524,(R u121 Z2936 121),Z3950⟩,⟨(R u50 Z873 50),(R u101 Z1896 101),Z3335,(R Z4045 u51 51)⟩⟩,⟨⟨(R Z270 u5 5),Z1112,Z2365,Z3663⟩,⟨Z522,(R (R Z1310 u28 28) u58 58),Z2682,Z3880⟩,⟨Z761,(R u31 Z1614 31),(R (R Z3102 u92 92) u122 122),Z3973⟩,⟨(R Z912 u114 114),(R u101 Z1941 101),Z3403,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4107,(R u1 Z36 1),(R u1 Z36 1)⟩,Z966,Z2050,Z3505⟩,⟨Z334,(R u71 Z1174 71),Z2444,Z3733⟩,⟨(R Z597 u92 92),Z1447,(R u56 Z2769 56),Z3908⟩,⟨Z788,(R u50 (R u42 Z1729 42) 50),(R (R Z3181 u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4160 u51 51),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1021 u92 92),(R (R Z2271 u106 106) u107 107),Z3563⟩,⟨(R u1 Z401 1),Z1213,(R u57 (R u50 Z2497 50) 57),Z3782⟩,⟨(R Z673 u10 10),Z1509,(R u56 Z2869 56),Z3936⟩,⟨Z811,Z1853,(R (R Z3311 u120 120) u127 127),Z4027⟩⟩,⟨⟨Z181,Z1067,(R u42 Z2340 42),Z3619⟩,⟨(R Z490 u106 106),(R u57 Z1254 57),Z2641,Z3841⟩,⟨(R u31 (R u7 Z713 7) 31),(R u63 (R u31 Z1563 31) 63),(R u121 Z2941 121),Z3958⟩,⟨(R u50 Z879 50),(R u101 (R Z1904 u69 69) 101),Z3352,Z4051⟩⟩,⟨⟨Z290,(R Z1124 u94 94),Z2375,Z3670⟩,⟨(R Z545 u107 107),(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R Z2699 u114 114) u120 120),Z3884⟩,⟨Z768,(R (R (R Z1654 u92 92) u94 94) u95 95),(R u57 Z3110 57),Z3980⟩,⟨(R Z916 u114 114),(R u37 (R u7 Z1971 7) 37),Z3432,(R Z4076 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z943 u51 51),(R u101 (R u71 Z1999 71) 101),Z3439⟩,⟨(R u7 (R Z317 u5 5) 7),(R u31 (R u7 Z1137 7) 31),Z2382,Z3708⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z1339 u94 94) u122 122),(R u101 Z2736 101),Z3897⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),(R u63 (R u57 Z3118 57) 63),Z3985⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4119,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z992 u28 28),(R (R (R u42 (R (R Z2141 u10 10) u41 41) 42) u44 44) u58 58),Z3512⟩,⟨(R u7 Z340 7),Z1194,(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨Z609,(R (R Z1495 u94 94) u95 95),(R (R Z2800 u114 114) u120 120),Z3915⟩,⟨Z796,Z1765,(R (R Z3206 u94 94) u122 122),Z4010⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1032,(R u101 Z2310 101),Z3570⟩,⟨(R u65 Z422 65),(R Z1231 u120 120),(R u50 Z2547 50),Z3809⟩,⟨Z682,Z1514,(R (R u56 Z2884 56) u64 64),Z3943⟩,⟨(R u65 Z849 65),Z1870,Z3321,Z4035⟩⟩,⟨⟨Z187,Z1099,Z2345,Z3651⟩,⟨(R u43 Z497 43),(R u121 Z1274 121),Z2646,Z3873⟩,⟨(R u31 (R u7 Z725 7) 31),(R u63 (R u31 Z1569 31) 63),(R u121 Z3029 121),Z3964⟩,⟨Z891,(R u37 Z1911 37),Z3382,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4094 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u56 Z2025 56),Z3452⟩,⟨(R u71 Z322 71),(R u7 Z1148 7),(R u63 Z2392 63),Z3715⟩,⟨Z579,(R (R Z1365 u28 28) u59 59),(R u56 Z2755 56),Z3901⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4127 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z996 u28 28),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3519⟩,⟨(R u7 Z344 7),Z1199,Z2482,Z3762⟩,⟨Z628,Z1501,Z2806,Z3925⟩,⟨Z800,Z1818,(R u63 (R u31 Z3226 31) 63),Z4017⟩⟩,⟨⟨Z158,Z1050,Z2329,Z3599⟩,⟨Z472,(R u57 Z1239 57),(R u50 Z2560 50),Z3828⟩,⟨(R Z699 u94 94),Z1518,(R u57 Z2927 57),Z3947⟩,⟨Z865,(R u101 Z1891 101),Z3328,Z4039⟩⟩,⟨⟨Z264,Z1105,Z2353,Z3656⟩,⟨(R u43 Z509 43),(R u121 Z1280 121),(R u50 Z2663 50),Z3877⟩,⟨(R u71 Z742 71),Z1606,(R Z3099 u122 122),Z3968⟩,⟨Z902,(R u101 Z1937 101),Z3388,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4100,(R u65 Z33 65),(R u65 Z33 65)⟩,Z958,(R u56 Z2031 56),Z3469⟩,⟨(R u71 Z331 71),(R u71 Z1165 71),Z2435,Z3721⟩,⟨(R Z593 u92 92),(R Z1391 u92 92),(R u56 (R u50 Z2766 50) 56),Z3905⟩,⟨Z782,(R u50 Z1724 50),Z3158,Z3997⟩⟩,⟨⟨⟨Z87,(R Z4150 u60 60),Z87,Z87⟩,(R Z1018 u92 92),Z2268,Z3531⟩,⟨(R u71 Z368 71),Z1203,Z2486,Z3776⟩,⟨(R Z647 u69 69),Z1505,(R (R Z2856 u120 120) u127 127),(R Z3933 u60 60)⟩,⟨Z804,(R Z1842 u44 44),Z3303,Z4021⟩⟩,⟨⟨Z164,Z1058,(R u42 Z2335 42),Z3614⟩,⟨Z483,(R u57 Z1248 57),(R (R u50 Z2566 50) u58 58),Z3832⟩,⟨(R Z704 u94 94),(R u63 (R u31 Z1557 31) 63),(R u121 Z2938 121),Z3953⟩,⟨Z875,(R u101 Z1898 101),Z3337,(R Z4047 u60 60)⟩⟩,⟨⟨Z284,Z1114,Z2369,Z3665⟩,⟨Z525,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2683,Z3881⟩,⟨Z762,(R (R Z1632 u28 28) u64 64),(R (R Z3104 u92 92) u122 122),(R Z3975 u51 51)⟩,⟨(R Z913 u114 114),Z1957,Z3408,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4109 u51 51),(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R Z2061 u120 120),Z3506⟩,⟨(R u7 Z335 7),(R Z1177 u95 95),Z2450,Z3739⟩,⟨(R Z598 u92 92),(R u31 Z1449 31),(R u50 Z2771 50),Z3909⟩,⟨Z790,(R u50 (R u42 Z1732 42) 50),(R Z3183 u58 58),Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4165 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1022 u92 92),Z2276,Z3564⟩,⟨(R (R Z410 u10 10) u41 41),Z1219,(R u121 Z2525 121),Z3783⟩,⟨(R Z675 u10 10),Z1510,(R u56 Z2875 56),Z3939⟩,⟨(R u1 Z814 1),Z1865,(R (R Z3314 u120 120) u127 127),(R Z4029 u51 51)⟩⟩,⟨⟨Z182,(R Z1072 u69 69),(R u42 Z2341 42),Z3620⟩,⟨(R Z492 u106 106),(R u121 Z1265 121),Z2642,Z3854⟩,⟨(R u7 Z714 7),(R u31 Z1564 31),(R u121 Z2943 121),Z3960⟩,⟨(R u50 Z880 50),Z1905,Z3353,Z4052⟩⟩,⟨⟨Z291,(R Z1126 u94 94),(R Z2376 u106 106),Z3689⟩,⟨Z546,Z1322,(R u37 Z2703 37),Z3885⟩,⟨Z769,(R (R (R Z1655 u92 92) u94 94) u95 95),(R u57 Z3111 57),Z3981⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z3433,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,Z944,(R u101 (R u71 Z2000 71) 101),Z3443⟩,⟨(R u71 Z319 71),(R u7 Z1139 7),(R u43 Z2383 43),Z3710⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2742 101),Z3898⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),(R u57 Z3123 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4122 u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,Z993,(R (R u42 (R (R Z2142 u10 10) u41 41) 42) u58 58),Z3514⟩,⟨(R u7 Z341 7),(R u56 Z1195 56),Z2469,Z3759⟩,⟨Z618,(R (R Z1496 u94 94) u95 95),(R (R Z2801 u114 114) u120 120),Z3916⟩,⟨Z797,(R Z1788 u51 51),(R (R Z3207 u94 94) u122 122),(R Z4012 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1044 u5 5),(R u101 Z2311 101),Z3572⟩,⟨(R u65 Z424 65),(R Z1232 u120 120),(R u50 Z2548 50),Z3823⟩,⟨Z683,Z1515,(R (R u56 Z2885 56) u64 64),Z3944⟩,⟨(R u65 Z856 65),(R u37 (R Z1888 u5 5) 37),Z3322,Z4036⟩⟩,⟨⟨Z188,Z1101,(R u42 Z2346 42),Z3652⟩,⟨Z499,(R u121 Z1276 121),Z2647,Z3874⟩,⟨(R u71 Z733 71),(R u63 (R u31 Z1571 31) 63),(R u121 Z3040 121),Z3965⟩,⟨Z892,(R u37 Z1912 37),Z3384,(R Z4060 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4097 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,(R u56 Z2028 56),Z3454⟩,⟨(R u71 Z327 71),(R u31 (R u7 Z1149 7) 31),(R u63 (R u43 Z2394 43) 63),Z3716⟩,⟨Z581,(R (R Z1388 u92 92) u95 95),(R u50 Z2760 50),Z3902⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1000,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3524⟩,⟨(R u71 Z363 71),(R u56 Z1200 56),Z2483,Z3763⟩,⟨Z631,Z1502,(R u63 (R u56 Z2808 56) 63),Z3926⟩,⟨Z801,Z1819,(R u63 (R u31 Z3231 31) 63),Z4018⟩⟩,⟨⟨Z160,Z1051,(R u42 Z2330 42),Z3602⟩,⟨Z477,(R u57 Z1242 57),(R (R u50 Z2562 50) u58 58),Z3829⟩,⟨(R Z701 u94 94),Z1519,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3948⟩,⟨Z866,(R u101 Z1892 101),Z3331,Z4040⟩⟩,⟨⟨Z267,Z1106,Z2358,Z3658⟩,⟨(R u43 Z512 43),Z1282,(R u56 Z2666 56),Z3878⟩,⟨(R u71 Z746 71),(R u31 Z1608 31),(R (R Z3100 u92 92) u122 122),Z3969⟩,⟨Z904,(R u101 Z1939 101),Z3390,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4103,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,Z2033,Z3500⟩,⟨(R u71 Z332 71),(R u71 Z1167 71),Z2437,Z3722⟩,⟨Z594,(R (R Z1392 u92 92) u95 95),(R u56 Z2767 56),Z3906⟩,⟨Z785,(R u50 (R u42 Z1726 42) 50),(R (R Z3179 u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨Z88,Z4151,Z88,Z88⟩,Z1019,Z2269,Z3534⟩,⟨Z386,Z1209,Z2488,Z3778⟩,⟨(R Z651 u69 69),Z1506,(R u56 Z2862 56),(R Z3934 u60 60)⟩,⟨Z806,(R Z1844 u44 44),Z3306,Z4022⟩⟩,⟨⟨Z178,Z1060,(R u42 Z2336 42),Z3615⟩,⟨(R Z488 u106 106),(R u57 Z1250 57),(R (R u50 Z2567 50) u58 58),Z3833⟩,⟨Z705,(R u63 (R u31 Z1560 31) 63),(R u121 Z2939 121),(R Z3955 u51 51)⟩,⟨(R u50 Z877 50),(R u101 Z1899 101),Z3339,Z4048⟩⟩,⟨⟨Z287,Z1115,Z2370,Z3666⟩,⟨Z531,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2693,Z3882⟩,⟨Z764,Z1652,Z3105,(R Z3977 u60 60)⟩,⟨(R Z914 u114 114),Z1958,Z3410,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4111 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R (R Z2112 u106 106) u107 107),Z3508⟩,⟨(R u7 Z336 7),Z1182,(R (R Z2456 u44 44) u64 64),Z3741⟩,⟨Z599,(R u31 Z1450 31),(R u50 Z2772 50),Z3910⟩,⟨Z791,(R (R Z1759 u106 106) u114 114),(R (R Z3184 u58 58) u64 64),Z4004⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1023,(R u37 Z2278 37),Z3566⟩,⟨(R u65 Z415 65),Z1220,(R u121 Z2529 121),Z3801⟩,⟨(R Z678 u10 10),Z1511,(R (R u56 Z2880 56) u64 64),Z3940⟩,⟨(R u65 Z840 65),Z1866,(R (R Z3315 u120 120) u127 127),(R Z4031 u60 60)⟩⟩,⟨⟨Z183,(R Z1075 u69 69),(R u42 Z2342 42),Z3644⟩,⟨Z493,(R u121 Z1268 121),Z2643,Z3861⟩,⟨(R u31 (R u7 Z719 7) 31),(R u31 Z1565 31),(R u121 Z2944 121),Z3961⟩,⟨Z881,(R u37 Z1906 37),Z3372,Z4053⟩⟩,⟨⟨Z293,(R Z1127 u94 94),(R Z2377 u106 106),Z3691⟩,⟨(R (R Z567 u10 10) u28 28),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u37 Z2712 37),Z3886⟩,⟨Z770,(R (R Z1656 u94 94) u95 95),(R u57 Z3112 57),Z3982⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),Z3434,Z4079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267056 ok2267056)
