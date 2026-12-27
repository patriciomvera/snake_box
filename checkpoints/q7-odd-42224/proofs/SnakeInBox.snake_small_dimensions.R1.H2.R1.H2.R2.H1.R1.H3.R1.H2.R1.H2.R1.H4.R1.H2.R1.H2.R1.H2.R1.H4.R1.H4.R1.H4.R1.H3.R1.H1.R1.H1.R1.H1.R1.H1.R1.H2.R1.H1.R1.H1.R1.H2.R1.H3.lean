import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2472807 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (lf 15369281669) (lf 123709085556881) (lf 140203773452463)) (node (node (lf 3288473609) (lf 131951865233436) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488437388) (lf 16846119067) (lf 208915598884972)) (node (node (lf 7895918115861830975622) (lf 1695808) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 9445746397715736690848) (lf 3293455)) (node (node (lf 12819112095) (lf 138554572243056) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 16040960235) (lf 3260747))) (node (node (node (lf 13221568645) (lf 1597575) (lf 13221568645) (lf 13221568645)) (lf 11208532105) (lf 14161584277) (lf 141303419363561)) (node (node (lf 5570256915) (lf 131952938975276) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 139103053766813) (lf 1720444884832075870)) (node (node (lf 119307817394313) (lf 15435874371) (lf 119307817394313) (lf 119307817394313)) (lf 1126003273486385306) (lf 13134568226422340206660) (lf 3326245)) (node (lf 53330676293661) (lf 1477237857751449668) (lf 68727060930661) (lf 3473761))) (node (node (node (lf 1677795333) (lf 17046757502) (lf 1677795333) (lf 1677795333)) (lf 58827831877675) (lf 119311441748167) (lf 1666398938913718322)) (node (node (lf 10268876947) (lf 16644472884) (lf 10268876947) (lf 10268876947)) (lf 11879686289) (lf 53332690001951) (lf 141304359002353)) (node (node (lf 120407060603027) (lf 15436734566) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022027194524) (lf 1892455) (lf 3473717)) (node (lf 2617548835) (lf 1053962173398220994) (lf 139104396091621) (lf 3359083))) (node (node (node (lf 95118293049477) (lf 16644243480) (lf 95118293049477) (lf 95118293049477)) (lf 24741897609229) (lf 15101272217) (lf 8523833451)) (node (node (lf 47830433718291) (lf 12482773050) (lf 47830433718291) (lf 47830433718291)) (lf 1387137825643986964) (lf 1585320401457348688) (lf 3285391)) (node (node (lf 121508719763613) (lf 125359358771296) (lf 121508719763613) (lf 121508719763613)) (lf 140200551833775) (lf 7584161893) (lf 3408193)) (node (lf 55528894341157) (lf 647239) (lf 62129856929895) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 1008921229322190992) (lf 9372022478413690945710)) (node (node (lf 10805715085) (lf 98967589650476) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 53332555816989) (lf 141304224768237)) (node (node (lf 18143619768329) (lf 15435874368) (lf 18143619768329) (lf 18143619768329)) (lf 4362510361) (lf 7181475939) (lf 3211543)) (node (node (lf 14966579355) (lf 139654889193596) (lf 14966579355) (lf 14966579355)) (lf 15369609413) (lf 16040943843) (lf 3359063))) (node (node (node (lf 13221666949) (lf 15033171975) (lf 13221666949) (lf 13221666949)) (lf 11879620745) (lf 14832672917) (lf 132507057660081)) (node (node (lf 14161191059) (lf 100067638165556) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 139103322218701) (lf 141304358985951)) (node (node (lf 972865490711134344) (lf 2031683) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100906021045) (lf 13134568226422339960868) (lf 3326247)) (node (lf 53330676293649) (lf 1477237857751433224) (lf 68727060930605) (lf 3375461))) (node (node (node (lf 9731907717) (lf 100065759117336) (lf 9731907717) (lf 9731907717)) (lf 102816082665643) (lf 999917878962176198) (lf 16779067602)) (node (node (lf 86321931657349) (lf 12214337590) (lf 86321931657349) (lf 86321931657349)) (lf 1080961229026328720) (lf 123710025195735) (lf 141304358904033)) (node (node (lf 120409073868947) (lf 2031823) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956087) (lf 13208364209916567142438) (lf 3424567)) (node (lf 11208532131) (lf 7315628109) (lf 139104396091565) (lf 3211631))) (node (node (node (lf 385055) (lf 98966515908636) (lf 385055) (lf 385055)) (lf 11068532859376786243596) (lf 1794139) (lf 17114833147)) (node (node (lf 47832447049751) (lf 13893058618) (lf 47832447049751) (lf 47832447049751)) (lf 12148048020) (lf 1585320401323032608) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 138553498501216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1144019320927797406) (lf 16175145191) (lf 3522881)) (node (lf 10773348923200854310916) (lf 1695943) (lf 69826572574767) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (lf 12282290339) (lf 1761491) (lf 62129722499121)) (node (node (lf 14026940553) (lf 11543273516) (lf 14026940553) (lf 14026940553)) (lf 7449600047) (lf 68725987057693) (lf 141304224522429)) (node (node (lf 1677893641) (lf 17046683712) (lf 1677893641) (lf 1677893641)) (lf 11585104751532957909034) (lf 15772459235) (lf 3490073)) (node (lf 1318945) (lf 1630279) (lf 9224444023324234498218) (lf 3490135))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (lf 96768164659336) (lf 120960373522580) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 16980353181) (lf 140204578824383)) (node (node (lf 32437673631771) (lf 17046683715) (lf 32437673631771) (lf 32437673631771)) (lf 103915996946589) (lf 130307766132933) (lf 3375405)) (node (lf 88521223381137) (lf 1679555) (lf 59930162339885) (lf 3506533))) (node (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (lf 102816082649251) (lf 999917328870719638) (lf 17181909208)) (node (node (lf 10268876933) (lf 117659958689846) (lf 10268876933) (lf 10268876933)) (lf 3557187603) (lf 8265145767599913156766) (lf 141303956250849)) (node (node (lf 981886983952621714) (lf 17047347326) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705583) (lf 1071984270166999206) (lf 3359035)) (node (lf 15235080355) (lf 15906513101) (lf 130307497500845) (lf 3408241))) (node (node (node (lf 1433745) (lf 10469531676) (lf 1433745) (lf 1433745)) (lf 130303739125925) (lf 6241869851) (lf 17114816747)) (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 4228309031) (lf 123710025179345) (lf 3383707)) (node (node (lf 2214846487) (lf 16644866148) (lf 2214846487) (lf 2214846487)) (lf 1441187619047604256) (lf 16712016101) (lf 3375433)) (node (lf 99517413499043) (lf 6510223437) (lf 110621361578709332567638062) (lf 3441021)))) (node (node (node (node (lf 1089541) (lf 12482723847) (lf 1089541) (lf 1089541)) (lf 15503646887) (lf 14430134419) (lf 13577312605488242360368)) (node (node (lf 7674638256168252833928) (lf 117659287601196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 15101305051) (lf 1139548160517701820)) (node (node (lf 84122774184073) (lf 15033172035) (lf 84122774184073) (lf 84122774184073)) (lf 138001528627387) (lf 15772442787) (lf 3522847)) (node (lf 35736342732825) (lf 8486466157489704943750) (lf 62129722712109) (lf 3318163))) (node (node (node (lf 1237127) (lf 2031751) (lf 1237127) (lf 1237127)) (lf 127555161325704) (lf 1540282755446358038) (lf 1007667)) (node (node (lf 29139004465157) (lf 123157382692916) (lf 29139004465157) (lf 29139004465157)) (lf 11215908654132681342992) (lf 53332690034775) (lf 1153061709118423230)) (node (node (lf 10404368998033204142098) (lf 15034081376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 851282596235411612) (lf 1062977070778040484) (lf 3309873)) (node (lf 1008894837821505688) (lf 1925327) (lf 132507057873069) (lf 3424615))) (node (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (lf 1053944578930204834) (lf 136904298930391) (lf 8523849851)) (node (node (lf 12147990677) (lf 131953610063926) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 1843297) (lf 3187075)) (node (node (lf 103914654638235) (lf 131955757547606) (lf 103914654638235) (lf 103914654638235)) (lf 105015911309471) (lf 1908841) (lf 3277119)) (node (lf 29140078338083) (lf 15906611405) (lf 8855504637150434525356) (lf 3506545))) (node (node (node (lf 1695903) (lf 117658213859356) (lf 1695903) (lf 1695903)) (lf 6936768500368374268044) (lf 14832853203) (lf 16846119099)) (node (node (lf 100615985488019) (lf 139650460008506) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 141302345474209) (lf 3162383)) (node (node (lf 6375858207) (lf 16644882534) (lf 6375858207) (lf 6375858207)) (lf 1614019) (lf 7449976939) (lf 3490121)) (node (lf 11611185285) (lf 6510223377) (lf 132507192058031) (lf 3359103))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 132505178579089) (lf 8855513644349823500462)) (node (node (lf 5435957257) (lf 16644276252) (lf 5435957257) (lf 5435957257)) (lf 1433647) (lf 9224371956933029675162) (lf 208915598884956)) (node (node (lf 7896026205551422750854) (lf 14362001472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362526773) (lf 9445746396616225063072) (lf 3326223)) (node (node (lf 14966595743) (lf 139654083887216) (lf 14966595743) (lf 14966595743)) (lf 6778626117) (lf 15906726115) (lf 3293515))) (node (node (node (lf 10000375941) (lf 1695879) (lf 10000375941) (lf 10000375941)) (lf 15637733541) (lf 14832836805) (lf 141303419363505)) (node (node (lf 82814444134824463330082835) (lf 16644407340) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 15101305037) (lf 1720444884832075838)) (node (node (lf 720660063086346376) (lf 15436636262) (lf 720660063086346376) (lf 720660063086346376)) (lf 1126004372998013082) (lf 13134568226422340206628) (lf 3211559)) (node (lf 35736342700049) (lf 1477224662940811272) (lf 62129722662989) (lf 3490145))) (node (node (node (lf 1677860873) (lf 85772107743256) (lf 1677860873) (lf 1677860873)) (lf 10994736874783114616866) (lf 122610110881991) (lf 2056419)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 16174686381) (lf 69825498701855) (lf 141304359002337)) (node (node (lf 120409073885339) (lf 16107044943) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 13208364209916567371846) (lf 3506485)) (node (lf 2885984291) (lf 1679437) (lf 132507057823949) (lf 3391851))) (node (node (node (lf 112711552966797) (lf 138548666662936) (lf 112711552966797) (lf 112711552966797)) (lf 11068262641749675245580) (lf 16711884953) (lf 8523833435)) (node (node (lf 47830836387863) (lf 12482797626) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 1585320401457348640) (lf 3293443)) (node (node (lf 121506572181645) (lf 126458870415456) (lf 121506572181645) (lf 121506572181645)) (lf 140200551833759) (lf 136904835916005) (lf 3440961)) (node (lf 55528357404677) (lf 778319) (lf 69826572574827) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 10469212167) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 1728595) (lf 1974385)) (node (node (lf 11879456909) (lf 100067101294636) (lf 11879456909) (lf 11879456909)) (lf 3154468903) (lf 68725718605853) (lf 141304224768221)) (node (node (lf 2214797335) (lf 16107044928) (lf 2214797335) (lf 2214797335)) (lf 171527438237720) (lf 7181492323) (lf 3227927)) (node (lf 12819095703) (lf 13758931077) (lf 16846282987) (lf 3408215))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 13221798021) (lf 13221798021)) (lf 15637815461) (lf 120960776290500) (lf 9445818464107210014896)) (node (node (lf 10403111059) (lf 102266661453876) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 139103322218653) (lf 141304358985919)) (node (node (lf 972865490711117960) (lf 2031811) (lf 972865490711117960) (lf 972865490711117960)) (lf 103916399599773) (lf 130307766132963) (lf 3195179)) (node (lf 88521357631641) (lf 876621) (lf 62129722466349) (lf 3391845))) (node (node (node (lf 10268778629) (lf 102264782405656) (lf 10268778629) (lf 10268778629)) (lf 102815948431523) (lf 999917878962176150) (lf 141303956185305)) (node (node (lf 99516339658901) (lf 13087719478) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 140202833862871) (lf 141304224751857)) (node (node (lf 837756402579759250) (lf 16912449615) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956079) (lf 13208364209366475784230) (lf 3506487)) (node (lf 11476967587) (lf 100344827939109294114897932) (lf 132507057627309) (lf 3285391))) (node (node (node (lf 9961593105864873607174) (lf 100066027552796) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292645) (lf 6376104027) (lf 16980599019)) (node (node (lf 84022336846697872777953286) (lf 117660227125306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366241058964) (lf 123710025212121) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 139653010145376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362592305) (lf 16712016103) (lf 3547567)) (node (lf 11611185315) (lf 1827023) (lf 69826438324327) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 12080021511) (lf 1597587) (lf 1597587)) (lf 15503515811) (lf 1794259) (lf 13577312605488510992464)) (node (node (lf 11879587985) (lf 13087637548) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 68725718491165) (lf 1153060609606910172)) (node (node (lf 2214797321) (lf 1695939) (lf 2214797321) (lf 2214797321)) (lf 11585104751532957909018) (lf 15369789603) (lf 3195163)) (node (lf 35736342749209) (lf 6912925767) (lf 1941613) (lf 3539287))) (node (node (node (lf 319495) (lf 16107044871) (lf 319495) (lf 319495)) (lf 127555161342116) (lf 120960776175764) (lf 9445818463007429755056)) (node (node (lf 15944596496403) (lf 12080242740) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 139103053652125) (lf 140203773386943)) (node (node (lf 32437539397651) (lf 17047249022) (lf 32437539397651) (lf 32437539397651)) (lf 139100905971885) (lf 128108474179749) (lf 3391789)) (node (lf 123705863938201) (lf 1794253) (lf 110016382146554406048989228) (lf 3539301))) (node (node (node (lf 24740957888517) (lf 10201194520) (lf 24740957888517) (lf 24740957888517)) (lf 129205167022243) (lf 15101272279) (lf 16712007896)) (node (node (lf 12147957909) (lf 123157516910646) (lf 12147957909) (lf 12147957909)) (lf 3959873587) (lf 9371954918371161129118) (lf 1157564759124345056)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 1044962122311188646) (lf 3391803)) (node (lf 15235113123) (lf 14832738501) (lf 139104127393965) (lf 3441009))) (node (node (node (lf 1695889) (lf 13087506460) (lf 1695889) (lf 1695889)) (lf 130304812916909) (lf 8255168603) (lf 17114816731)) (node (node (lf 100615985504407) (lf 131953878499386) (lf 100615985504407) (lf 100615985504407)) (lf 3691307031) (lf 123710025179297) (lf 3178761)) (node (node (lf 2080595991) (lf 138553766936676) (lf 2080595991) (lf 2080595991)) (lf 565315) (lf 16712081641) (lf 3408201)) (node (lf 125905692565667) (lf 7583965261) (lf 132507192090855) (lf 3473789)))) (node (node (node (node (lf 4630585349) (lf 12483354682) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 14832836819) (lf 13577312604388730732592)) (node (node (lf 1204243) (lf 123156845821996) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 139103322218715) (lf 1153060608667254972)) (node (node (lf 119307280507029) (lf 15033983072) (lf 119307280507029) (lf 119307280507029)) (lf 855787295844155546) (lf 8634112179769926238370) (lf 3359011)) (node (lf 53328528777241) (lf 5436399685) (lf 68726792478821) (lf 3375457))) (node (node (node (lf 1368199) (lf 16912449543) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 1540278906820018198) (lf 811091)) (node (node (lf 10182728842672787832836) (lf 125356405981236) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11216124826914795126800) (lf 69825498701915) (lf 1153061708313116862)) (node (node (lf 87421711769747) (lf 15301640271) (lf 87421711769747) (lf 87421711769747)) (lf 1135011022429913260) (lf 1044961022799544484) (lf 3375413)) (node (lf 1008894837821505680) (lf 1794243) (lf 139104127639781) (lf 3457383))) (node (node (node (lf 95117487743109) (lf 125354526933016) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 123709622509721) (lf 8389615723)) (node (node (lf 12147925125) (lf 16644489270) (lf 12147925125) (lf 12147925125)) (lf 3557187621) (lf 53332690051153) (lf 3195139)) (node (node (lf 121506840682651) (lf 16644751446) (lf 121506840682651) (lf 121506840682651)) (lf 140200551866551) (lf 62129454243941) (lf 3326271)) (node (lf 55528357404707) (lf 14832738445) (lf 9298240007368015970476) (lf 3539313))) (node (node (node (lf 1695919) (lf 123155772080156) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 14832853147) (lf 9372081034554964132026)) (node (node (lf 118209782145171) (lf 548928) (lf 118209782145171) (lf 118209782145171)) (lf 12752183462) (lf 9445746397716005191888) (lf 3211535)) (node (node (lf 86441664369572614550798358) (lf 138553901154406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1630403) (lf 7315742763) (lf 3162443)) (node (lf 15369347237) (lf 7583965201) (lf 140203773485287) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 132506252353681) (lf 9372026984762365821102)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 3288719403) (lf 1810525) (lf 1711436586065690716)) (node (node (lf 1253401) (lf 15033172032) (lf 1253401) (lf 1253401)) (lf 3691421721) (lf 1859683) (lf 3522835)) (node (node (lf 10671579287) (lf 16913465468) (lf 10671579287) (lf 10671579287)) (lf 6778560517) (lf 16846266603) (lf 3342667))) (node (node (node (lf 13221601413) (lf 14362001415) (lf 13221601413) (lf 13221601413)) (lf 15637815463) (lf 14832836757) (lf 141303419347177)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 16980386013) (lf 1720444884831944766)) (node (node (lf 972865490711134356) (lf 16107044931) (lf 972865490711134356) (lf 972865490711134356)) (lf 103916399665325) (lf 13134550210374361710628) (lf 3227943)) (node (lf 53328528744465) (lf 1477237857080344584) (lf 62129722662957) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 94568200896536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736881380318601250) (lf 122610110881943) (lf 2056403)) (node (node (lf 10537312403) (lf 139650057355316) (lf 10537312403) (lf 10537312403)) (lf 132503030833297) (lf 69825364451415) (lf 141304358969585)) (node (node (lf 102815008776339) (lf 16107823216) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244535) (lf 13208364209916567371814) (lf 3522869)) (node (lf 2886000675) (lf 6241787981) (lf 132507057823917) (lf 3457387))) (node (node (node (lf 918828892453707908) (lf 139648178307096) (lf 918828892453707908) (lf 918828892453707908)) (lf 11068532859376786292772) (lf 136904298930329) (lf 8523833403)) (node (node (lf 47832447000599) (lf 13087752250) (lf 47832447000599) (lf 47832447000599)) (lf 12617949348) (lf 12986944728738600452128) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 131956428636256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 860289795624386718) (lf 15638257893) (lf 3473729)) (node (lf 55528894275589) (lf 909391) (lf 69826572574823) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 10470088732) (lf 1204359) (lf 1204359)) (lf 10846928735012479320070) (lf 6107619411) (lf 62129856946225)) (node (node (lf 10805715081) (lf 102266124582956) (lf 10805715081) (lf 10805715081)) (lf 4228243495) (lf 68725987057741) (lf 141304224768189)) (node (node (lf 1677910025) (lf 2031680) (lf 1677910025) (lf 1677910025)) (lf 1531963) (lf 6913024035) (lf 3277079)) (node (lf 14966579351) (lf 15369543813) (lf 16040943787) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 15301927012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637717129) (lf 120960776290452) (lf 8892402629997261095088)) (node (node (lf 14161207443) (lf 12080119860) (lf 14161207443) (lf 14161207443)) (lf 62125695688749) (lf 16980353229) (lf 141304358887615)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 139100906021037) (lf 130307497681061) (lf 3309867)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 68726792429645) (lf 3424613))) (node (node (node (lf 10268844169) (lf 10201071640) (lf 10268844169) (lf 10268844169)) (lf 129204227498147) (lf 972895731106496662) (lf 140754200363224)) (node (node (lf 10537345173) (lf 12214460470) (lf 10537345173) (lf 10537345173)) (lf 3959857203) (lf 123710025162911) (lf 141304224751841)) (node (node (lf 981871590655615122) (lf 16913129596) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956063) (lf 131407143526599) (lf 3522871)) (node (lf 15235063971) (lf 14027432133) (lf 139104127590605) (lf 3309935))) (node (node (node (lf 1187975) (lf 102265050841116) (lf 1187975) (lf 1187975)) (lf 103915728511147) (lf 6241869907) (lf 16980599003)) (node (node (lf 87421443301523) (lf 123157785346106) (lf 87421443301523) (lf 87421443301523)) (lf 103366241058964) (lf 141302345490653) (lf 3482023)) (node (node (lf 8117414157133615890572) (lf 126459138850916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362592289) (lf 136905372803301) (lf 3227973)) (node (lf 12148056227) (lf 1958095) (lf 69826438291503) (lf 3391869)))) (node (node (node (node (lf 1597603) (lf 12080701492) (lf 1597603) (lf 1597603)) (lf 12282355879) (lf 1728659) (lf 13577312605488510992432)) (node (node (lf 14027071633) (lf 11543371820) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 12839366271999406604316) (lf 1153060609606910140)) (node (node (lf 10330320810210796666888) (lf 14362001475) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11585104751532957843482) (lf 15772475619) (lf 3277083)) (node (lf 53328528793625) (lf 963883583311200390) (lf 62129722712165) (lf 3178845))) (node (node (node (lf 581639) (lf 16107233392) (lf 581639) (lf 581639)) (lf 127554490237064) (lf 1761367) (lf 1007715)) (node (node (lf 29139004465171) (lf 13893009460) (lf 29139004465171) (lf 29139004465171)) (lf 62125695672337) (lf 9298167940976811278492) (lf 1153061709118554334)) (node (node (lf 50031738724379) (lf 14362001487) (lf 50031738724379) (lf 50031738724379)) (lf 139100905971869) (lf 130307497435301) (lf 3522861)) (node (lf 123705863938193) (lf 1925325) (lf 132507057873125) (lf 3359079))) (node (node (node (lf 42334217805837) (lf 13892780056) (lf 42334217805837) (lf 42334217805837)) (lf 1053937981860438178) (lf 16711885015) (lf 140754200363224)) (node (node (lf 99516339626117) (lf 125356540198966) (lf 99516339626117) (lf 99516339626117)) (lf 3959840803) (lf 9371954918370892693662) (lf 1157564758855909600)) (node (node (lf 18143888236565) (lf 125358687682646) (lf 18143888236565) (lf 18143888236565)) (lf 96114251527134608588390430) (lf 1071984270166769830) (lf 3440955)) (node (lf 1017906985415508131) (lf 15906480325) (lf 9298240007368016167116) (lf 3457393))) (node (node (node (lf 1302663) (lf 10469629980) (lf 1302663) (lf 1302663)) (lf 130303739076749) (lf 6107586587) (lf 17114816699)) (node (node (lf 118208171548823) (lf 16644522042) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579116744491030) (lf 141302345490593) (lf 3227913)) (node (node (lf 6375596059) (lf 139653278580836) (lf 6375596059) (lf 6375596059)) (lf 680003) (lf 1117024664621465828) (lf 3424585)) (node (lf 125906229436579) (lf 62128917192781) (lf 140203907735787) (lf 3506557)))) (node (node (node (node (lf 10000343173) (lf 524295) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 14564352197) (lf 132507192107241)) (node (node (lf 1543675923) (lf 125355869110316) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 16980353243) (lf 2089087)) (node (node (lf 119307280507017) (lf 15301640259) (lf 119307280507017) (lf 119307280507017)) (lf 1126004373065261226) (lf 1876069) (lf 3522851)) (node (lf 35736342732817) (lf 7047094343) (lf 59930565189677) (lf 3408225))) (node (node (node (lf 1630343) (lf 16912539772) (lf 1630343) (lf 1630343)) (lf 32438747504683) (lf 1540282755446259734) (lf 811059)) (node (node (lf 86321931657363) (lf 126455917625396) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 53332690034719) (lf 1148555359906676926)) (node (node (lf 102815008792731) (lf 15302516836) (lf 102815008792731) (lf 102815008792731)) (lf 1135011022429913244) (lf 1062975421309026468) (lf 3391797)) (node (lf 1008894837687255184) (lf 1925315) (lf 130307900350637) (lf 3506535))) (node (node (node (lf 95118293082253) (lf 126454038577176) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 136903762043033) (lf 8389615707)) (node (node (lf 6641530511650192507012) (lf 138550679928886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187605) (lf 53332690051105) (lf 3227907)) (node (node (lf 121506572230805) (lf 138552827412566) (lf 121506572230805) (lf 121506572230805)) (lf 140200551866543) (lf 7047274597) (lf 3350935)) (node (lf 55528894275619) (lf 8707854109071898083468) (lf 9298240007367613317292) (lf 3359091))) (node (node (node (lf 927837191354318982) (lf 125354795368476) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 14967070875) (lf 2072701)) (node (node (lf 118209782210711) (lf 1597504) (lf 118209782210711) (lf 118209782210711)) (lf 12752183446) (lf 8302034753247350751392) (lf 3244303)) (node (node (lf 10805829787) (lf 139653412798566) (lf 10805829787) (lf 10805829787)) (lf 1728707) (lf 7449960491) (lf 3195211)) (node (lf 12148056197) (lf 62128917192721) (lf 131407411994799) (lf 3408255))))) (node (node (node (node (node (lf 1204357) (lf 10200743943) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 1080987069898670284) (lf 9372026984762097385646)) (node (node (lf 9731940489) (lf 139648446742556) (lf 9731940489) (lf 9731940489)) (lf 3288719399) (lf 68725987057755) (lf 208915598770268)) (node (node (lf 1677910037) (lf 15301640256) (lf 1677910037) (lf 1677910037)) (lf 4362526745) (lf 6913040483) (lf 3227925)) (node (node (lf 12819095707) (lf 17047683198) (lf 12819095707) (lf 12819095707)) (lf 11953940561512599404548) (lf 15906726059) (lf 3490125))) (node (node (node (lf 11074183301) (lf 14362402902) (lf 11074183301) (lf 11074183301)) (lf 15637733513) (lf 14564237461) (lf 141303419347121)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 15101304989) (lf 1720444884026638398)) (node (node (lf 972861642219094152) (lf 16107724912) (lf 972861642219094152) (lf 972861642219094152)) (lf 103916399665309) (lf 13134568224772871192612) (lf 3309863)) (node (lf 53330676293657) (lf 1477237857751449608) (lf 68727060930637) (lf 3539297))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 96218878664867) (lf 119311441649815) (lf 1859795)) (node (node (lf 12147925139) (lf 102266795671606) (lf 12147925139) (lf 12147925139)) (lf 16174686353) (lf 69825364418591) (lf 141304358969569)) (node (node (lf 120407194820755) (lf 2031695) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956091) (lf 13208337187768711561254) (lf 3359031)) (node (lf 87650737709102135901454371) (lf 5167947789) (lf 139104396091597) (lf 3309933))) (node (node (node (lf 253969) (lf 94568469331996) (lf 253969) (lf 253969)) (lf 11068532859376786292748) (lf 1117015867454570648) (lf 8255266875)) (node (node (lf 47830836371475) (lf 12482895930) (lf 47830836371475) (lf 47830836371475)) (lf 12617949332) (lf 1585320401457250336) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 16644833376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1144019321196232862) (lf 136905372803303) (lf 3506497)) (node (lf 10773132750418740527108) (lf 1712335) (lf 62129856897071) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (lf 10847144907794593103878) (lf 5839151123) (lf 62129856716849)) (node (node (lf 11879456905) (lf 11543248940) (lf 11879456905) (lf 11879456905)) (lf 7449468967) (lf 53332555702301) (lf 141304224653501)) (node (node (lf 2214797333) (lf 16912449600) (lf 2214797333) (lf 2214797333)) (lf 11584834533905444192282) (lf 15504023779) (lf 3408153)) (node (lf 14966841503) (lf 1026932878448541828) (lf 15772442795) (lf 3473751))) (node (node (node (lf 73735) (lf 15435874311) (lf 73735) (lf 73735)) (lf 15637815433) (lf 118761350267028) (lf 9445818464107209818288)) (node (node (lf 945840594210685075) (lf 12080144436) (lf 945840594210685075) (lf 945840594210685075)) (lf 62126769446959) (lf 14832738461) (lf 141304358756543)) (node (node (lf 17044376608787) (lf 16913031292) (lf 17044376608787) (lf 17044376608787)) (lf 139100906021021) (lf 125909316706469) (lf 3326251)) (node (lf 123705863954585) (lf 1695949) (lf 68726792429613) (lf 3457381))) (node (node (node (lf 684626317392527492) (lf 10201096216) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167038635) (lf 999917878962077846) (lf 17181909224)) (node (node (lf 99516071190661) (lf 13893025846) (lf 99516071190661) (lf 99516071190661)) (lf 3557187619) (lf 140202699612375) (lf 141304224686305)) (node (node (lf 981886983952629915) (lf 17046683727) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216705591) (lf 1071984270166999238) (lf 3227961)) (node (lf 11476983971) (lf 14832771277) (lf 139104127590573) (lf 3375473))) (node (node (node (lf 1302673) (lf 10469507100) (lf 1302673) (lf 1302673)) (lf 103915460059301) (lf 8255152219) (lf 16980598971)) (node (node (lf 100615582834835) (lf 125356808634426) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 123710025212065) (lf 3547567)) (node (node (lf 1302559) (lf 131956697071716) (lf 1302559) (lf 1302559)) (lf 4362477601) (lf 16175145189) (lf 3342661)) (node (lf 15369281699) (lf 1712209) (lf 110620845065368920025317422) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503581351) (lf 14698602707) (lf 111225344864161882050265136)) (node (node (lf 14027202705) (lf 13892943916) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 12839492372788972978204) (lf 1153060609606779068)) (node (node (lf 88520954929301) (lf 14362894422) (lf 88520954929301) (lf 88520954929301)) (lf 105016045559979) (lf 15504007331) (lf 3326235)) (node (lf 53330676293663) (lf 1035941177349128326) (lf 68727060930667) (lf 3277149))) (node (node (node (lf 1122439) (lf 2031623) (lf 1122439) (lf 1122439)) (lf 127555161342088) (lf 1540282755446358086) (lf 1007699)) (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 1826911) (lf 1153061709118554302)) (node (node (lf 50031738707987) (lf 14362992726) (lf 50031738707987) (lf 50031738707987)) (lf 139100905906333) (lf 1062977070778040516) (lf 3178801)) (node (lf 123705863905425) (lf 1794255) (lf 139104396091627) (lf 3408231))) (node (node (node (lf 9887797112474236461060) (lf 117657945423896) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053944579064430763) (lf 14564384921) (lf 2056315)) (node (node (lf 10537312389) (lf 126456051843126) (lf 10537312389) (lf 10537312389)) (lf 3959840787) (lf 9371950412022486253726) (lf 3162371)) (node (node (lf 51129237069845) (lf 126458199326806) (lf 51129237069845) (lf 51129237069845)) (lf 105015911309487) (lf 1071983720075411622) (lf 3522875)) (node (lf 1351717) (lf 13758931085) (lf 9298240007368016167084) (lf 3482023))) (node (node (node (lf 1433759) (lf 13892812828) (lf 1433759) (lf 1433759)) (lf 130304812884109) (lf 14967087323) (lf 16846250171)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 123709890896033) (lf 3178765)) (node (node (lf 4228112407) (lf 131956831289446) (lf 4228112407) (lf 4228112407)) (lf 811075) (lf 1925227) (lf 3457353)) (node (lf 12148121765) (lf 7584096337) (lf 140203907735783) (lf 3539325)))) (node (node (node (node (lf 11074084997) (lf 1105984) (lf 11074084997) (lf 11074084997)) (lf 11879637157) (lf 14832787653) (lf 141303419363565)) (node (node (lf 1812127763) (lf 126455380754476) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 14832853149) (lf 69826438225983)) (node (node (lf 88520954912905) (lf 15302418532) (lf 88520954912905) (lf 88520954912905)) (lf 1126004373065261210) (lf 59930162274341) (lf 3178789)) (node (lf 53328528777233) (lf 7047094341) (lf 68726792478765) (lf 3440993))) (node (node (node (lf 1122313) (lf 17046683655) (lf 1122313) (lf 1122313)) (lf 32438613270563) (lf 12617996332616565440534) (lf 679987)) (node (node (lf 99516071190675) (lf 131953475846196) (lf 99516071190675) (lf 99516071190675)) (lf 16174686383) (lf 69825498701911) (lf 141304359002361)) (node (node (lf 102814874558611) (lf 15435874383) (lf 102814874558611) (lf 102814874558611)) (lf 1135011022429847708) (lf 1062977070777794724) (lf 3424565)) (node (lf 1335331) (lf 1925339) (lf 139104127639725) (lf 3539303))) (node (node (node (lf 112711552868493) (lf 131951596797976) (lf 112711552868493) (lf 112711552868493)) (lf 26941055131685) (lf 16711950553) (lf 8389615675)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 53332555735073) (lf 3252619)) (node (node (lf 121508719730843) (lf 139652339056726) (lf 121508719730843) (lf 121508719730843)) (lf 140200551866527) (lf 7584161895) (lf 3375425)) (node (lf 29140078338053) (lf 663631) (lf 1957999) (lf 3424627))) (node (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 14698569883) (lf 1711436586065690716)) (node (node (lf 6715326495144419672198) (lf 647232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282282134) (lf 9445746397716005126304) (lf 3260687)) (node (node (lf 10805829783) (lf 16644964464) (lf 10805829783) (lf 10805829783)) (lf 1859779) (lf 109412288176133265261609002) (lf 3244363)) (node (lf 15369412773) (lf 132506252353741) (lf 140203773485231) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p2472807 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x210437486ed0d1a265a374c669118a261c33487b512ea24cc4a88a63134a1bb436589830ac21b344b583f71222109c1e683d707160e0442083090606194c43288df0ad603044be8397002e2b6c1088aed12be0bfc1c9811702320e8404c8773151a1ba43d58abe934b19a44a8866b12662694322842b130e118c56f49d3861221923dac6ed0cd225443358933134a274c555864b130d1bb633486ed12d6261c378c45f0ca11bb657b86690cde23e44208933130e2c1c58285710ad615cc4ba897d13060fdc2838afd118a28144cb895f06660e4c48888a70b4a0acc30d87cf0faa1bc437687b50eca151c1b8820b15e52bf63348afd15bd1bee37d806a960f1564582c6690c9e261a581c3931603141c2a14afd8cd22bf257fc0d305cd2bde3348af710ca2bf64d8898695f703641734af78cd224cc4a88a630cd626940c88af712d62bd422f898695f310c41c083a495ef069c4884af58c8a140c1e6842a95e70d0c1a282fb11bd2bc63b4837095df0a4c12b4aed8cde19a410882ff05f603cc14b836695d7086417d41b5866606d2574c1ff05c92b9e36586de95cb1b344b54ae387ee13a2570c1d705d11dfe3bf83ac95bf219456ec30912212b6e3228ad981ee1132561c0ab15852afe45381e10ab22afc29285a50a0e260c2b3897c95af0d0c17d4ad588ba1942569c1fb0a712b462328650959f03ec17f4acd81ee0bf2565c5cd0a712b2610882fa8f2f0e2429e47818f2e1b861d686e10f012b1e1058546958b0a6c0e7825a958706140a847118f4a1c424d0c6430a22268434949c7835e271a560c0f705fd2afe2ac85210a52141c0f0856b113d2af62b2823295771a94530868295731eac3f68ab78a4618d43404aad893a2ab255ac5e5097e186421b87cf0f131fec3c44ab3814e2ac623d814c955f060c049807c955719145554aad882610c2555c42b0cd619b41c483c0955308041c6853a954f17cc28a854e8993132420b84489397272c3a84aa58b161922551c2bf00f92a862da85110a6d1dee28b82130aa51b6636c877b07592a7e2f284bf0d4d2a7615b83fd0c352a6e32c868095330b3417089b90d0106f62c08605054a0a7c18e41b9837201bc0de4189831211f42694a97874a020c1d04a958a0e1512549c66506212a4631c86a485470a8c14c8236951f26d41b84a8d807203bc079801700fa08440f582bd04610926124807d150304f41ac831e849309245404a8b890a10c2544c5e50c252a1e09f8a10950b144c29c4a838efa0eb2540c357063929fe16682e086bf0d741af807c94fb07ac0ea4a7b83d608c253cc24b064129de3378675131129d61ac82fc94e712fc3524a71857a01f2537c34305f929b61ad82fc94d708541ab82f894d3191c2164a6781860b9a532c34306e1298e335866d078129864f387ea94bf186c2a38a0394061ed252ec21500f9296e2318a5a8c9b1afc3264a5b819a049a13dc24b04f529660f88a4c94af170429c4a55858608e2529c36305f929461ea83d30d25293e10c8234949b0ccc1724a4b8cd21a4a524c30311b5291e3298966948b02fc1744a438cea0c8a520c659147f16bc3404a3d882a10ba51dc65f0d0528e6365864e946f1f5c3f94a3586c20be2516ca2d0f5d28ce14b8a31830201f2517c21105fd28b617086ed0e8128ae2948a298fa2289e3f787aa944b07b41724a238a5228863d586e90fa2186a50fc6e90f3a13a250ec41308591bae375879e8e271c243f487128e671fbc3994a1b818e284250cc0bf05cd26de4db87aa942f1cf43b04a158182049a395c7e90e55284e36586549423105405747ad8fca1eb2472c8e51036005a3dcc7b906e1283e2b8864e941b279c3cd4a0b8a561922504c5130a75281e0c4814c940b11543284a038ff61f3a500c5e70bc227fe03583ad0df61fa43be49fd877e12d24fdc2fb05fe062c080441d8c8e107429d49f9894e10b24fbc56d0c9927d625886968f471e943d145338c9614cc21749f388c6194a4f8c4e313df1fb43f7879c93db104422649eb93661f424e7c9e70f9d1fe606382e68f73273c3fc474d8fca1ee2377c6ef0e9927a62b8853893cf1fec3fc499785ca0b9c063899693cb1ee43f287fe93c719bc32449e1882a19224efc50f0aca15424e9c6430cd619b44e949dd89621a623a4c7e50e91276e10c82fb0aa6155428a82a50c09274e34489d30781276621c89d78ffe27563f2878c93a70e2429b49d1882619224e7c7fb0ebd1d163778744939b104422447dd8c821a0c3ee89cb8ff61faa4e4c0c1082a10b24e3c1b700f927163ee8640938703641754703890a1a1a373c06b0dce1c0a4e0c49109c526fe1058230937b073c10e49bb8b261a124dcc73f0fe109fe140827f0396096a4dbc7ef0ec126d63b089b38fde1fb24d8c4630ca126be0ff82e8935b1ea44d5c7fb0f691d1e3fd87469353073428d46df8ae6193a36ec0030dbe1b724d3c7d70f5d1da63778768934b127425683c093470d6c19c49a1893612a41e0499f80de01c41b2499d80060eb436e87e30efd266e25286928e7f1bac39f46e580061b9c37249998cbe1a0239ec7ef0e791cde37c87e70e6d06d60fb82e4835b06d40d6807c932f07b40fe8016932b15a410c8236877b0ef400b499381ca10ea4c8c3f5091e13a24c7c4890972138a4c6c3031181262e1818307108d) (q (ReplayFast.packedGroup 6 0x2e265138772970f19941a38a72970b0bec17f818b170702940804b81834e066443d4b7f919e005400580130fa92df6513852296f728a430a4b7981fa134c2244b7781861f125bac66514e52dce28785630a712dc63328b5296df1a844eb843696db0fe41f88af696c71e8c2744b538bca1a8a521c5070a8d249e00589269237002c48d492b9292290c4954af78976130c4ff46fd847e143437e4933801624ca54cc6bf12212a0e4e7861a8fd30054009800b0f891cb634b866d0d36174c2df8901148600543f4400380061cb41214a438d2e1a6c335866d0ba6002a4dec5670c9d24ce00980150f0d24be4f386a292571a5c34d866b0cda174c48d4927802a004c4724923802a004c3d2491f868612dc35c491b802a004c3eb49178d9a2412489c2b30c3523f62fd854e91970cac02e827891631914216489385820af45a9487383d6084417f82fb01e60d5c03e804d058208c23fdc0c101de1fec0918a6b009a01f22eac38d00561754140485184962d8c00a48278cf2120a411c5110c910b461ad8a42859f0b3c16886dc90430f641ea843090230d6c33a831c901b012404c47fb882a03b40a280ae8fdf1914217471f8256048c22b8102829305241dd46d786f210c20f4c6d70dba1c7c3bf85ad03d11fa600987c484930cac12447e78cbe2a6200bc835002d1f8e41587e28fc320f43f047df90121f7a3ebc8390fad1f5640b87d48f8b207c3e247c3902a1f0a3e0c8270f811eee41887ba8f4b20343d24799905a1e623c8c8410f211e1e40887868be319b42f843c190460f021bdc03d06f51f9601d89bc87330fa41cc439587d20e521cbc3e9072d1d76411875c878320841e04015802a0f02005c00b0781004e00983c0802f249c00b47e39236005a3f0c92f002d1f7e42880168faf24ac00b47d59196005a3e2c8fd002d1f0e45880168f83245c00b47bb9246005a3d2c873002d1e6648f80168f2324cc00b47879126005a3aec913002d0eee1dd801686f70dec00b437d86fa005a1d8c3b1002d0de61bc801686ff0dfc00b475b8eba1d6a397c75d0e5d1ca63ae87288e431d7439047178eba1c5a1d6c799075901ae3cc806a80071e64001474f8fc61d3a392c7e30e491c2e3f1870a8e0f1f8c383476b8fd22a0a36dc7e90db51be63f386f8838f1dac0e3417b8ed605ea051c76b01451cd63b587348e331f9438c47758fca1dd2380c7ef0e011d4e3f7875287971e941e547838f4a1e423bcc7a50ef11c163eb87048eef1f5c3ea471d8fae1eea38dc7d70eed15fe3fd857e8dfb1fec37e46418fc2190238cc7df0c8115fe3e0857e8e0b1f142bf47018f8615fa1e5c78707950eb63c183ac838f1c740e346fd8e36071a0bdc71902f5028e38280a280d71c0403546f98df201aa371c6fd00d5000e37180028bdf0f942f74abf86ee2afa0dec3ed03792bd62518af493430dfc4d045f188262bda106c033041903ae01880ea841f00cc107438787ca17c2022c373070d00be017804495db0d6c5b64ab3806e2bb2557c3eb155d013e01b804e88130f9c204440787ce101a080c0390201040e01c810281ff00e407f49bd853626f2301c3ed0c05087601d821c89a70fac269438f86f20e3a302c3ed0c09181e1f6860693530dfc4d4451b86fe146a26bc3eb09ad13461f584d089ab0fac26a439986f60e621cac37b072918261f68608872f0dec1cb415d82ba2aca0c4c3eb03112a562f28a948dff1bfc0354b6d8cea1af236dc6db00052dae024823096d30c4c3abc76b0ead1d463fd87509467024c5194a71858229c25b3c51303a92d9607d82fc938b1fec4e24b638cee0c72126c24d03a91df6160807c8bdf0eb42f7877d0fd21f225b0c04b02512d7e0268b3302560f6c011806496bb12dc2244b5b81fa0bf25acc1f904612d5e10c82fe96ab03dc2274b5385f201f25a8c677049e0c7217cc03900760be22e2c5c50a7d2d3e26384c513fd2d361058236969713841cd84368f9707ec29f46ff8f961bfa5a4c4bf16392d1e47688f9097e23aa5a2c05d02c92d0e2e5862e968307e411c4b3f8bea16e4317444b8cb21a0a078c0f108952cf607b844a967709041884b3987da0fa42aa4a5d85fa0bec0798a5c966f00ec01e85548b171aec35c83ed0b160bec10c8602966b0d841b1807c9667013404c4b318b6a144429c4b2f86c603cc17e4b2d8b5e16a44b74b2b804208c2594c3f70c352c9e10b86010aa12c960f5824b04f12c8e12581d496430bdc11b4b1f881a12e421b4b1d8cb21a9258dc05d036205b236bc7e70dae000a3b6c7e30ed92c6606f843a8deb1f8c37a4b178a2e192258ac55f07262c4e1d084370f1b1e243b846eb8dd61e32588c44d089e105c269411f823e244250fc3f70fdb287c3f6411f811a210408f804f003a007c58882e911892c4608f89d2824326ac3f5411f823e04844c3818102fe194c11682e9118a0bf418188de961f15cc3294b0d86062312509c57314252c2e32f8b0989221a0a3c2c78507592ae63f78ab8960f0c1c46f4b058b261a6257ec4b108592bde24e848295e70fe41d34a3185fe0bf41508a3095db00840274adb8f56148a55fc50b0a1a2672555c6d10dbd2a3622c865094c70fdc51bc681134b27ac30d49978726151a39bc21113f50ae615c873700d51ebe0cd84e88f5728dc3d746e98b421a02346c6691266) (ReplayFast.packedGroup 6 0x10ac21680290422239240cc8190d8e11943298c4710321b4447984650ca6156437b88f70d8e23e462588f1189e3032628cb5313ca1522627c5a1160604860908a9a98972064610c4651885206623188189813157c1c985e7183d29662af8393074d2066474881b0ca6206407b856b181223cc3628a589813194c40c856b0dee206c30586d3072e280607b844f0d5e0bf240cc65310323022473c67f13de138240cc8eb161e23cc47686f711ee312c32b86350c6e196432d865d1031238e375843690330e4c1fb88f90ca6156437b88f711d2206c40c88e311ce30845008485091a12443c2886d019a10cc1c08b15187a12dc26085df0bce1af4373807f1669280650086869843194c37b8c2111ed312e47986530ab223b437b88f707ee0e4c4708c4f189a1a0c3f887f50eea1e8c1d084e907020684625842e989f23b4479839307ee156437b88f70816313c3418a018fd61fc43fa87890eea1e8c21d83a709d2037c01f8a00989f121447686f711ee124443680cd08660e0420588f30ab223a440d83f707260e8436987710f1210ec06f8a5b05fa04940468b34989b1214248842d18970334436470b8e1603aa580c55b0bca2c0254ac55b1529311e47580f7099b311c22784cd05fa312617f82a106cd311e40d8c458ad60e5a610c5a118192c0e2f28b0297eb16844774bd98ae2194a5d3c50716b70ba40eb852316231eac3434a01832204a226fc3070606212c45584db81a60ba2237c3810a4105de30d881911c6239c3b187f10d0e1a0426d846f09be18dc21c8a0102ee0dc254fc227025129661cb8ab4949b2fec21e4a19889a11240c680a501fd1d2e5a986350a851d263a587490f061ffc61246f798421afc47c86cb11e6238460588ed10361bdc4788a590ab20e5c1fb8a9f149a231c18383490606212c4558b1114322232588c5e5056618643e789e70d4e12dc5ed4a4d9816238461086bf0d9623cc37b88f114b2156454f88ed07ee206c1cb864b11f217944748ab501ee03ec42581a7061222ac5fc8a4d111a0acc30c87d90f462f6c25b84e6956b113c588818f16b5296661086bf0dee23c436588f311c2302c329855f174e231c52c88ab0612212c22e8a9f953e0db455a4ba78abe23e418383491096117454f4a598dee23c461086cb11e61afc60586530abe296417d82ff0686062c54f836701f60a5c5fc823294b3308436588f30d7e238460588ed0422296443681a108aa2ad62af88ed07ee23e42f288eb153e0e4c5ec836b0c762ad252cc335174e0b9a37bcc210d7e1b2c4708c430c961bdc52c846310952966474830717e91bde40d8395088e1174425830716ae231a02bc6f90dee015a50cca4d040629641998a1911c9310e2b5865298830fdc2734bbf869617a41578bbf0d4d30de3308c36987f11541ca4c3d8742150c4d58770973b16545ce4c3b882210aa61cc5e516a61a9c3308af6986f198c4ff4c3581960b9a619ca0d09cd30c60eb803f055208c254fc8f90bca23b44758b47153e0e4c40188010f061c7421b8c2f8c76150a616c0d1085e00840934c29893a10b2612c4390c6e29ca610cc210dbe23ca610cc2511c230a4159888d184206d44554c2b83421392614cc2311e2157c60588ed07ee238430589b11096069c61486190fb21e8c27384e9096e1214615869d140a2d1a615c8f90dda1ad435c8693181f16046074c2991c2302c47689b11096069c61188f107ee177c2f288f90dda1ad435b84b70686139c613caf10f4d30964d8884a984715ac3274c218612238260fca030c31307625b86b49837169430a4a039406150a60cc5430f7a1d343c187ff086e305e31b8bc8982b19ac34a4c138d9a1942608c6cd1361303e1528602981b15c44774c0b8d9a1bc2604c56b11e1301e3668a0e980b031c06d88e4980710443244c0183a22ffe1198235011e013a5fec53f084e194a5fdc7830f792fe60fe81ed11c92fde35f86508f431c6c3d04bf593b6231a5f9c9ab0a8d2fc6287855297df1bb45d44bed886214d434c4a578ade295a5f5c8c70cbe23725f4c7190fe12f9e0c8812a97cb0acc2d48be386e22f8630d8bdf8eee1d924dac2b30b520dc44da868097b711544e64a8d8d8e2a3214dc29b17b52f7609f831e97b7073c12a4aa3858e2a8a5ecc393097e150c27387a30f792f5e0fb832505c92f562158bd3885a2f46014838e979f1034207899c9687094c0ea44038c7e10da162c2c508062d0a4e7c6a1139e184a5e6ca9b13d727ac30a4bcb934e1fcc3404bc9897e1a825e3c68113d6184a5e2c313013e2f0e18883130af604e438b8784978312dc21b4bbf939e18625dec86b01aa1f52500c61b0c2a0ff41fa8a0097770a242f74bb98c76151a3e3c80b10e227fa2d9c5b3075a1f1a5dbc83f126227fa5dac833124a27fa3c0c8810662228224ac78109292ece0b9831297630f7c1f28612975f105c3244bad8f1210ea5d5c94d002a002c00987e097531704349472d8e5a223a5d3c0c301aa23925d2c0c301aa1f7a5d1c33510dd2e861be837f0c912e7e1ef83e309cd173e2e78698973b168c3bf4b9b868e2dc25ccc02701861f825cbc5e50d412e564a4869b0d2e16dc2e3866d12352e4e4e786149723177c35b4b8f866a1a5a3f4c9010fd1248e005892296f32de42264b8d86960d343714b8b848227fa1d2c3a50a4a))) (q (ReplayFast.packedGroup 6 0x32be44582b311b1328637f871513fe04e4333831291eb0ca447a8347121906160c28100925f19642f28a9b179a1fac1b5892e993b01bc62a8554811f08cc0478234888f00f417f8447072932662d487e6816f086465080b705f60e6e2b5839b04320a942a68553166f00f41ca454d984608642b5854d194e0e743118236873708642b58c57166e0e5205bcca10432003405b839518ad02de10c82fb05fe03bc0c580df001a32841cd856b18462ce43568aa50da21b2c5518995007e327464c80b7118a22b445b8cad118532a625f8ca8816f02dc42b8865109a218c656c4bf19570684654c6590e1f12444f840b7833602dc08a870f13660c24488890f161319645844aa585f60a9435682ff015a329c552860499430864567856b0ca632946118219194208dc15186230432329c64f8552994f145417d86ad0c09329610c8c9f18ad328e287820103de0dec2a94ca18ad6194c10c839d193f111c17f4c9d9086326e437830910d1326642c89c1920a0c2445c439d806e08642b58b3918ae154c321851705fe0bec5d0818b054a012403e439b8ad6194c611821916720bfc17d803903160e6c1ce844718ae154c35682a50c86145c4ed807d17422a8c0248994873b086417f80390ad6194c4fd811d072a293c2a981fd03da0dfa1cdc21905f60bfc0c58039184603ec1ca8c5718aa15ac10c82ff00722ce461180ef01f60bec05282e903ee0b9c49181ff03ae02b418c83290c9214141ca8c5713b6177c3688c99073621944b58975114e26240cd84910b5e2d6c64d868687370bec1a182ff01be2704431896912e625740cd84bf0d4e1ff44018a270f061e8c21e84e7073a0e6c29249c18cb227043514c9b8fe21fd43d687a30a4e0e7c27449c18cb21ff440189b30f46270452086830922226a4e0c85b12c225540cd84bf1381326643e8867110e221443d8a4114c23262491c6bf06b60cfa43bc8771245306632c85a10ac22a342f185e90d0230343f583f307f6279c5a786a496df0e4c25f8c190c6a18ec5b74c998ae61b7c3628653110e115432c8bc910f1325e4a485c70b6e246a64ac66f0cf22eaa649c29d054207525d7c673175d270e19889c29923196c2cd8680991f122425d84e2991b03cc1804c8b81ee115c4f64c7581620b8256dcadb1481122e2458c74991318e43404c87891212ec270417f825605fc0934c8585120a1c2a245f382ee23d22dcc28104f216e412d40838be614542a840818102020c30d48c78036011226fc50707262e220bbc177118e137c18388e099071fb43434c8185d200740274c7f88221154216459f8cb6167c3404c7d8ab623da63bc5a11535223644685af11dd31363d58a9a97f301c40274bf58d4a28342714b93882211545ed89ed14320634216847709a527e606c89f8951b2e4c35148f796a617945c946f7819a10ca26fc84b0dee23dc26f88ed08ca194c2ac856b0ae62fd447888f317f223ac54688f90cb231dc3408bcd11c21fac1b589e716a52fe626f88ed08ca194c2b888ef0ae623cc2b588f10ab21bdc47b8ad1189e23e226fc4df11e228f62b589f289bf137c40dc46317b1137e47789f30aba141c0bb88c70ae62fd447983f7103623ac1c98b890702118c470830309be22ac0698a3d17f1206e22e83f70dee23dc2ae881b0a820e5c5ed8c4d096e1a1c4d287f50f4613941b788e0971314845c483a098f7197458f8c05980a1a0a63cc6c50dbd2b463638ad097eb1bdc47b85730ae22fd44794c778ad615cc47885e511e531d632e868298e712342d3868698e31a0c34083c9090e1dfa626c411189931be2b1865298a317946284c6d8f1a10f2635c18d020530164d9878a91c7238c27044b9898212e44ff417782ee1b7c6024c6981be0bfa602cc0511e5319624889a4980b05dc63288ab0c9e156432886f711ee26c4502845f109623b41fb8c0505d2088c0fb82fb111a0d0c4708c67834e2f92602c81b180a031c39b4c6591c205dc4d88309109526964d2868698c716a43434ac7958e0bfa630c5730ca9317e1c084308b2f165c32d868098bb17a42f189fe93e327c43414c5b800e27ea4f7c9ef0d05316600e802704692d1e010802b046905de0bb88e090330fdc2af8a88899b066c4e041779032212c18488ab099a05dc17f44cd9032212c18488ab168e05de1088177180a0ba20bbc81910960864478830911561bdc47b84cd03ae07dc0ff888d11de16bc2838c5b0d8a1b1c62c88f311da0dac2ad85230f521eb43c487d302ed316e28386f711ee23e454d87f10f5a312e2ae8522968f206442584cd086a312c37b88f7103627ec17d80f9014a0d0c17481d703ee07fc44688ef0b5e315462b88f118b223e432c8a9b0fd6279c58e8b53168e1b444794c598a0e1bdc47b85af0d8a1b1c47988ed0566156c0d38523136f26dc1b84c578ad6155262ac6ad18a70a941b34c4b90360e52623c9b30d0d133647584cd11e631162b988e4899b23ac26688e0981b16842b08a36899b1334472c4550ca5133640c884b0c96133447c86c711da069c2b588f10ab21bdc47b881b0ae20e5c47785a10a0e273420884b718821e7451389b30a421a1c1c084850855133637b88f70cb213341a1856b0ae223c44778b530b422392266c81b188a133417d48e594c22a6a266c64b0d3a1bdc30586d3099a03ec4e6841109da) (q (ReplayFast.packedGroup 6 0x14142a74b77833612446414a2183ee07fc0eb8a21120a24245bb890694430c1c65788d311aa235c1fb85a10ac2288466a4ce791ba0c1c4874b7783ae33543d687f10b422f2c343865f092205dc5bb886e94bf194c36386bf0d3a34d40eb81ed03fa07fc0fb8a5f05fe0bec01c83431a6e03ec05683950c02339c5f0cced121e25a44bd897319d6069c1b883f70abe16945f04a5f8d7e1b1c0f681fd03fe07dc01d8d370432082c34e8455082a34ec676896912f625cc675895d07ee0e4c2af85070b4a297a69dc21903ee07fc0f681d70d8e339e53186570cbe19240bb851b06b6163c17e818505a1298e5318961113a25b467383f70b5234e62af8a3694c716845e5856112c633a45314d378f8a2e843f187e10f321e1c32b83f70566303269acd0b0ca61b1435f82e9018e34cc22a80db084e34d4105803b04222e841bf87bb0fc21f04355853b0726157c17e879901be2fca69ac9fb006e08d2699c2e5043202dc1988d289a570acc2d48a369a5308cc04782c89a1708541b082fa9517043c32986c50d3a338c18388d9151625bc0ff8cf385d2332e41a8455018e036c39b801695171b1441a86c712ca1a7467986530a3a11541ca89590c0225dc283855d07261f9c10585470f6e26cc5458bd706b6228417e85af01be32743404a8b82ee197c585868111022cb43c0c0d90f020b9a3f3c6c512ee1574283869d19e6147441a89fb05f6001c06384150d560ba432481f7135222841da85af071e2a2c5ad43239996338a087c6c7138232c434e83231a1623ec47f881f19c60fdc4728395198e1804691855f0726043c10582110fce19d41ad82fd01be2fcc4838c9d1a4e151c2828aa90c9210546614d278726157c1fb87b70f7a26cc3bc86810b2e31c452c83a10b4e1db44634c9d8c6a18dc2a38bfb08752fce2d085070a8e1edc3de89b30f061a0431b843a8fcf22b40bb865f0fce34742d08bcb03ae2f923f3c65f0726157c3f38be50b2614fc29c83810a0a2fcc1d04be58abe28dc34082a90fe208e45b1c775007e29623f3c65f03ae07ec44785a90d021f9c3f881110eea2962087ccb10646207c47283950c02348c36389c10d3a338c1fb88ad1a1633145f2864713f60bfc17d80a506b62cd40bb808f0cbe075c5e5890703f614bc44784310b52121434087e70fea043c5b14bcb8b422f2c66a4be599620c8c4728be5082a0bec355864897cb207c4fd8cb08f8708cc00f82368c031b1410c85550aa62a94300854c8737162432443238ca6115436389c106121b1445f83f70d7e230c4598813115e20540d38cb1198a0e5445b832306b61aac59a807f1a4e1214248848d10d20e6c20a80c5086219241c085050f86348c10c8c9c8f870fdc2af8393187a0e842f085e70eea12e43cf8c4087370d0c40a839b117a157c5f2888909be1cdc3e144df858201245a0432399622b2418486bf11861b1445f86c713820fdc45b8d29102a069c6938485092221a469588bb0ac2137c6618c5b0416086445e85070726151c3db87bd13661e8c34083231881137e20a80c505f610c410c838109be22f2695cd3305f6086445e855f1a5534ce5648d310f8634bc17e4d319552035c32384309a5f105405284309a5b029417e4d2b87260e041d0877105f60bf43c489ab0416037c5dccbb9087534a62c985a90b42222445d81fb16e614e429f88bd0a0a0e042af839305f60e841058bf397e61dc2693c3f709d21e743cf89b30eea1a1c2c985a90b42222445d81fb16e614fc45e83810abe0e4c1d04323896e195c32f86bd02ee0bec17e8219042a0614301858d064534964028769068e069c1b8418581560612691c8bd06122422690c2190aa2347e17d82ff0316315263ec5e50b42156c63e861506861f3c17d89ab041632da68ec8bb0612241a68dc1c5041934661a585ed0d45345e07c8a529a2b080411c4d138432215440482fb06b62cd464e84470ca534462c985a90b4221143e5885a98fb19642d08c7c9a1f1a1c34185a90cbe21145eb81769a1b197c0bb4d0b9222335c4874d0983da07f43c84cfd81aa33f2683ca290a45341616482389a07029449182fc9a030c9c1734cff8cde0ca418f4cfd83fa0bb267dc7370fc12e661a1834705f605dc108832705ca2e641734cf992d21b2c4b24cf786da27c267ac2e901b21a0c248884299e733c43658c79131133c64c086bf130532f665e87fc99df240c159889899db33ac1598a99121d33ae45286bf114d33a648482b3113d339e48382b3113931362d08c4d19a9339631c82e099c72444362890a99c31b444854cdf8cb229cc66ec7fd136619fa66dc42d0856031c1bc4caf860e32ba583cb0712212dde65881ed03fa0c9c5bb4cd9806e00ec11b4b7796ee0b9a66bc6bf0c9d33562d08cce99a707fc0fb8cd190b629044224ccf8a0e156c29142f185e22d4a473c98b1091184632c84bf0c222f24307860d11cd18463fe880313661e8c33f861109c133364858ccb861222fa56ecadd11893326184890e998f240c18488b6998b22d41848900996332c465a88c899630c246584cc38f860c243e24cc187da0fac35a4cbf8922066c4f84cbd9366290260bc4bf0bca32dc3de874d0f061ffc60b843899770b4c1a782f49973243c48481218b4217940908cb78a0e156c2a24cb5915a0c144264cb385662112658c98b1151) (ReplayFast.packedGroup 6 0x298c4878ce71a1628b417e82fb0b16088c222883d05d128b61a18a2d08aa2572516c55915a60ba40fb8a2d11492b4e21a883d907a031c06d8cfa945b0acc2d2899308be25a24c9c1a707ee2f8a388ca590ee21e244d58a2c822b03941c985a507ee182c38887790f0604541d08993087a01041c184b7199e1ad40ed86030aee2f3a516c543087a177c60e48fd8b4a07845168cce89d70e4c0728a4d0a85110e0c6830084ef078417041b9821e308c42e86510dbe217c3278559141e216c22188630cd206e434b86950b2609dc42c84eb0d72303c35a42778cd2141c26c83f7140a127442b83931406177c47e41b9909a19a442d850710be193c2ac86f110b20fdc0dc85930b4a1a4c4228485066e210c0d084e90f361e9c4d58769140a215c1c985430bbe183453286b68373217c42c83f7109a19a442d85070c9e156442a8809140a215c1c98a030bbe1adc35a818f096e13441d983bf093a101c34985d906660cdc13982771316210c0dc884903422cd4620809916c61e7a501ca030c2523f635b86b5031e1342221c10f0dbe217c507885b0b42308c42e85070ca2193c2ac845f10b20fdc502885707260c8c34086570c6e197c0bb84430d721adc25b85df086e2fec2a14443821e283c42d835b10922134569898a8647168428387eb0fe21fcc4d587750f5a1ddc2a383a719aa186c1058c30821f1afc36286c7021e2024431884d10be21641fb832315a6216c0ff857115d22f645f288431a6a0cc419381770cbe2ec42af885d0a1e2dcc29d8b2707aa34cc69485db042619c447e85fb077a0e5422186bd0042267c6824be587ee12440d084e90f3a26cc6874bb1909a218c695884495a70fdc2d08601108603641738331064e21140bb82b30cbe3032545cb11150f105417487ed83da07f41be4601892206846414323821e21344c588490d8e2164362885f0d7e218c4048323150e194c22a8427072a3444300885d0abe1fb42488843018a035c39b87de950f043c426898b10920c8c36388590d8a217c35f88631012156432585710ad6216c1cb85a10fda124442180c501ae2a2c3ef47ed87ee1f9e4d2868706de1fb2191c6bf10c6213436388590d8a217c5438843016e12440d0885d15a615c4191885b000e1f9a569c55f07ee194c22a84e910ae1e743cf839313661dd434383a107023442543c6bf10c6213436388590d8a217c1fb884f1012214c5d88cc9082a1f9c42d857117b2115442b83950c0221742af83931a26082c5438d2717ca151c2c985a90a0a2b4c4224a878cbe32740bb80df150d2f962af8be5146e07ec6594d138ae21b1442f884d0d7e218c42a880905f60d6c3558b3502ee1924047865f0a5e07ec6888845056628da3f3c6bf10c61b1442f86c710b2332420a8855101214742b085a117c2192c22a8d1310ae21741c987e704160bec1ad8b3502ee023c32f8d0d83ae2f2a664c8090fbe0c8c108865308aa27ea5d8c6c710b21b1442f86bf10c6215440480070646194c22a8857072a180442e855f07262df442d85a113f6082c3f34b7d95520e346988511095e127c00547e78a0e2fcc2a380df0f6e0bf44d9835b0e073434340432387ee20242ac864b0ae215ac42d885d0b42141c588841110ae27ec1c9820b1712151c1c087b7086626cc381410f8d8e1b1435f869d021e156432585710ad61f9c65889c11a3a348c2838a5f14c60c8c1fb85a116fa001c5bb80d71622104466389fb0726082c2a38bf30f7a04343bc8a58962310bc2168381090a2c442904b7799922ddc4344b7d8fce1b1c4e0810f0ae21afc5318d1d0ad6348c34e86c5064616841fb8a5f072e32c4325855916fa10545f080a5018a0bf41ad8cc902ee22b432f81a7176133261848b7710dd2f86217842d07a60e3a5bec7e7021e15ac52f83971962330c1088ac913f61abc5ed4a639992230a52fc00d000a003c66147e7821e297c3f38923807200ec17f47e78fce298c174856b0ae2192c2ac86bf072e248c06380db15161f82491c39705d20b9435f8be116fa282419f89230cea2b24681c0db17412f865eb833102ee197c5f080c701b62a2c3cc4be18d8e16845f0896310fe2fae1fb8b7697c316843638be107ee2ddc4378b8117612f8606380db15161f8a5d8c5a10d021fc43d685070a420e0c1b987f30eee2ec43fa87a307ee2a745e38b77188217842f3880b096e12e45ed887896fb0ba41728d351a05298e2b585710d8e1afc34e81d7044607dc17d834306b605dc5f088358cbe298a3f3c56b0ae21b1441a896f072e2df411181ed03fa0bfc00b80fb0fcd2df6362864b05d220d406380db002e2a2e56487370d5e273252fc10f0ad615c436386c50d7e1a7452f8ce3060e236252fcce71442297c18388d3177a235252fc905120e0fdc2d08b7710de282606c82e8821f1b1c36286bf021e194c5458a5f19ce2df450489050ca60ba41fb80db018e036421387c510de30045bb853b0b42241a504c30711a62ef446a82e901b6031c2138a090fa92ef62d083f7060e2ddc4358d3517d60bb45128bbc97d70c1c193833117d632bc6064d3581860ba25bec1d703da07f40ff81f7144234d41838caf11a623541fb85a10ac2186c60687d10c6a2df269ac653120a207c3e2890707ee16842b087f916ee21bc19381770cbe2f1c34085df0fe211543d683950a46)))) (q (q (ReplayFast.packedGroup 6 0x1964426884f100e214c35086a506860d341b6834b09c6139c24683f905f627fc10c861e82d71b7c368885900d21fac4f386cb10c6213401888650cb2121c25d89f106da1a920a0cca50ca501a636f86cb10c6213401888650cb21b4442c884f100e214c2b986810d061234243865308aa215c25f80690f3a1ff45398bc9069a0db41a5857913fe02ee1fc84e680d31b7c01888650d96218c426830b108e05042f786d110b21964341857305e6194c22a88570922210c243848d090a1a0442a875300d2216c0f787df0136031420a8431071214bc32480bb0cee19e400940bb897e2134427885302ee3484166834706262e1c42e8bc310060e4c0b98783087901a63a9873d006221942f781d70cb21a0c2488843090e12342428681109e214c28e8a411922297c422870703d61f7c04d80c5082a10c41c7806302d605dc1a38a7f0f0a1cbc16e80bb00022a4c5e18069048505ae195813f02d517be10081f919a1050636f86d110b200c443286cb10c6213432c86830ae60bcc329845510ae12fc2488843090e12343408593109e201c429860b028229cc5e48343069a0db41a5857905fa27fc2f780df07f20e4c27386eb8dd610f20a0c5730ca6115442b880310021e0c38e814110b6290442282c30466082c10c885d0e9f15742838996828321545b9853917fa14fc5be885d0a22144c1c487df0726004c21e814101be2842185c2f305de00c443286df0d96218c32c86d110b2213416c830b0e9e202451087fd1366334c67a4a5f992231c2404c8551012201c4298343171a2b2417e82fb00fe085403e80f90fbe28b60fe80db05d128862b986530d96218c32c86d110b229cc22a88568c3f17ac42e42f38062219436f86cb10c61b4442c884d101215cc0dc884906920bcc42e86530c3e216c32c845510ae29cc3fe89b314821a0c422849110860cc457d461f8ae6194c0ff8b730a1e187c61f854e85e700c44328849109a0d2436f86cb10c606e432c86d110b220242a0839705e6216c0ff8b9310ae29cc3fe89b319e90bce4048541072e00c44328849109a1b7c36588630cb21b4442c82f31726215a179c5070aba0d2425f8a730726200c40087830e3a10f4179854691cf10f408683a4907b0e0c1c2899c906b240442a8307119d1c4625f8a730c6e10da2c5cc81046913c617f818b05f50d8e52f88088647331442a41b99962239c426410f920e0c1c46a40658cb21a82018cc79021e00c419189810ca206e44858ccd060e019446c4323806206e40878a0f06c60c8c63c890b12ca3334183864f11b21944611855912ee141c2c585af140a332c27882e916b6075c248852311021eb43f884ea8b1722840fb8cf286c7043c378432398f225ba018c1b9021e283c327865100620c8c68e8907060e235422f855912c20fdc22a836305d2088c0fb82fb113a0d0c6334363905a031c06d87370f310c8e087865108aa00c42d0810f0ca2308c30581b908be0d8c1918cb104e6288451287f905da036406d8beb0f490c8e1b18031021e194422f864f0ab2308c30581b909e2348c4e08cc707260fdc191858a8e0719d41ad86b68b17141c4e083f70b420e4c2c543638062043c328845f0b42193c2ac8c2303720d8c69189c1198e141c1c983f70646162e50186810bbe195c31b86b5145a2f021b1c031021e194422f85a10cfa193c2ac8c230c1606e41b18a21088609cc5de8beb07ee24244378393064613aa1b1c65108be1684611864f141e0d8c17481d7044607dc17d835b106a05da1b1c60b0b16036406380db06c62e0c17f82110f4a2fac3f144f18c9e0b9417382230b160bfc1b18b8289d70c9c381410792120c1c46b4031821e283c01889730ca2182c0dc8d1d120e0c1c03288d48063043c328864f0ab2308c0dc8a0f107a00c46588a05088613c44648107022b117c482410792120e4c28386690c1613641fb81070e2213ac35c86b50bbe0a942a186030f6e1ef42c08a270d2a242447f881d11f619a41998ba3111e066c08a44eb896e1344275818f172113c66118a05088619a432785590ca2182c507830711ae141c1c9845f04e60fdc27885df0d6e1ad40c784d10e230ecc1df849d0d2e1a4c19985d889e3182c5018c1f0b2632bc1998694820f0e4c08381110e21110e481830711a109ce4698307120900c608786510c1606e4018827300cb115403242738ca2115466340318cd2043c328864f0ab2308c30581b9086a01946918507072613c425b845f04e627041fb84250d26164c516843d086e00c422183750ee21dcc5c489ab144e0e0c1c285430a8e333c1f285e103822f3a516c9c107ee12dc3c787890e361e6c52c8113188113c6087860b184619a432886b90d6a0d8430185890b021a4c20d86488887043452c83f708be2702139c1b9021e182c21a80651846348c1c985070ca2193c2ac8a0f096e117c4e083f704e6082c2a387bd0ef21e0c52c810d087909ce334844304e61342221c363088509ce1d983bf093a2ab434b8693071e176413981f9165501963348cc1184619443278a0f036a28b417382e9066a088c11581ed03fa08b417d82ff06c600e40808b35015a192428d83b5077e162403286b509e21342516c6690b160d8c5c182ff00760844279c0c71a0513c627984f10131162e68582fd0b1606345c1483d821e193c328860b0372) (q (ReplayFast.packedGroup 6 0xc458381651192051467386d3030a043c2d0819b02ee0d3c17887c508be194c2b5810716e21ff4513836303ae3352178c6590d021fac4f38b7105e61a8a0cdc185021e00c45838ce70cb22324034810b03722f5c4478a410fd6117c4f386530ad6041c1788cb8830b15c40c24145806201a40dc816502162c1c48b81b5111e051415682b506161f1451281ed0d1e0ca45d1817706a223241a78665033623fc40e88fb0b4a0e8c4c88c4115ee178c12085090d461c1440043a38f36279c1fc430b80d2042c48b83f700622c1c46481b90ff21a441948ba302ee066c332834f018e31fc22184bf186629ca0a2c069021600c40dc8165122e0fdc58388c906161f141d1810f0ac2169430d87cf13ce05141fcc8c9069e2dc45ba8107088615ac47243a3837207fc1b1c0c705d10c2e51281ed0d1e0ca40bb8665069e0c2c1a8c10f0ae22a12185c5610b4a23dc54682f3820e177c2b58517042615420b2c10b160e0c1c18582f30da609cc1a8810f0ac206d4657888b0b4a264c0b283470faa05dc1a9c32914490d4608582e50d1e0ccc1948b73195e05dc0838d2517350bce3668ce705e6043c2b8845f05d231bc5fe81070b26157c49742f3860e15842d0892f05e50c2e183810b160e075c0f681ff03ee1f540878caf111615842d2816504e61b346738c4d05e7235c2b5818588be194a0b2c10b160e13644c986d3068e05160bb83290ff1042e46c8307121501a601885730dbe1b2c3688069021606e45838ce7028a09ca0a3c23d1941051632c88e5088612fc65f814701b20ba40f681fd03fe07dc0a2810f0ff20c9c0bb8165060e2e1c65e888a82cb1964464888f069e29045308a72828f21ac183886e828b1f5418387c4821701a436f86d10d9615cc0188c4505e60d8c4e08cc715ba298c1ca84bf029205140a38cc3004e035c64d8491021612ec2288d22828f196425f80c5014a0bf41a18a7310061e8c2668c9a828b31141798363029201a40188add0dbe1b2c53186d11382331c25f83950ae605140a38d23072605941058215043e06146618415061610f406f810b14220bf4248818706ce04fc64d430b8726196425f878b0f1e1e244ea89b30e361c743cd87ff1792177c14d8d1d061610c424284e107de26ec316430b870214d431683ef09ce044c1d1429b8aba290a0c2c165041601a41798c45198e1b7c1b1839500622b743658a630da227040a48145028e348c1c984bf04023474185855d0a0e12142a3810b1499059603482f3188a331c36f8363072a00c456e86cb14c61b444e08149028a051c69183930cb212fc17f82fb01be0d0c21e89d714e5051e2b980b7043215542a986230bf2143c4ca854d0af2007c0278087011a04fc104832b02c9051662282f306c605241ca80690dbe15cc0a381451a4505260088736828f08642aa86230465051617980690536330c0188add0dbe1b2c53186d11382311466384bf06c60c8c2b985410726051c68e855d16de177c2bb841508620e3c1ea83cd076618b42c58aa301f20514508414780d20bcc0188add0dbe1b2c53186d113823114663829b198610541b183230ae60d4c2188389028e192429c86270b6a0d4411c80130922013c043808d0902059c64d4147882a190c2888013030a284417e8147029231220c2c18501f213542414351897e0d421a9c5730d96298c36889c10ca612fc24284230a7e0d462c98cdf06860bf406f843d188e1e2a14dc06905e600c456e86df0d96298c36889c1188a331c32c8363072a0c8c2b980070976348c2f7870716fa0e34554853f0b8a0d0428286430c8e14442c985c30862002c14d8b77090a11a423d832107be0fc41fc8cdf02ee0d441a9834711f62074447868713fe1fac2f582410afd1c1e03482f30ae631141b1839500622b7436f86cb14c61b444e08cc7000e12ec69184bf1a3a15dc18545ef85e631141b18c5a8aef12140858450897708641ce823488a3196425f8393180a10f2085c659021627c2185ccc706c6316c10582191a460e4c2ae85070a8e1ef43bc8783086e10f4205810d15f10bce62280690dbe15cc01882f3145a248c1ca85730da21b2c305830b131233e44ae890f0fc212fc0d380c70ff2105417481d703fe07dc4b984bb064e2e640bb857916ea19944bd880317ea0e4c2ae85070f06121462f88e68617248c1ca85730ca61b44365845105d20b9c0ff81f709760c9c2bc830b0766104c24f841b871e10c2185c1770cbe0ba42c58485083617bc2bb87531012069c185870707be27c434184bf0fd624544ab882513ce34645b6470792ea229c383897c9013241c447870712110c2e32f830a8ea7258444d89630e0f16bc30fc55d174d0c2e0d3830a8bdf19ec4d486488b17162c2f7867b13c22e822f7c3b5077a0e3c20a84308b17191c28d8431076a0e3a2bcc2191a3e155225dc9230ae602dc19f84bb082a17bc2c58431071e0ed41ea83cd0af1162e2c584b48bdf0efc33c89a913a1162e1da8821079e15e64d4864906320bec10a821f0c1218b225dc37907620eec1be84b50861114606380d90f221f043e287e3170232a43d2436d830e0d9a185c9ef09d10bce0f6821105bb023c2c5416b883203ec22840698dbe1b442b9803110ca216403484bf11ca215a034c16b0dbe1b4442c82f300d21fd43d187eb13ce00c443286cb10c6) (ReplayFast.packedGroup 6 0xebc34b885106062dfa428c60b075e0ee451183e900f60fac004821110a2092c0ea864714c6061449b4a6388922b043258bfe90a308444284a2383de07ac2ec49338d9a12ac34b4607854a181a1fac8bb060623520b8c60b1266073c2dd866f0a3219242c98063082211040b882711196227c45e8ce912c607841fa85610706288a499c063065e19bc1e18a6109661b3434c85930b9a0f540b886490856192c231893282e311040a9840b082209c4465893f105e227c45e8ce912c6255c0f084bf0ac20fdc30d8bbf0f9e1f6c3e887d90f121cd451387a3087209a42948c4102e20e140d480569197179446588b9113627a61598478919717941ee88cb08f2061444c48cb830a33ba138c96d04e225820e7c063065e19bc00a814309420c8434c81cf04a2214622385d884570594337879700c608ac2a889750a2607bc2b885390b9a16ec4e880148aa30cbc2a8479787da0fac4a886bf0d6908ae28e8165065e19bc22081bd0c1608ac45e897d0d7e298c34a85d904a620442edc30311ad08ae0b2832f088208ac2ed8551161908ae108822a8bb70cbc46f85518d7e0a5a115c55b065e19bc220800f05f60d0c1ad88c512a2229c31582b305e216940f087b30f5a1da439a87d304ca09a411d80510642050c2a881d50c360dc456e83ef03222194599822b13e5154628c84bb14c21b3430d83f712d5059622081bd129a25ec03188a51186243c2ed897302ca15440e8830305f623722edc94d00c6182c28981ef0ae214e429d83d50bb61104461890f03de262c108877d8606237223cc5a508f115462d282b3060623741ad89890bca11e20b2c90f037a25ec22088c3129a018c452830311ba084417d835b02c911061938a2482cb243c15984410c1626242f2847912e6283c0b28bd888f30bc42ad8b7a888f07bc2b88d288883164c2d2897303de27a2109c3f5187106f63058517042615ac2a9855116720044223866f065e194c3248c2314f2110435f8351037a11e239fc8e5166d18ae278834f00f9181622c8b368bfb1b4c61144478426145c2b58553121e194c53c844710c60c1c46e44798a2e191434c8479096600541298a310b2217f418e813d06d117463a0873f134e1fc455b439184360bea18dc9ab13ce2c045cb839116b905a614c860480c7092c315832b02d2214418d8063027a003c5388b248b7b25c44bf85a113090a5e33789f484eb279c5a441f383e617443cb4169801e09d44658a33052e05a40c3877c82d3092c315832b02d228c4257801486bf16f454442758496003c315832b00c6017400a835f0a3228c433b818704920da464982a504ea1642465c24b001e18ac19581eb164a232c03180150a3228c4649818700f92b4e0c2897a955324144858911030a24224e1c1f113852a262e88014950b16842944a7988ba2cda531c6bf0cd2298634a83d90d2d27f648886c712091b264c389670d9225fa33cc3b513f918ae19581430cf229e21e8c63107a218aa52fc3431639290e152862e8f9b01ac3e649b98b5e07844dc4a318cee0c824dcc65f14fe26e43424a2182860c7a50cc5b70d2903c620c80f093f725d41a488d493df16b4246868693c312440d084bf17e919ee27882fb03aa0a741b343bd97420ef41dd867a939b032c68040ff8822273450c818d17c2001c07f49cf88ca15da413c143104d26ee376849d0d25265e2ad8bf29267002449945d5871617523fdc00d0ff521ce0078872828315ac0a0498b8a322d0a2eec6750ce219cc34745d78bae0ed42ee4933839a30022eac0250ba920f61b9883c924f0f9462e44b987c612e248dc3e3169d245e1f18af685e7191c179437586ea2f3a473c94f176d21d64a18bb48f8f21d43e34815924628c208fc08d023d20262b28ca28293003c0a447d58ab62c0a37ec2d50df90e76160839c8ea7262c65a473799c22412383c0cb17491c1644b89328d1f23a449346239292246a2fcc67719290e6601e8398872f00f41cb44bb92a2002c25d45ef84160a6a14ac239052a08722e2c0cf0b8707f417445b58f521492081c17f0205162e54c8696823f047c0dd457f89221a1a2bcc3f70abe0e822bbc5730da2195229ac38503ca1492083c105020d133618189108977254400a80130f210f760c288b684e306144aa426f94ce289467e879084d710444ad415b8a0e312a00fc05b000e00ac00f826f04d609c418f809907ba056c0a644838abe0e4c185c789135630bc21d410b82160c2c228c3091219110e10c82a287f320143ab8a92873b07e45b54395960a1852185c10b11810a8e2b28bf084e719642d0848d090e31744e7410b8546042c1858309103e061418484d90d3a09cc48142a39a460e54085860b0ad6086461181410ca62a9464f8553073a0a8c65343958216182c08283f9166e0e521fcc30b0612240c0c28d22874716941788a2915110e562b58219184615541b1caa506a3248c4fd430b820a042c185881509b21a74139434f842a0d5c17d430b902a182c45b8395030a22f42b582191846155455289fa85e710ac2168029014a0dfa178c1e10b4a333a139c8e5082211542b8856b072e066e5ed8b79028b0ecc23b8c7f17a210aa085c1050371041e0348031160e042c0a28c23020e1bc41398185140a110a0c2c55f0bca2dba0a2c1b9145a05120b2c45f0da50516034810b0372))) (q (q (ReplayFast.packedGroup 6 0x29ee1ce82c114f61f5a37bc4b10ded29c6251862294c719cc1c449518cea0cac4a84a618436154a500c923102a1ee222ec45d1402194252ec047025529460d8812a93d727ac34044f580962d840938835004e08c2227c465188603dc3298651072e113c27a8a9f158128ce07b88931463194c4edc56b072d15362a9855505fe0bec07782a50a99271e2428491085a033444149a1819a12c44a8cb1b049125365b287d692932cdc2ab49458ad217dc2aa49418bf614542ab44a1894212cc31148238ce2208a0b8c50f0c9105760ae8170927b004c00580150fc50e261c683890782004c00a83788b9b12b42e68a4a9273144c32443ed895e0fb249bc69714c2127431149338cea1922480c6c1175100f601c803d089916ce1c085b291d3082c1a18300919f233c5728988919f1afc3638968916b12b43f445b3890a10ca2bdc57b0b6514fe211853f0a6e073428880130782002c5d040ff882203fc226468b866e12c434c83b70856174c1c7462b8d1a1a2c458407380e618aa1afc07306bd018e0398062912f01cc5be489380e62ad243bc0731545002e039800a802701cc00947fb80e61fea439c073112521560398872802b01cc00a483580e628ca40ac07316691ee60398a5c8f2f01cc40a474980e62682347c073138d092603982488c0f01cc4ed407d80e601f20d6c0730359111e2df84ba87db035c1c5843287d70e0421943e9873a29f43eb43e7873a1f5a1e2c80915790ee62b485bc876f10ac014842c875f1274256862286d310ac2168a5117a10d965ec896c850326144b4845912b9094e44184b1130908ae27183c509cd05c644284af093e2eaa0aec4b1093a12b443b407992f215cc4bb4073929201cc4a683e707d601e449c86cd08be094a03cc171128201e451e885480f305c44a08607119e0574072890106ca05c44a08607119e0d241f483ed18ae082c0ae822b00f232ec474422b897e1d220b8c15d02e20d920aec3e907d62f6c49b407b865a0a0203cc8cf00e60ebc2fc83650d3a253403d807912020da418188b517ae0ca4115815d0d310e8e196869886cb01cc4a689510cd21e5a115c073129a0ca41d1860b07720ebc5eb82e503fe1762109c3930af106f64d9844a82e306141d14073920201cc0de817101a620d20b8c1bd045605c4474865f00f201cc03d8365074619f430583eb07da168434087eb13ce252410986bd12a22e6c4a0856b1846194c36984651069084e0de83a302e223a432f894907d20fb432182e903ae2f2c4a0856b0a9d05c603988cf037a0e8c1db83b9075e05c432c8951088e084c347893d0b4225245eb86c7112e0b9c49c82b3064e21dc24881a1151e1a1a347c9af037905c60de8171045726bc49e4171837a0e8c17487b9074606f403988cf076e0ee41d782e717ae0c9c44b887702e2254410989b5034220d449c8ad1129105c61d18073119e0d244da8835129206842b5865308ca24e2039c3a300e615640b8822a80e701cc4a2894080e70e8c0de83b9076e0ebc039868f17ae225c2d482b307da0fac576895110a317945e6475d8bca09b615985a9179908ae2af894080e719f40de830d045624f40ff82e900e6084413680db0eb909b606381bc80e721440ff82e905ca01ec1dc82ff014a01cc19880d504ae2d9c3ae407383fe0ba4172833f00e631642b8894880e707fc17280730eba144c0ea826d009e08c2428c1ff05d20b9406780cb017e0cfc3ae82110a26075417f826d023208c2115c22b12911ee6686894084570e8c11581bd0c0e25045e581d705d20fa41f58bdb01a6031c06d81490eb90c8e2ab85590a0a2b8429141bd864625040de8945119d17761c9843686471ee445a85dd11d20b3432f83a30cfa0edc1d783231292214449e85a10ab6141c34087eb0fe227143d6840b0a420e044d884630d8e2c4421580cd096921464a4881b06451ee62ee88e9074625443dc8b9a8bbb22d41d1867d0c1617744a888510692233c4a2894106460dac499894890a322d42ee89510cb20e8c3dc8b53128221444a2c60712911ee64a88659074619f430587fd13661a0419185a10f722522499cc7d0f7324f45078bd908ca1b4a303c2190ad62ce22eec3ed07d62bb442845bb866230d22c8c5a90d0115463dc8b708a67034c4f982e90a6607d410384fb882a0df223cc3351869111e03d807907d60fb435d8cc10cea0d92220c0df08790e8e4a489450ae625244a289f300d108a611482e884270fac1d783ed04250bae07782fe82bb01ec03c83b9063a0c7c12a815d03960baa141c32905cd094e25284fa84570edc1dc83eb075e0fb432f86590d1e2bb44a8421386860d142ee86bc839f0ca417241bd860622d20b8c219167105960de816502e224040e785511221073e220800f115a23ec47f881d00c6223c484866f065e24cc482860b0bca073c108834f0c562b24223807f0686241c2ad82f108f20e8c3d482ad0425073e484866f065e24cc4828441115a018c447860b0456073c25986990b9a241c2ad83f7074508ae48485e50d3a23ec47f881d065e19bc305851904a628c418e813d0686181c1b485910506324c2c985bb03ae241c667855b08f21ea41d182b50427279c109417182ca06f40b8822a90a30c0c46741718cde0cbc4ee866f065e24cc0b88941096219bc19789331272110445a83b70772) (ReplayFast.packedGroup 6 0x86417f80f30e72013408c807d14d2209a39cc995188225fa27ac4bf0f12279c21c86370d35094e10c85651012293a0c4c065013e248c1bd82190cfa054c17f80f304a603340c48a691292314c17d437b843203dc39c8acf15f228bc27a837a91eb17944f4489790ee08da308c0cd15f916d61c9843c82f703443eb409f80ca0bbc08283970e7223040bd809f12b505ee0bd8065072e1ce446080650dee0e04308897912b6228c283855d072612fc0f080eb0b6905ee44b8065072e1ce44ad88c105de041404fc17b128e24a441b89790be6027c441417b928e24a441b8979110604bc06f817a916b03bc05e8126912f25c403283970e7223d445a80cd0962225c21688b114d2105452b892303de2e8247ac065072e1ce42b788b491d30f7445e48b592b625e40c2897e8e271c4c44f4893864a080c0f88be1082a0ef2220c7eb01d71e2422080ea8cc7104c5ea45e3872e2aa439c89028a631d3c1c98a4c81cf1a9c35283710bc618d431b86630c1a0adc21c85210a460e0c0ee89ff01ce20f2197c66f065e12c437b85310d311ce607b88928e2722640c288a08e2303bc5084709893a22d2308c0cd066e12c438488b10c211c3619288a4845708ac4c789fe8e1703dc1cb88928e1312c419b88b10d311bfe38c875480cb118c0324661870215e2032c065130d0276207809d087517b60f58231057a0b0403e406588c601922a5c5710ae625843ea8964886f32f45c343dd87ba22fa201c185002d0eb6138896e85772554465895882d70854118406580ca259a064c0c902d509d636d8723041903ae4f380ea82d702f43f1411d83da07f43e24065921a019408e80ef023609d208ec065023a05aa0b9c8f5130905ae4bc88371252251c1cb816b12b612fc1c980d305ce0ba40ff8b5b12e228442ae812d16de17ac2f6817314f20aec4c2832911ea17cc5ba8665100a200c3ab878308060c4a15dc491150505ce06982e903fe25c40fb88a308f2261465e817282d728bc067816b04e90766105874e80cb019448640eb8f1226ac21b86370c761a9447485468177012c0648b5c80cb04744608947125220dc4bc845714e60e4c25f80eb01be10f43c5878913aa26cc3cd87ff170e17cc09788830312261432c8a9b08962c740328d190792121c1a680ba825f0e4c25f843d13aa1ffc09740eb88ae29cc25f811d12f20e4c41c8929128e03ac4c286591956220c0b988050ffa200c3ab89b30f062a6c225843d163e10dc1e4863f03b217cc1a38b4e83b303345b18a6b05fa0d6403e4173897e29bc58e40eb88ae29cc08e8979072620dc494894705de04140b98a79013e05ec2f9409f834212fc1c98665068e2e1c1668bf5100a200c400848f09121da43ab87830f461c741b88313087a10dc0cf8131013e18ec075417b834212fc1c98837128e0bbc0828a6b03b2201440188010ed21e0c3d1871d087a2c7c21b819f09ce08ac31d840f07de05ec1b8834d0e1505ee0c2897f072620e441b8929128e0bbc08282a901d605bc03e804d0576177c0bd42bb87262dbc2a58559169903ae07587090e1a1dac37f85eb050e152a0ecca6f034206144bf84bf07261a9435387110c6a177c3c9878f0f121da438e879b06e2139c15483ef02f72b1c2ac855d0c5a17044b8412f834212fc0c28393087a1e4c3c4879b191e067c271822b025e0d34389412f8e8a1da43528a910d4e0dc433085ed075a27fc3bf873902f604bc15d815705c207640ef86dc8e270d2c4ff8c370bd62f220b9c4bf05de04140a989f50be619941a38b87059a201440187570f060c4c21e8b1f013e05cc09c871301d502ee2f589ff035202ea4fac0cd16c627d236bc37d0dad27d62588a6b0cde0cbc4fa8a750d321b5403e86270c4a33625b1c04d0362048a5aec123154706ac5514b458d4634642f58916951308443eb4a838cb212fc22589f118f61fd40cb81a90f4627fc1f884e0950319bc5444a7988c6220a0c4c32f031129ce231895a8e171c2c5c649e1898210f2308c6110d2d24ae006813f168a01f2413c2a512911c3e0d0870e8d37086456b8a72833f067c05d45cf865a173a308c5c90da9086e17f866f1246086c5d0427596b60ba2067c0bf019e1f5a139c65913c1047610c854d1072259c486898708ae256c59b84bf054604744bf827311060684620879b0f12279c17f82fb01be0d0c6124273819a09ca08ec21905fe13c408e899484e725c44b38987097e243441b8929128e25fc36a83f70ac21a6c32c8c0d0b420adc3088a9b04e61fac1a682748d3725fc4b889850d360cdc19788a30be60acc2d28a83170d1a6e4c2815304a627d4495869b0c8a19ac41085d882d3154c2aa851502d1153610c8a790ad6153226ac0bd01921f8214bc0bd01921f020c4c4b1052e19bc36a8a810d32135464b8413104d05ae20c80fb015e06240b54b5b83da07f43eb4b4f97662f125a1c2e903fa2f822b3c6530ca2159c3694b398432145c0f6867a963728941738b1b05c9298628b8a60966b012c1184b2787de0e8258dc0270fad2c160258be096070344025812a87230e443eb4af984320c0257bc42f00422f82574c673099e1ad2572c20103de1f5a55bc125025603d455ac04d00f92a8e0d8807c953f1b143638964951f002c00980150f312a26196869494fb06c409180c9017a1f5a4cac8771329)) (q (ReplayFast.packedGroup 6 0x133446f44038ad61dea01ec03d1056100c45c80d3150e259c2318896891f118c0c144898bca26ac4f3874a880700fc01e813191a603c61818904807b00f4078890d06f6240c51e83b9155103c601e8131120603c42318a3d14262aa20cfc413185104c622b882501e3243401ec03f0262067c01e80f1037b12244d840f191b603c44c2834901a620e44ad8a871692271c0de87fc823f2a1c21640f1930a19641a48947125229cc36a84bf04e62d242018883100a1ff4401848d090e273419886ef0eae26cc3c185f311462a6c1698b4f0b3e2a4c17a843d18e20a2c0e28393023d00f60698457082210bc216848f07a600f40b084b508ee03c201ec411085e0bb43fc8a2503fa00f41bc419f833e26c40cf813109131b4c1dcc57313e50dee47287971409067e01f85e3033d083e524819e8263209c0988463147a284c41288e90307034c1dc837b082a225a098c03f0262122406988db0692060c1418947125220dc107895b11061b542f984bf03420ccc33282d3170e228c40288030ed21d5c3d1837115260c4c15882ab0e71060e0698411085a1274247818301e303c41dc837a8307060c269489785d207fc5a1448f81a60ee40954489807e209c0cfc98d115104c6413803f08ae236c1a48a73097e225c0d088c1128e24a441b86d506660ca445185f30cca0b4c5c38bf5100a200c24784890ed21d5c3d1837106262a4c0cf82ab02622e2a44bca79007e236c23c898c904f00fc2f18463147a284c412830311ae23640c288d0904b28c42088bdb13da2f640c684d3076612743d3cbd31875178e18185e28f2f15cc369478d97ce0dc239cc241026208aa1d4c02f07511c2e2d288f68def15842d283f712251b5651280cf05cd1a6e1598c2715c519861f283e30d4d1846181890c8bc700fc46d43ed80c60cac3228413082a0df418e83ed049e002a2dac0d30505053618e814d0641152e28b89e2841f0cd430884b10c8a104c1078b8e8577179415d4187924e30dc351414d830e053227ac6cb13ed130e4eb86a68807196467b8659157509ee0f8827a841f1a6464b86d483770814172413f804a0e3a08fc725041d019609f8bdd0c8a02ba01fc06500f621044b58911013e231420189b113e62f64621870b0ae625d44be895f13061b4c33e84c3110e068401f80c101a21e441088ac9145e13c41a181190bda229c67689b705e100fe032807b12d6100c621897d0e16257c4d889f30ae61b4c261898307ee0e4c2ac8bd9037600fc025811f074e2f8409287710816037c5d641bb80f625ac48880650806310c4be870b12be26c44f985730da6130c44381a117b225d4283839313061564093812b02fe037c07781bb0112024c27a81d7044613ec20582fb08760d0c3c9878b0f1e1da4513871d06e2056c306854289f72f84015842e89eb08c4105821105361e443de802d0ef21982261c9b10312037c1c986110dee1b2c2058381130610ec3c685788807261c03dc06500f6027e1dc809f06f50ee6025803701a60ba40f681ff09f62f821bdc0d3024e0ba42e2803903da1fb41bc842e857726ac4f385450c6a2e5a113c1bb0251039e1088ac90a2619ec18b81d4813f02fc077812680f7019404f807b188627cc2b985e280f7019404f8c431246039c4b18a3312a601ec02689f30ae6089c2a589650e9a1ffc5cd807311d901ee032809f1886039c519895317b225844b18923136227cc2ac857312ca1b4c2a588cb0e9a1ffc5cd88ed10aa0aec03d87e301de285203dc0d102fe01ea15dc32d0cde2682097c57314a9039e04f806501ce27cc385857311d1039e04f892300ca2f64073804b009a27cc113822d05fe03bc079811900fa2f841a786470cf60df203dc5e50a0e03440fc812b0376024c044839d005a082c1c08cb70f6e1d3451387ff0a422e6c2c9807b02ed039e1bd809f124601945ec89b113e61c2c2ac85730da60ee406f80ef01e60aec25f80e7025e01e443f87bb07ee06841088ac909ce17b41a187a719d22bc2097c185025d039e5ec89f30ab215cc1d683b901de03cc15d84bf01be26c4068812b032206ec201882f124224fc03c83f718822efc3cd87a70f3a1e244f38769144e10e45c380e7081605dc1a1842d0cde2ac4348831e880704bc60b88cb04160e72097c881106624944a1812e85770eb443c8935104a24544ab82bb12b2100c3e082110bd9100e1fb85e50a0e068406881f9025606ec03f8089073a00b41058381196e1edc3de89ab144e1e8c3e785211882264464386190b2a130c15789fe8773049c51780c101a21f0420187ba86f7027c032837b009a012c4918bd913e603340c48be1044e08b4077864706fa01cc33d437b80ca22d4385809f12462f644d889f3019a06242b9817f0256037c36981b10c2201f42058215069e0dec0bb84bf13b22e1a1bdc957057617b415e8b590f810a8e2b98896813f259c486809f00ca20e44c2865909ea08641bd895b0d361ff44d98a9b08962c242428883019a29a459b82a30772154a27ac98512f21c2c4ad84bf09ea32ac44144f5930a062406f80cd097e20e427a812b009a1ee41c98343087a275c5a444f5831203cc06f84bf107206c403e834f0be62e1c40187830b690626066812516c61e5a04fc90d0312019404f892306f6220c0d0895b097e086417f80df09ea1e6c17d84e3090a) (ReplayFast.packedGroup 6 0x1e043bf446990aa01cc1ce879887d71a741a18ac905f203444154275806a05a40e78a3d04ea176c0b48a3d0d3a00f44e789770b422a6c3f887ad0eea1fac4f38921127e20bc0cf844f0ca6255c2ac818706862b2417c80c101a21eea13ac69d007a273c0cf8749136e1a7401e89cf0e9220cc49289430cb21364177844f0ca625642ac84f7098e17cc0e28a9b089632442d6848503d2220424a81b3019a06242348433158604fc0b341e98cb207142258485153616b46488a41059a141c245877f0e4a09d43d4853507d607740f4837502662da432043eb8f521cec53f852501620faa13ac7511356279c188874f1a32346a0e2c2cd0a0e1fac3f887511356279c4e287ad06221d3c68c840f0a6a071413a44c78d3a00f43a484f712460d3c34787fb098e290445088551606005a263c3930a0e19643f587f11356279c3d6874f0a86346458e820b0bd6131c262807300fe21d41c1899489ef0d0c56482fd05f203bc1d4c0d1002d061e32c8b1d0d46306426384c50bd2183c15b81870dc60e0c37a8a8503ca0ea2139c0d114b9073e34e88bb007a073c60888c2839f273c4a68749117d067e232803c82d300d40b4819f10c61a743298c43182615cc42e8859104a276442f419f82d209cc0b48653188615cc42e874910bd05a60cf88630372115459b845f10b21a74573814910be278c42e856b1846086462b8169154a1f0c3ef419f8cfa117c34e819f10ba2104611419f88be21644f184b2823f031406b87de80f7067c25286cf192e22c44cd40358d3a01ec0e7883901a600f42308035130a129408f403580f6073c01a88db0692034c4d7869d007a11840698839150e10b4242865912e22c140958683032213e427b87eb0fee279c3b486a306e2177c154866112fe209c31785590ad201e42c985071621198632c89b5114615160fb82e8839f123c03d41bd85ce1984174407b806a1a744308849069201ec621885d037a218c50981cf10be212c332854510b220944ec45458d9a301c502885b0bf2215a0dec07b037909ce5ec885a80f721241a4845f08aa216442b84bf00f6218c2a288430342073c4258b87116a12ca0e7c1cf0506031c348407b88be216422a8857169209cc3fe8843136603641738331108a29044f440358d3a00d404f846100f527d6231809e806b1a74430803510c62b9c2a28c0b10be02dc42c882513b2217201ac035037b194c5ec857310b6217c3a481bc806b117c22a885910ae052401a89e513d326bc42d49e581b6031c3ef49e388aa27660c28856806b12fc32c870f10862bec1938331109610dc4224033806a00cc2a349958b5a1482489c3091181163e2c781d30a351c1e19a870682ef0d0c1a381768a9b002c00a8ba0875714843d687f10dd1099e2a68c42848b244c2fe4055875616ac02a824504cd224e4ca807c872b17941ca4661840a224a00fc3b3003d1546111855081cf07bc073422b973e08aa0c3c661030d007e037801e8aa308642a849d7890e31ea474c55f189d1066491841886c723a41b14175801a05d2412c455104924ae195892a80e7248c039449b8d9e126a489c8e9122502ee00280ba8bdb003c2f6403f866e00fa13dc32504f518ae22c857683e7144c0f942f380720bca1ebc62b0dd904fe1eb813e93ab013411843e790aa20e410c82ff00e603bc1f349c7807203f403e42dd8ae207fc16e49bd8b06146a4a6c847184222f23c0c725041918263c088808bf32d4c4f287d485031364140857686ef0dcc1bb85208b6f17e45108baa8af71964188857b1535154610a821f0c6218cc2db860882770d1c2a840f981f204ec0574915959225323b2cc5917fd1a9610c883905fe03dc07780f3166e2452254c47b029d126e5ca84a90936188c64b8c1482eb1a3c0958125009a03b403e41358cca2a343af87650ea2279c3bb83130d4a186c09a817507f60fcc49346058d9e181214ac295168d26de45f89a1860623623becc130efa230a4cac04d025524be1598c1a922b15a44ca8a610677012c3eb416d867605b2158c6430a2e17145d0419d833a0ac41b847498ab6168449746058b821d2452b43639846086462184590c0a0d8c62b49138ad6310c302860691ef278c0e782830152009c1be48e98da226f2439c30101de17cc42a887303f21f5a3d5c979114625c452085af0f56056a465c231046a21dc2ac897911461d744bf4873860203cc07785f310aa21cc59a87d685f30be43dc804d036e04aa386c3290e191bbe37788c0916b2834620484180d21b4a0ddc325037520ae1a189fb1a5a1e62413c6590c6218cc2ef859319ba1a8a377c6ef108d1e5e03488be8e972f5c2f9417782ee19bc1948cff0e960c723bdc1fd03da005a20cc4f110ee08c21b6c2e903fa07b45ad894d01f6106456780af05420db23a5c2e7014e0b94491802703962e8239cc1b511451c1e5338b1a8ddf01a408588be8d2307b40fe87de8a8b0cd41738335144a1c1a146c28d0a89178e42682d9021633342cfc069121912ce034885e88f3341c30941bd9886217201fc4b30ba61a6201ec03d007e06f44c3403f807e00f446f891112d6210433e859f118a178c23189f301a616d44d884790ab223e43658533110e0d144c1897503422bfc1998691114e33b421985a506e20e043b082e9144e075c29445e3807a261a2cfc03f007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1264251844b0c461fac288867713ce2d4c4bc85650a76107c0b8417582d200d4107816910c21a7401e846102da272441c8597166e110c0ba81c482ab05544e487d682db008c0eb816910c200d4460869d007a11844b881e1114605b425289c9030e06242f98347041e17cc33288390d3a165c4ad8b370bf225e410c82ff01e608dc004804b073a0bcc118807d053225220c4c66f0745061e2e985bf0cc6188a0b6c169006a2304011897103c2228c2b0860b10c2251c41b8929130a16f43a48a9b12f21fac3f889e70eea1eb44c688db0b2e0f9c4ad85f3068e061a0abc66f0b9d008e01a81690046083a02ac1570cde05b2011c16910c200d4460869d007a008c25284611392165c4ad8b370312055422187d712f208440f78513072618140ea897f0476157c02a821b0be60b341fc8b9a843705a4011869d10c200f40c484a508c227240aa87d703de18144bf859712b62cdc22189790726157c108851303aa015424487cf0e62179411d81bf1072251c41b866f10aa0944451868f1a520acc1328263072a0cbc30c85ab0b320c5c44183ef05fa014c08bc4fd01be0dd425b84c3087d01562f28211037e05a443082ef0d3a00f425284611072251c41b892906860d1c1a6834b089e0bf42f980cd01e6046408b885504a2220c11888a300fa0aa404b807f09fa2e3437d84b70e4a1cac106854905761d3439887ff00aa30dc3504189804605a443080350d3a086c0c4897e843700f42528461139201ec24d80b9019a0344321866f0fae0ce410881eb0cf50626011818902d225c4430869d007a11842cb8b3712b612944e48839043617cc33285f912f2086417f80f3046e002402580d105e604ac2ab868f054a2baa11bc7d70722145c1b382a50aad086e0b488610d3a00f423088390436113c1ac83570d1e224a10dc16912e215840118189006a2304430869d007a11842cb8b37094a272406887d70422215445185a5056623d44bc85170a96086c2ab84f10826045c2ef84d7151a13f431a83ef08f106260b4897110c200d4460869d007a129423089c906860d1c2f9866f01722bac227897f12f2034447a87d710aa228a0b6c4a508c227240aa87d700f6126c0ab80cd067219ac33681f30c45055e3678ba882ab0e3427b40b9894a1b3c1b4899b0826325a011c03502d21a7443080231106083c05ac03d094e1184066843314d206cc0c482f9025603bc17b804b009a1f5c039867b03de07ac09f816c804705a401a820f02d2008c430803511821a7401e84610b2e2cdc221897912b614741fa89850cb2251c41b8929046e055454d868309160f2424289c902ea17cc166833b0e760b8405880b50172055c2168abf0626102c37f417582d221844c2869d007a118441c835906ae1a3c03e804d025204ac17b80d114f61f5c0f788ca82ab05a44308659006a230434e803d08c220e43f587f70ea2279c3b4874516a625fc2b783eb0be60b341898a7f025a02c40aa8371055205d43e1823303de1c443eb4175842a084417b868f02ea2d843eb43eb86b20d5c43b868f00fa01345908128846f05a40118861006a230434e803d0b2e2cdc221897912b614741fa89851072251c41b8929038a17cc11b833b0e7629fc058844e867728ec249848b059a19643a889e706260c4458e86a316a634640ab857d0af6246c53f8a17033908de01a816911820b3443086590d3a00f423088390fd61fdc3a889e70ed21d143518b530bbe25fc2b78313062229fc0aa823b01620dc41548237042a0844153c68f02ea0cec095423786020a9c11b80f31569071623083ea804705a401a820f02d2218401a88c10d3a00f4230859712b60bbc4b883f5130a20e44a38837125211a40e28a9b148216f445181cf058615740f485f306b20d5c42a868f00fa1fec026840516661f5c011812a838b05a443080351182165c59b895b05de25c41fa89850cb2251c41b89290fd61fc44f387750f5a1a8c2ef85ad0be607144bc81cf043215544bf8559030d16b60b488610d3a00f42308597130a20e41ac83570d1e01f43fd804d025204ac17b80d114f61f5c3d585171291165e64584c781ee2d5c1cb446985de05a44b883f5130a196401a88c110c21a7401e84611072251c41b892908d22a6c52086830b7a228c24281cf0d4a141c2ae83971916256c0f485f310e6131c42a82150f521a3c29287fb07021f5c27bc0d1086511a60b4886105de25c41fa89850cb200d4460869d007a118441b89290fd6279c58e84b708d2131c2f981c515d625e20e2c55d0389131e0b488610d3a00f4230898507ea279c58e84b708d226ac4b8830d15d625e43d5874f041621ca234c95b04d62cf2227c46105f10fd60b488610692236c1a385f306861a7401e846110720fae56482fb042a1a3c3fd8b030fad0a2e015837884eb1a7c2a141cf8d4a25e20b4c69d02d2067c5ec869d02d200f413a81cf182225ca0e7c275006a05a40e7869d007a067c3be869d007a273c51e844f124630444ae897b13021f5447a874d114a1ffc5cd85f3069e215434787fb16061f8213ac03502d21a740cf827507ea28f44b6869d007a273c4b785e51276247432c82ef089e194c4aa8559072609b444e83eb16a61224628880510021fac10587570e3a2a6c22585970a86169c242863d0a1a272423485f306260c44238828b092b) (q (ReplayFast.packedGroup 6 0x1fc44188a316121c3c2d789b50fd618044bf89e707e2023c5a289788327043c02a8971004606fc489410f80aa0d0c087814780460c2448a8a2d1181043e0118055130a25c44ad810f1225045e02a898512e2008c08281170be60d1c18388db0612230434e823703b6228c2d78a410fe21eb40ef833f094e036441c8a8708620e0417481d70a4e18f40fe838f07862d6c04d87f70e6a1fac4f3875112b6251c41b892903d206640c981a306de2c7413284c5028d08de0ef841108a60db44fc80db018e0cfc48a87d704370844278836717f217b20f4c05512e2045c2f980230612230418388db03be26141a38659107224a4082895b03b6228c19f85af148226d425380d90fd61fdc3f88a8705d2279c3b487ad0862075c0fe8b1d0d460dc41c0838f0a4e056c26283c30a122eea0efc7f91635076e0fb82e903a7036c06381490fad045e02a8023022e05ee18388da822f01544b8802300aa045c489403583c200d208bc055130a19640118105022e06fc21a826b08a627e444b8bd71106036c06388a303321f5c5ad85af148226d4108898b0eca1fc44bf817b0ab215a403c87ad1876141c237408f96ae08642b480fb138e2d6c04741bf85de01544c28659128e24a4011810512b62cdc5eb88a30b5e29043f587f11356279c3d68b1d0d4613142ef81bf12f208645c283230aa906fe283855d1a321d3c0ad85eb0a42076c1c18494822f01544c28343021e256c48a826b08a6036c44b410f86862bac4bc855d0a0e0e4c5eb88a314821fac4d5827501d5015602a8023022e043a0dec5710ca607fc174842701b6031c1bf853a830f142c2a1411788be2f6402a410f820a1a744208a0e80ab008c1848054817310545f040b5856e0fec60640558046041402a88c3021e115405c8a31016902e622a8411086a25cc34e80b90ca6281414089f90ab226044428199112e310c4ed80db018e25ec5ed87e10bca12dc2768a2503da2b241088c3b068604fc1c786a707aa201440087690eee0dc449782a9114a1c3408b827c821f01540118ce700aa25740118105021e25a4034869d13020914569410f80aa230c4ae8973004604140c383630ac225ec1c985e5160226ac3a687cf0ffe24bc5cd874b1149015601181050d3a015445d882d021e1154208837b11ca28146218aab0ab2276c4b6896f13da2f6c05a80fd09da30ec0cd81bf159208442f68bd706ce01c4559410f8046043c01181bd020a1a740348245075907163c485dc837b0414087845f188625b42bb896f0abe20b434e8149037e2f5c0de80db018e0ef20dfc75d1139066e1db8cda8313139c3d083a680ab0154083802282ab0c9c57d40558046015434e8155017204141b1841108aa0e5c45e8aab13da2f6c4bb80fb096e225c2d080db15361eec3f58ac913ce297a0aac41108aa1a742a08749072e01ec0cd8189155606640aa419b8c5622fa0c4c39717b612dc22a89ed01f61a7403d8411140a2aac276877b112e30ec1db8169071e2b2410883d506862c7440287fd0ed226cc1b88a410552228413d8175022f074c33d40558046041459b8055022e06240cd81bf0f2e308c5ab8aeb016e08640c58afb18ae0c9c62a41bf8d3a182c2fe419b917a255c43f896315f60c9c19885f3086e227a0c4c153016e255c6568962822f04140c3811703320d8c22f88bd106221fc06c8a8713f1045e22f810506c6041434e88bd105e20c44ab8149022e227c0de80db018e1eea08bc5610b422a6c3f887ad06ee1fac3c48659056609b44da8c0d06860d3434f83f307f60bf449380df022d015601181050e92061c0c480550dde22e202ac74900aa15744b289590c120e4c25f8441148106263a4818900aa008a0c4c965195a25620c3c187155622fa0c3c45f12462aac0a4816902db2a1c44b416981b6031c00b4155917e27e44404117881a10e205cc45500f6159c1cb40b588aa03fa03dc4550822066a02ac10500d100d62d78ada80471a7401a816910c200f4011811712fe02d403d84a500a901ee230807b02ae034436784a503ae20e4460897101720784322866b0cda228c215862305862bd40ba82470d1d02d60b4811712fe008c0eb88610d3a00f42308839016a15bc598817b02aa144c29c816d0466189c3148877035e140a0b6c03502d223041088a48816b05a401a820f02da17cc1a3816912e2261408b897f10c200d4460869d007a11844a3883712520bbc2cb80b5039e256c441855d03d105ee24c8a7082db05a401a886111821a7401e802312e20784451816d041d05d609f838f07aa09f20b6c46110aa055c1a78839054d055e060817a822f05a443080350d3a00f4230816d02ea12940aa8513030e05a40b68861006a230434e803d02ea129401181d702ae228c0ef82b30312083c2528157114611840aa866f0a2606fc41c8947106e165c108895b166e0754221825112f21a3c2f2855f072612243e783950c32185418b83ef07e6166408b82fc831305a40b688610d3a00f42308175094a05541a183491592236a0bac16d0046075c0b4869d10c200f44c281750be6062424284990946112c31187eb0a22279c5cd89790aca14ec29c841f0b0a05c20c4c175006a05a40b688610d3a00f423081550a26061e107802303ae1a74108867a82eb05a44c2865902da008c0eb869d10c200f41fa8175090a) (ReplayFast.packedGroup 6 0x273c48640a98c9a1b3401e4035823a22b401381d7006a07ec0f587c501820314437890d109a241c05880a9084a117c4828247121e178c346858a8153241c2b08c43121202a448781658b422f2c2e88ce48153304c5fb890512222094053c185120500d6013888f006a21bc0b281ef0f8a02a405380c1109a2434507821b044215c45ec842708be072c48242218c86144412c8255053a0c7a10dc1d701620474456802702ca07bc3e280a9018221344868571141e029c447803510de2f64213842508be24140e586430a5a0c8434c88e11932243a0e5c6490a6e164c3448beb121d05964478035023a22b401381d7041200440e580dd0162243448385a5147a118c48482f10f661eb43a287f105c218e416582cd0d022324470890f1022304c01e4035823a22b401380b103ae033406287c503de241c01a88e1059a0b843a089a705e224244868c430806115459b403582ca243c2d2890d0436174417080310c7a00d4488421b8ab2156c39f84031211059633e816512190476063811c817f001c00880ed041202fc09142079356279c54a8b5304162b5a0facce1007a01a20d6c2110bd90586011888e82bb118c5f0413f80420a52081c103024d005e06c8017124604fc543843082b3081c0ae413f924603641748017027e07d4297828b082a057a09fc0d905d200ac1738327002e04fc1c783b3079a0564110415f8862208c531864882bb07d41be4017802e03644918a86802f2bec1988327095e127c25380d902a6086c00b8007071e057a00bc0170ce2192428c85c312460dfa00bc48502ba24f43f48623001600543828a8f02c21fcc63c87770dee005a0b0c6830d0e197c446415f81b21054218842f02c203ec508815f05cd058606c82e7094e03640af8a1101de00c4233415981b20b9c685892305d205640b08aa3035a2a1c0fe81ed085a1b5c508803101f6119a110c16715860bf417f8923102a087c1108098854f001c1c74151882a104c0a842a586b62624011890e853f1af436384d085030f943e6838682031afc33481f706662fdc08082ec84f3191c591424f8656018401685d5049e09e213dc9db17b509d622a88e517b2276c07f427193662c2a137c4cf0be109b61c4853c84c7124430f425189e6225a123c5a117d5091610c894483d31734334869d0b8207a44dd853e847707bc1194237943224da115c45512a5086e0ff8a0883d319a448041db917e1b1463041d38b5e06fe0f0815a83771b1c37841a3842a28d20cec35f0a79012602481f90059066e47c8bd7114d05ee194835311ee26f434a417786b60bea0b9c33504dd05b636184d082d30ff427441478b1a0a7c301413b8782004c2a64135820a00c207ec47d140d023e183810711b5015615987388077191c28b819a8047008c01d89130076077c011803b00aa023c34e832901fa0c1c46d836d01ce064a07ec0550652023c01d8023020a1a7418388db028e0db406d80c705c61f5c5178211167203f43b283670aea01c40278418811f023c2f98055026a2cdc01d8023060e0c2446d88c103fe110c0da870705d225e4451888301b6031c0cc87d70a26295c4bf82b30275023e01d805500460c2404788c0826b00ec0118913007625c4011895b166e1a7441b892900aa19f4082816912ce119c0d384bf03be05cc1948333066a17cc45188830cca2e1c09a8bf5100a200c4bf8307090a1da43c187a311b606741b882ab02da25e42b48b5704322ce4179855282db12fc2ae839316de10f42f580e3045505a602a803b0046041434e816902da05ec36784a51072074c54382e9086207f41c785c707fe154417d84f110ee290c1b3416d82d217cc01d897f03be04d601d83470cca25c44ad85f912f2158402a88371252008c0828333066a228c44182b30b4a06641838371026a236c3b0863d0432289c2918b8515c105a602a803b011f0ca40ef403b8076008c047810506121bbc4e0408f9816015201dc0550d3a302c4128023020a023c16e803b020e045e0a481bc811f008c0828069011d04062128696811f008c02a8c0b011e0414080895912de259425f81a7022e17cc3328b8717ea041c3fe84850292248c5138169150e0ba4173843103ae0cd41c080b712ee141c2ae8524822f0d4c0b48282820301540478023022e17cc6058107166e1a740da81010ad6181a080c66504e204042b085a505661c2c4c98962822f04143378329020e0b941738923170a0724279408f80aa023c01141018e26226a047c1050612041c0bb86ef181622e202ac02300aa05ec02a8023122601540478101022e05b20c9c0db018e1f5a0b6c16d0201045e0ff82e90d3a0b940738839028e0c64279410180aa008c489808f00aa04044ad8b37088625e41c98023020a07fc17480db018e03643eb8883042206643b285590ade25fc244875f06e20acc0ed88a2820301541a18147068e17cc1a1808f00aa008c0828309118207fc0dd82e901b6031c3eb82110a260bf43b281d5020215bc128806f009e0b24118408f80aa008c0bd808f022e05b602a8023020a1a7418488c103be051c1b680db018e03643eb821b067d045e02a89850046045c4b38839020a256c2338cad0612220c460810f81b205b2047c055022e259c4c28971021e064c01181a70cb220e441b89290612051c1a788c106b2077c03e8327064a))) (q (ReplayFast.packedGroup 6 0x246441483c50726157c2d486591536179442887eb178e0ab415a89ab01d60fcc1a0448b92ce182c2454493889a123c42c448b8dbe107639b8a9f004625aa0acc41502b21072213c42705d11136482810500460f16018896a868f259c4828023119e0d1c4b5439587460e521a9c28b165509d610c8171082a0f12128c06d1915051605d80ff81e601f203dc45507f62f6412888e513b603fc645803111ca276c22a8bd9140a260c03d802319c103fe22a841111ca281423e8bd913b603fc5ed80f504ea260c0118ce1028909d6502869d136e338a128c06d17b6104422a844d031a12dc1648a051216008c4c18cf1153e1aa4357825104ea0d4c06988f306962c1432f84850e3e06444f8425195920942244c0d30695121e0218af288fb115447289db13d90d363c489ab17710536008824b00c60532002c00506990d4e0028352833b00140ce4159800a056223cc00515450a2e002828a82f700140bd4251800a09420dec005037900ee002803a8563001415843ed800a0fb2237c005150d0a8e00282a288d300144a8444f800a2ada225c00509e50ef600283bc888700143f64441800a21da1bcc00506f10eee00283ba86fb00141be43b1800a0ec221fc00510690e460028814869300143dc4249800a2aba0ddc005049101f6002807c807300145d04037820a003e3eb80230071003610c8390800b0034002800f006e0d243ef4037837600da1a9c54106a509162a0858e828f15040a3413f8a8204fa0bdc54102f501e61228078807700ec03c4439954e01e2133c26700f110de2a089bc85630ac403c443195d601e2214c44300f1094e1298078884b277c03c441f928201e20b8c17100f1100e5ab807887ff252403c43fd947a01e21e2c3c500f10fee62180788283050403c43f9901201e21facaa500f102de05b80788107020c03c43ef98ae01e21f5ca4f00f10f9e611807887932c5c03c43c7957a01e210bc21700f10f0e2fd80788783145c03c4219843201e21d6c56300f10e8e2b480788737159403c43998ad601e21cbc5410fc908762a0821c872b155403c43918aa601e21c4c54f00f10dfe2fb807886f715044d443778a82146a1b2c51500f10d8e2878078844f15041cc40758a8215d2036c541072d00e60188790806f20e403a806d006e00e42318a5b044d0d2641c834905de041a0ddc839001e001400687c5004606ec3c843499246205a1a0c1151235043e00a825a80f301e44b1834912f211940878650862f197c2c8410f80f2258c363810e822f108c214812a80f325e41b18079117a24242ed897908c60d941a0897712f2045c231890909b226c418b897b07ee00f42d0860114020db4528887e86db01345004369866e277218bc6bf0079045e4bc834112ee0fdc18b896d022e25ec2d08363019a21fc3008908862f25e418b836390ba0d044bb8079021600c44be435f8096345211dc21104750d2e2088457085901e64bc834b121201e446b8831069a0c1c42e434d8a6626c21a5c34d00f220c4083834b10b90d364848831069a008c4be803106a719d4208864901a62b444d889cd0b6a0ba463f85330cf226a21a6c90900f220c44788979004625f408b897b0cbe0d240698ad108c627cc4d889630a661b144b689770dd21fd43d189db150e0d2c5828449085a0fdc09584b7090a0644272434b88c6034c543802086932424011897d006225e208bc909004625f408b8978868f26c40184341921225e40118c7912f90cee3608a4a865f1974243867e84f709ec47242ed81b60bb20cec4130842067203cc97900f2258c0dd810e80f301e4484802312fa045e0e5803080f30cbc43f883112f627d442e807908aa045c4b6824700d225da197c017021f25f4011890880f327d442e88310ca60d9403c8247021e21fa192c21113aa2802191c0ef16c6280218cc31313961a0218bc81b12f106763238415033a0df217cc5a10ac21482179c41708921324267803c85cb12446314237972a08dc33583ae80432f842178007004105160a284d285bb1d3c4d6815a8593031c44b42bb8ce20e6c35b420f841e2432155c5b104d20f1c29441c98bc6072214ec40b16320bfa14ac6150c3617941fb89fc83d315b40f489f683eb07d436f890a84b3086c083884c83eb242c36281f484ab2fa4342421b84360954555890a84ab206c4838221121e118c069881f0b4227cc2ac8a3d1212141c545421b88c6027c069803d103e09545438221121e207c4d88533120e1a7467185a104361fc43d689f30ab2118c069842f07022a140eb8a4517c20086010810284ab034c2318221121e00f44d889f30ab2207c29989070d3a338c2d084111622141c51e89088443072c608803c84372a6c10d891115a2241210dc6810d0e197c24888e1139a21ba0eac65b0b3619fa0e4c0311221061e0318844823b095c0ea41158bc2061a054c5710f9500d60eb811503de241c0548035121a15ac2b981bb08be24244858911182631344874035823a04540f58035120a0724066803d068224340e5c46317ed072608e88ad0392178c48841c980622432054c90d023a00d408a81eb0022072447281cb019a118c1a080a90ca9072e1a881b8822b047445680270f8a029406081b9121a00c417f89110446178c08a8652806b072c4888035121631e448641cb806a242c34e859f007a) (q (ReplayFast.packedGroup 6 0x25d20cdc4f3122213bc43282e901b6031c01b821101b2221c0cc867d130e02dc0a48ac90a0e01b43b28a05082211541a184490ae6260c26484a318760e0417c87b30f5a1da43f883710dd20acc32f819a85db1fe45128d0905da1e42279c4ef160e21920d9c0cb036513be27780d308de136c0fe815d130d13be0ff84da89db11645ec44e588be1a4a129c40301de094a0d9c1b3025513660a981a1067e0dc462086ed123d135e37b8bdf06e1134e2828648892f125c1fa8794837719d40dd44d18c661ab431640f581ea1312240c76d068d00ee01d8c0282070d2c4e4810283d30e4c1fb87790f06296421d843d0082103c26086dd055906f63da81bd03d2008c0ff8571007a22b21a0c4590ca107a60f4890c817b02f41a0447f817a2e72223c0bd13390ae605e82b8884b02f441e4057817a015a1bac0bd06e9101e05e89fe87eb02f436c43f3817a1b821f1c0bd0ed50f8605e878487bf02f4373406b817a01aa1e6c0bd0df10d1e05e877e855b02f437141e980461ed20e4c219084906f63da80230cda19ac321890d0fd215c456540dd82a603720d3c47f09021922098ca250f8903962f382ad0c3102f64a383cd088e02f43278131126a214c1f183e1128e0fd421e80e5119a0fcc4598407029206f40e4413187c60f841a383cd126a251c2238853017a193c1fa843d034e0f7c1d38109173e101c098879a817b251c05e81e91295111e1a383cd126a251c1f988b307c60f841ef846301a627cc002855907ca102c58985b311c50f96069846316850f364a38455017a252c0f48652868f0f344a38369068d0f362658946820310443d340bd817a23fa078c4470ca102f605e89470046253c35f813515aa214a05ec935079a134405e84d71276141c07889ab0f9e134c4a1894707ca22cc0c2894f0202225437b88fe89af135c2b8894689af251c66b834689a7251c2b98a39128d02f61e680bd0abe250a05ec3cd017a07262ae893a817b251c36581c9017913464a384cf883a132e211865082630f8c3c489ab026217721e6c9470392253c35f83e682f705ec1f343198cbe0c6214ac55f052907a61e68398817b02f436581e88993136436944b589b212d2233c4d908cd102626c8408898b136426944c389b21342006c501001912fe27f800c8977140c00641b7836e00320d7c1af001912ae27c800c89331264006445388a6003222dc45b00191006200800c880b101400644a789de0032252c4cb0019128e276800c8937128c0064495894e00320d9c1b30019122e255800c88cb1b44006446188c2003222fc4a500191166232800c889b1b0c006444788b20032211c45f00191076366800c86d31b1c00641a786d200343ba879f034d00f666b864f0d9a00f21f9c3e507e6214c1f3840787320f8c1f088e5126a0fd421e80df01ca100c46643f586d200343c4879b034f2e7c0d388fe87e70ff41f2c3e507c20f7c4a383f51276141c20388ff0046253c20e894b08c6108c36283f288470f3432a441d91fe251c011894f0396101a1fac3f5080f214c18488fe87eb206c4a343f3928616842ad8a02879b0f941f083df0ab215cc2b8894312760f162d0850714050da64a386c7068f253c0e4c02311fd04c631d80f187c20f942a140c988aa0fea01fc369007e111a05dc3f1091a13a201ec0bb004600f456f40bd89ea2fbc2b684ad093a108c55084ba81770034486803d039101de1a883f507dd00364b3800d089a2162006c0f110f600342dd88b902620d1c078887b001a01dc05e803d12ce02ec56487e3019207e40258061005a31e4118821508f201f440683cd080d02ee078887b001a00f403b80bd06c20e4402681ad0fc602ec17b839c817b02f41f94077868e03c443d800d00ee03cc05d83c50fc603241f9c32300790f160f5832500790d1e078887b001a16ec45c82c1120a00f41818a0111a503c600683c501e200f41f9841d068e1f8c108832509e2124a1a3c00d12ce0f1401e80f107e631e44b2834702a602dc025848b01be03dc0798953092608c411c820b0ae20e4c4cb896089270b0415e807c89170f140788967007a003424582c107220c0411289f28917259c24988b9078a00f40788a6d11da0b341a3865f00960fcc63c896502a602dc11c857112c2141c37487eb138a118c2058c2c883b00344b383c5007a03c41f98c7912ca0d1c0a980b714020b0402682390ab215c44b085070b42118c20a80c116210fce4b383c501e200340f581f90fc603bc17f822313e503c64b388d3092603c445c43c590b211344b343418a0e157c08a829b0a861dfc1478780856b03bc536422b958a09f2006c00d1172124c4b340eb88ae060a03ccb3700f100364b3800d01d610744d840eb801a03ac40d896081d70d1c44d85a9001a03c446981e101d625ac1a383fd04a22f2c4a9865f05ba23b4105817681d7226c00681e1068e31341fe400d9136259c245800d01d625840f0896112ca0d1c018896b189a0fea075c9670ae2291a006c89b0916259c00680eb0ae22582075c64b068e25942d480eb037e0f9a075c3470b5208aa006c89b01e2122c4b2896711a603ac4b083470b52115459b800d04571eb43f88a9b078900362b081e1068e16a40df85230a0a0032075c96701e2234c075822b086a2cdc21440eb913603c424588d312ce08ac4b28967068e) (ReplayFast.packedGroup 6 0x12604c811b0fae01244b8804b121a0264011898702ae03f402d8a00809324340118987005214740248a6d0cea05dc1ad8a0101be082c10c84df0a6201d425b86b90c422bb2024c51d009202644868023130e055c0b582c1140105ae2e1804b03f205ac23c82310392086403a8a01012a016c01685b907160cf436085c9167e09f44dd810e8237012404c890d0046261c014800701de0ad417581a31402294c2f9820b043211e402682c1036e02244418157082a28440a783b3077e19cc12d811b12e20e3c3a78aad0f6e09c44c2411b83f608e4505827c809302644868023130e01240778a01009a03040914099921a008c4c3836d013101263eb804b121a008c4c38a0114f6082c10c890d0046261c50080290726137c2ac804b04e6055c09180df00920d343b840998022084453d8a00809301bc0d682c101de046c3eb805b009202641c08b2682c706dc02680990256066c0b184ba825304a401188c1052e2312100c20d0e520f820d9c1b30a7904a609488c083671084095412f8096034410080fd0462022c5004129902622bc01483fd08c6206c4f98023161e22ec2ac88c5117e141c1c983f70396098c46185a1171218045018381070621a42f080cd086610bc242840b11c6280403f84b881fb0e34100802c81ef0c3c31c831480bf008c46240298052115c0148ac1043203f402f80f7005206040a2812915b2105c262845d04d504a6263802881ef017c01480f7025201345608215025e08620a2c05f005203dc22d8ac1042a086404f812f80fa063c07ec06d16a9027e02681b70251017e566802984a2095c04f802904220db40bb84f111d6099c4ad838112aa0a8c4ac827703962572014c09f04a203f4175836d051608d4014839912b500a612880fd05d60db404f828b083225641bc8029046a017c12b8955120601d417488b7030e0a5a07ec09f01fa0de4014828b04a20db410c821500be095c149812f12b215cc4ad412f84ba2554481860b00ea0ba414c88b710f2061c23c8459025503f604f825704a203bc15a827514a60a9c1d9814f0182284202fc09f04ae094444c80fd056a0bac13a8a011a160b0415383b507aa017c097827f044607dc19e8cd712b504be1da83d500be08aa07ec899013e09441b6828b06f203f4118839d09260e4464640fd913209441b6812f013e00a40b58257043203f443c8479028a04ac26f846300e903f612b8955113209441b6812f12b208642ad85070416027c1c08153036603f4196895d0b4214843d487ad13561fc465b86870bbe256c24883690e0503f633a835b063a0c7c07e81ee8367086404f838104ae255447582770366257213bc55b0a0e168432f83aa836709440e5895a825f04bc4ad409f84a2027c50041878dee28a4178409f8526256c2b989590732095c4aa8251120601340c388990b4a0a6443c81b1013e1ecc3d687450fe21f4c37b845903662fdc09588b712ba02c46448276813f06fc45b8a73013d0a664ac89551132240c14b86f70fa226cc0e582e512b9061e026806f035a0a640fc805b030e00b214cc7c114e6061c05c427584ea094214bc45906d21942149c9f312b5099e133895a84eb0a5c19142579036256a128c9030046257a11dc56f06bd05ae15e816a83df051c35e8aed0ce22b120e4c04b1681070610881ef16ce08ec1498441058603cc18083591662095a0d7c2cd11f9066e5af84ba830f030406887c082e311dc261411f81a21f8205ec3650b02300c1ff40b7836e06bc03e407382aa08441c9829c80d710541be406781820ea201fc84b1086061c08f40019312233c28e8a990d96260c07388c502e2066c453803f110e02dc0e488df0002257c12889d28003237c0d083f70ac20e4c000873b0e861e244d587790f461d3c1d084e904160e04242829d085500061fb850704c60e4c46f80e7118a06842b0893115ba2194033800100fe0adc035878913562c7c3a7820b053a01cc47c82cd04ea0e845c487730b46289c05e81c10a4909d61c08383085e02f405881c105c101ae3af837106860d22000c50701ce23141fb8561107e0f3437980010ee21ea452c8535005d000641f806b0e4e0f3437983930a0e15843c489ab163e1d3c08a820d11ce00040e08383005e0e92033c3930a0e0fdc2b0806709820624620879b0f3a1e7c3c489ab144e1dd458f81150a6a0e84017838307ea1bca131c2af181107260738b0c81eb0bcc07a40b787fa02dc08388648337039c46286f70b4a1f4451381bf07f505c6325803c807f0f5c01f84130d15055610c817103920e6c13a84f1082a0a64220849307f234a2073c4ef10ca13cc48882ed02aa25d44d780db018e039c01b4173800e031c20d4155930e13bc432891109e605cc1748d0908de055407c8989036a229c57389830592158415985a508aa108c594899312be1f3c1a18393135617bc17d417389e603e44c481b5114e13bc432891101b6031c01b898715ce05245648983140a0d0c2b082b30b4a264c467415589e603e44c48173016e261a07cc4f305da066c0eb81f703fe342417188a712ea10542d789870592115459b826302aa13ac3f887ad02b603e421883e7043231541f74263930e13cc0cd8d09082a0b2421181ff12ea07dc45385af05da0b8c4438263016d066e27984ef10ca244417682e901b6031c01b819b01ce)))) (q (q (ReplayFast.packedGroup 6 0x228a00cc8a3004604d44534017802e0c4c238847504a9005e3aa87510e321fac2368684801b00ec006801910c224340118309130e230400b81df1a1601240bb84f105f601f4029823305d2031c5c281930296104402a833f00ae208c2898b6703e62ebc08740578462021c119807500ae0fa43248baf049a043c35886ab0589015e122851904fa172c312861d15d2188a02ac4110cd209bc32485130a3201d41d78c970675014e024890d0046261c00c8861061223040bb81df002e00340fb81ff16b60b8c0fe81ed067e2b3c20a8be10cd2119c324844d086e1392024c01910c2243418488c10046261c10881930b860ba401b8d1703ee0064430890d061223040ef8023130e005c00681ff16b60b8c20a8049067e29b449980ab048a0b42024c415002e19a4141864906f60efc2c4814f14360bdc07d82bb02da1af201dc01910c2243418488c1009213c401d844112fd0126108821f03260ba201dc01910c2243418488c103be008c4c38017055213c40bb8493067e19a401d89af170a112c20889388077243401189870032218418488c102ee005c0ef833f0cd2228c17d834305fe00342af860b1a1625c403a85a51a52264c5ad82e3089a117c05684e5104205ca006c01910c20864024860b121a008c18489871182005c201843103be13c40bb8343072200341548493087e025c451833f0cd205544b885a50ac2264c226845f09ca12fc05e85d9094a0f54029400d90c224340ef8023130e10c41c8821902ee005c441803b130a0cfc0fb839d078e08c41748971011a02440638b85048e1f5c20884a508a60f24355800c8077218448684310686008c4c3860b036a015433488a302aa25c42d285611326113422f84e500ae114c01d402b80562caa02bc21900ae16042c183fe80af175c1d785d907aa0bfc029cd2f06a101264bf83a304320124278844104662d6c567890d004601e44c340498032009e43084511181006600c897f039e012400c805712fe009c014805312e2228c2f9883712520e4c02c820b04221d3c3de8783163e016c460890d0046261c5978157002e170c0ef846f05d21f5c19f80ef142219a40a78649077e0dea02dc74f0f7a1e0c3db8a270f7e1d142ae83930a0e078416681bf0a6a0b842d8859d013a0f84372823f038d01664868023130e0bac01480490032015c4bf802700a625c445185f3106e280417f82fb00fe013406f83430832075c5ad812900b2164c2d78985067612c44d186c1046d0166166855d07260b740df87a90ea21e24185843b087a0a3c31b84c116760a0202bc97f121a008c4c386c914020b1c202846102c5014e029856f03820bac57287d700961062029c56f0382243401189871402014c037804d058e0bdc11c8a7d15ca055c5088123029e02540d3852d09a1014e2b7890d0046261c50082fd009a0b1c0778ae50471009e4bf88a3121a008c4c3802914da19d40bb835b00e6280406f820b04320b1c013823b12e1009e2ae83930046261c2988c9d069a12dc3f586b90d8228fc4c240198092228c4868023130e00a402c81d700320ad40bb8ae5041608644b885a505b9006602488a3121a17cc02c8023130e00a4500806f009a006400880ef05d60bf453e82190686009c4b881ff0672014c230809e80a7220c00882b30046261c0d083710ec226cc1728157130a1054508866909522fb2013c01101de29f444182eb0416026c00388a303ae0acc41b89290a3a16942ad8209019e048c0c881b706e21d7c3b0876713561bf43998a270f4632dc13482ab131e178402984468033243401189871402013402488a30be601640eb8b5b15ca04a44b8805b0fae0064013808b025602242308431068624340118987140201fc41b85a50566158437b87db0fa21da439a8a2706e20aac13282690342065c11e805681172434011898714020acc0c881b7011610c41a184d68117061c0db405b91462b944b885a5121a04a40118987140201342f981d705662b241a1805b199e06bc3d980b10ed21e34044c18708c1016e4868023130e2b240e6821115ca2804014843507fe177c35686b107861acc45189710b4a01bc48685f303ae0acc2b0808b130a016c04481b109421bdc3ed80cd0e6a0f24134815100a2059a044c1b70111022e32f89ea8113182c02d848b097e1a4c2008a2280b70ce449b40598092016402d4073921a008c4c382b5151205da02dc05b05d61f5c4868023130e342c0bb8029086a28040268235166e022411880930c1601d42898b6700e62bbc23088230b0e06ca044c3c1083e0472039c029140201340bb823104a6144c5b3839315de19c4411858700e614f43c783810e3615e202dc90d0046261c500804d00de228c10882190fae055c07782b5082a0c8c17482fd1422049c0918883067204a41a1814f08f611840c880930d3619cc0c38239092225c44c2815f0a561a6202cc90d0046261c5008029086a012459b804b1146016410c842907d608c44b885590126022c2d2804b001224340ab85c304e600b409484610702078451586f680b30124451805b07ee24342af8029072601fc02580090566008c4c388371252055c2e18129030e25c409780fd0416022402c81231106037c0d0834d0ebe1e6c3e7837109ce26444c78b2901ca05e42cc840680b706dc025805b08c204aa02dc00902ad) (q (ReplayFast.packedGroup 6 0x4a450e812702060bdc14f409582e605543d2406990de008c4438135108601bc05980e90f4a01ac060815c80a70e0c1c0818707ee22142d0855b0a0e02ac07c8687134a1fac3fa82b70f121e8c029842b1622030406880690129014e438880b0816104443c8053169503e62428433085603440358069864a01a2055c2a9033a089411789a5146e05fc242865f01820344215886d02ea1e9204cc86f0046221c09a8297108501fe004813e80df15c44378023110e04d44f9884280d30c0c4354039884e14ea019c3b900d100c601488d0800b00e40028099023600cc48781f5012e21bc0188247120e03f41744031800a026406d80c70f8a0b8c019886f012e07d408d890f00fe00e41238beb120e164c289819b104600c4037409f82ae1c2204cc2e7018e036c002813080ff05a403d812f013201fc1744099800a00e40b5890f03ea182c264809710de283c123809e800b008c00280e680ff036c06383bc80df03f413640318ce62742002c07f0062001426d806f07c901fe04c84db006100e601c8369099501be03f806a8073132c20e80f902ee1074488821b121e06cc464865908ca02ac0d38423018e036c0d780390c9224e41e481d1013e01bc5c241b385de096207cc02301f226220d7c1af036601ac03f82e88367026417441af889606bc01180f8835f104404b8149020d069e07c842307f6108c0d341ad87aa0f6421541a78046195c3228bd9013e31dc47487eb0636240a0d1c25d09b100660dd8018829b053400c419d892600620cdc19d003102fe12e80be815302a400c4193835a00620bbc545003105d613c801882e705d400c4171925600620b6c4690031018e031801882d7270c00c401f803e00620b4c1b50031058e42a801882c32c9400c415f96a2006202ec05d0031055e2df801880c3018400c4155849600620a8c3370031053e13e80188297097419f4133865a0062074c1f9003102ce0f58018813307c400c407f8406006203dc1f70031019e195801880670cc400c402592fe02cc48580ab026a217c4d889f306d215c44b78099117e009403380cd110212444d080b1042228bc2788177023217cc0d689b90031009605980ab026a217c03d89f30ae20ff44b785070ab226c41b4846300662c445f08021085e2c1421684fb0b262cb40038c2d004a05fc0b88019092609f404282f703dd00ce48580ab026a217c03d89f30ae2026445f83fd12de02cc4ac89b106d20e4c2ac8463124a102c18188d91a16280403f804d0256049c0c8847901be220421d849101d21e2c3c7878913661c743cd81d5017600ca04cc0d3013102ce055813510be072c4c040a385ae04cc059840f01461e4c21d412f97ae0062094c457082230ec4e483b706f1000e0ee81e5000504761bc842e82370ccc00c410f90c2026c42640fd840a006207dc3f70b421802074c49103421c3c2718637038a1e6a067c61b0512184a05ec05f118102b61d388c7074102ae4c1802303e9027e4ba809d8046241a04dc0230062219204cc46f07c9025e10d884c812b0ec41dd84b480bf017c00bc135108e118c5ec801681271bac620408b8726045464284b9011501562d08b28802f005c09488ac802f194400b836900bd005e45d8651012e026445f85a10ac2015445488af07ee22b404984b707f6141c04a88ab0cbe09dc1698345178e30343408bcb070a0e0c00b85e105661fac1f087510e420c440e181e6812b22ec1fd8507117e0fdc2d085610cfa02543ce87d116521bdc1548019013621a406683ed02ba2c1427d824e8137124461540958b42289c4d982f907021a1c2428491012a10ca049c651012622b445d8097013222fc1fb85a10ac2015432983fb13b6141c5ed88b70726280c3008b890bbe21a41c086bd019a1fba049c8bb0ca2025c04980998d8a017e02f88ac80ab0154461809917ee231204cc0231159025e46186bf115a008c000405580aa22b2049c8c5117e19642d0809307f502560668868812722fc40c83dd0f9e104418d40559176008c46281db0046231445788130ac21684328865306d21abc1fb83fb13b6141c5ed88b7072618044eb8b8910d20e041c180cd085e10cc205848511c6130402a40918b2616945408018808b0dcc2408044811b1e2420689c508e61772045c3930bba10f420680e3080d0226274846b09cd021e148828c8067141c019829b0a860a3c48b838705021f2425e83e2810b00241a94081873200f203cc00d11b501d624887ae80e706a40b4402f87ee184c14483a7010200bc37983cd01d2278202cc61500b2184a037c6e906361faa02dc3a30c61016604282b880af150c2a3828f041900ee3228411082a110c17480d30292112a00cc03b0032223a01dc845114600ec02b85590ae615c4450889d02c2229c4d8836919d6192c44783f70b42016431b865b00de16841fb85071622104444c839317120e041c1805a80df223c066860110cd016e1fb8891101e10bc2198411090a22644d2839304c60adc25c88e280b316841fb85071122203c3748bcb178e303405a87eb0fe21fd40eb85e70bc20aa43c487ad0f460be41c0838309b6222402c842f0866102c2088485113212e45a54059818203443c383250606222a02bc9f31145015634389a50fd60adc4d582af022a101a029c55f07ee0e4c13180499406178425c403b87fa) (ReplayFast.packedGroup 6 0x207424383df00aa1dbc3c181e9015a10f428685a100910206071808080871154481839303ea108c1fb8463109a024c52c8043021a0202049c42303ea015c049890e80871154481839303ea157c21183f700ae243c231884d090e2964086811300aa1e8c05d401b80361154481807705de0e4c0fa855f08460fdc02b890f11f61dc43ba878913561f4c58f81150086177c2a186130a9214342d38200808707d421183f708c6213402b890f0eea1e7c03a855f08aa240c1c98771135604543c48b1f0ee626cc3a8801b01c2038c03b82ef030a23ec40e8093080e0f8402181a50e2e1cbc3ad818902720d5425b809111c2197c07b831305aa0c5c12140938ee626cc639409181fa041c000401b88aa240c1c981f50abe108c1fb8057121e179c04883c5003502462f387710eea26ac3e98549050e186200dc90708aa240c1c981f50abe108c1fb8057121e118c426821314b20e0400d810901221f3c3ec878913561e8c58f811501760112048c0e5019e164c054408b8bce0c2c3b887cf0426039406783810b261684054890681030654260809280ab20741ef876f0846115448181f50726157c1fb8057121e118c42688fb0f7a1fd43ec87b1022a015463980ad097231b203bc463013d01562af85070b42015417c832f0706022c25c84070f1206543cd8c4080af07d404880810146015c22a80a680af02045ec807700ae22b2051c08100ee22b42118bd900af015c483408180ee02044564077812207d403b8bd9037a11542118903030a0eb41b181590c9101de04881f50146107403b81851206115408040778146086c0648b3704b200cc10c8076814702440fa83e7140a240c0c284ca81232a64327809108462a641108a0501f20e642b889070146052402b80bd0076112c32482e9086e0ddc11189bb0b1213c426181648147088404fc0631099024654c865080af088442682d90a0e07d42ad8063099e042c54c80f9140a240c1c980570f1226ac3a785430416177c0b284b718d210f202bc057044221340fa82d9099e042c54c8a0512060fdc39d87710f5229646678111012229fc4704057844221340fa82d9099e042c54c8a0512060e4c1fb83050a0e156c47d881d03c207940ee809f02a204cc47080a30db61c8c02b87b70f7a26ac3bc87830f9e084c52c8487163e147c212810d0cce178438081e9050a185a04fc0f915321cb404f8694820307d40c2890304f611f40c681690766127408040f193fa03c20bbc1d905f5054e1c083850a3e10cc1678c74820b04a4317402f820a00ba0a5c1530295059e0a984b4802f059c00b415182a2005a0bac1ab002d017602e801681af035c00b40d581aa005a0b9c1b1002d05c619a8016818b031400b40c38186005a065c0cb002d05be25780168287050c00b413d827a005a0b6c69d099105ae34e836682d31a7426240018d7a00020b2c6b50001058e35c800082af1adc000414f8d7600020a2c369000104fe2ff8000826b0d74000413186c20002097c6af000104a62fa8000824f0dfc000411b8d5a0002083c35b0001040e360800081ff1afc00040fd8cea000207cc6690001025615980948007078400140f58cde05ea051c0e10145026e237889680ab158402a4067882a0b22032c033192d018e04781071219018640d83090135011e41b8033106500b62598860803f24a401989248033005c011806309aa01943f08061000229dc00c816d10220d6c02385b7079e007c1e9802c80cb019c077806506ae0d6423c817081d30e5c0a740e780ce005a06dc327002d03662d286f70ac22ae43e840cd97d21a02063c485069501ee03d84da8167127c00b4059852e0162055c12b02461114635409981b2005a04ac0010fb61f643b487a30345021e1c9834c80b300cc01280590002008c231890f07fa28c404a8185120611f407a827a80b3118c0348001004619645ec89070b4231dc3f587f10fe626ac4f387ad0eee008c10d88ad103a0ff42f285070ab62e5c5a982f1010e05e402c406980660092017c3f707262e241c0838500a61a1c4d287eb0fe21fcc3c487750eee00ba029c485092210cc01ec0cd002d000600080e7099a2312000c00100a6039c46f800d006613244d88098800319f446f803d12ea0034000865100d2067c432403d91be039c462800d0ae200f2029c053015602544c340ab81ce026656e8864812b10741a0405380a6261a037c495002d014e4c488df00660094034886508b20514276897500de014c0588099069e23e432f8bcb0066009407388c5107e07940ee82df0129026605b812b024a013407f40958726141c2ad85a11332197c13b87eb070626ac4e2811506e9014e46f84ed12ea01bc2838033004a156c0a285a101ce231441f808503c2077416d805311f2266432f82770fd626ac4e2840d081e10941c9811480a7237c1a78163016e1fec0298790810b156c0b2406f88b20fea029c04b01a2014a034c0e715b9014e0cf812a806f034c06380db006e279200bc88310de008c443813510860ff44378023110e04d4421846300a6060c00b4053813200cc440886f00460fdc037887d110e04d442181cb110a16844f984631362156c283818700d2014c13b852110da1eb433a87f10fa60cbc3438c9113de2ca454e8613019e1f1c24282a90bbe05bc4e480f9012a0024068804b010a))) (q (q (ReplayFast.packedGroup 6 0xfdc28382630726156c01f85950b4600c42428433085a22c41c0840b162a30f425b84dd0bbe18345328000807f0fdc28382630726156c5c48a0307020e0c2f08433090a00c6270807309710086109874f0702082c14e842e800700cc0018069003600764c680788007001c2b08033003602f4003860b00160c0c03c80310372000c2f980fb0039000e1fb8807109e1684166865f133202d45e38c0d0fd61fcc3fa85df055e0dac1b787510eee1e8c18c8311004215f442b81410a0e2f2c06680a100050076186803f003900c607d830300f20ff428384630b4200f458884110062141c2d083f707262e241c080530fcd007607380fd020e01140208431027600740b78c7e801f030c0074041820e0102021c0ff020625fa020c143063d00861fb8c410176184c2be84b880330a94073815f0031006e002807b10c1004e00982e68017006c019800b060e043a005c2ef0016117c230803b01a61224010403b80660c0c05e400b8016006e00d80788017002c177803500370514265400b88c201640068043008202f406986d508de10b4217801b160a002c08b814b016e12ac01d40558c8e02bc158404d824e016a021c07b041d010630888da8077129c09a813f029d002e24d800a801f0354007403380222432003c09d12e200cc45d89070612216c034800700760684020897309220c0c46a8029086a2b8c59b879b0f3a010c4d9855f009628ec477404b820e018c17d80df0416021a003c0331176241c184885b060625c401188d5007a118c4f9800702e605d403e81310691001e0038125025603cc57b804d009608b403e86470692324c3cc401d81ce03f4083801d00aa130a022c10702bd01064838023006622ec184885b12e203fc4d8403b92e2241c01988bb0612016442d40338066241a010c46f004100ce01d806700ae25c402e805904420684019896f12e6124450f82e48077017402b803b12aa00a44b8803312de008c42d8a0501fe05144b98b2d17d500ee4b8803312de017402b80410ec21d9c4d987a300760164172822112e500ee21a8971006625bc011805d00ae216c0cc8149145a00ec01b8be108460b945718973090a03e407f86930c9210dc1f34041886a25c402b803312de0acc02e806b10b606641b88343029210c4516803b05fa0bec01b855f17c2037c10583930846021c1fb87710f361f3c30d8089074e084c4c8859900820112035c97100ae00cc4b782b300ba01640d0837106860bf407785c515921e62031c10705f9017604c805700c60b9c02e80db02e223bc32f8971006601a459682b30136108c22a83f7166e34e4021406380c6019e047885a80c7026423785c502ba25c202ec97302e20b9a02bc00512e10156073813d063d0126012856112e1005609381568027289401b4007800e02e2005c49908c2034c005801500260df408e403580c62182017c1270729006e230803d00de10b2008c01100360fea008c011120e006c5ec401d820e02440a3831c8023004400d865080230124456801d11920b2c0fa8057121e1684283855b00362074008803501ae2c442058411019a240c32c89fd005e06e201ac049115a232416581f500ae243c2d085070ab6006c40e80351622102c20880cd120619644fe8247005e213201ac04900ae243c0fa80d100690046024801d03ea015c48785a10a3a006c00887c500d601545f080c1006b00d44268beb13f9004602488ad003a2324165806d03ea015c48785a10a0e156c28e801b103a004402e80670d022f2c06687f10fe6075c0f0840b0f5a1ddc5f08521052a03741c082a900b200bc215890305e627b40b38119035a0f6c074823080cf007402e88c900da07d402b890f0b42141c2ad851d0036207432b865913fa0fdc24882470d0e269442687f1055200bc3d6890319aa10444f681d70c922f8408c81d10461017602488ad11920b2c0fa8057121e1684283855b0a3a006c40e8067019a195c32f865911c227f402e81d30f5a1d4c3f8802f007a1a1c063890280bb039c02e406788162f8401e81b880bb05540a681430641015600d87c500d603145f04035806605b402c81b8803b006c32881f500ae243c2d085070ab6012445688fb103a0074588840b0822240c1c988e913fa0fdc5c48a0313ae0e041c183850bbe17842198347090a0b3c3ee88e30cbe12dc04888e0803b006c328806d009222b402b890f03ea02c404281e1003a00d406080a5018a213423e8247120623a44fe403580361944024804f0f89007601a801b0ca2015c48781f501a2035c00e884d048e27f463e8121055226fa027c009145e2b240c5819d0326046406e8149009e2f6c038805d025e05ac07381608093006c02b890f03ea086c00280970b520fec12c8a2d17b2019c04d87c5120e02640a4824701e2196454d82070fd5006e231884d00ae108c22a8b370036018c021c03307ce0864218816d02360fba00dc1f508460fdc02b890f08aa240c2af83930036022c021401b83ea108c1fb8463109a1154481810d00362962021c04303ea108c22a890308c6213402b890f0726020403b82ef030a157c1fb88fb00921dc43ba87510f1226ac241879f087610f458f81150bbe01d431f8637081e12dc1f980910e2a1d64470813906aa0c4a024c04303ea108c22a890308c6213402b890f072602042af83f711f6) (ReplayFast.packedGroup 5 0x6c2bf4013856616940d088630ac21bdc1fb89930f9e1f641a187a309ce023c25b8013086209ec0a5804b12b900563058049130a0fdc632400980d2003401a8069130a16bc2bf87f10f5a034c57f846f029603f417484d303ae1804291839f0a4d000e002800f0002002c0038009002a000c07f80f5003200dc00b82e68033289400bc0950ded000e0018860802b01a4001802c8013001400780010016068400380090566034c110828300f217cc1a284d68013001401280690086034c2378009057e110400a8229001a03e40008017148a058c12480aa802f2d6c05f80ed02fa02ba00ac025088208a40c5818102450026069800b01f200940218069001a1b541948015002e171c0328aad071e00240fe807f0056187410e82a102ad005e07c8693002e0ebc4cf812902ad005e07c8693095a0ebc2048104802b0e8c093801502ca267c0c78441009a0f442044005817a0c2408780bd0002002c00380170606001403c401780d20072007c0170066006400f817105ce2894007401f82e22bfa00cc033017a0c2408780bd0066005c110830300f1005e00c8069001a00d400c8069130a0004019806900f2001c005801f008e263457f80db0be60d14169865f0b5e26643f5875106221fc43d68747063204b40658025002e097c0ad83a3024e03ac59b802f0712082c02a80df05e9005e03c898d15fe036c2f9834505a6197c2d789990fd61d44188823f048208f43f887ad0fee1cd43b48319025a1fd40658371032206a40cb82ad002e078c13086dd026e101c24683f107060f2a00bc15b04d20e8c028801702de02cc311843901062cdc10b8457089d006601980010016001c2d282b3003200c403c802901320b9c06d85f30042218c46e85610dee026c4c987cf08aa0d0c4d5895d02ee10c2018c01900660004003800b0052026417380db0be6008418388628043169401040298032000400385a50066002c57f80db0be6123c4c280219332006e3f987770ded006601980010016001c05e830903c2006403c800501b2218a002c18707f900060198001003601e4002805f0612043c1108078803700cc183801b007500661818032800300cc0008309017a0014001c30700f100060018863125a20ec019800b000e261400d806900be0c0c46e802907fa118c4d885070ab60fdc1c982630032068401880210002263c01f8ae3188226443b0876308fe165424284b90e7a1dd40a98a96806300a421a83fd044e0304027811e80030084000401987ee141c4c2826308c624b441d803d003217cc1668021007e00042ca85a30ebe00c4046849680430e4c3cd879f0f1226ac3ba80208003)) (q (ReplayFast.packedGroup 2 0x34c0054003803a2432000c00d000200cc0018009000a002c0078007006d00360068034800300cc000802680230044000c05f00c20002007c0390001002e4d7800080132f6400040078a260002002c5710001000e0ff80018002008c01940018066001400780010016001c00180090b4a0acc00a848f0026) (ReplayFast.packedGroup 0 0x280030002123c00840058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472807 : (runProg 6 (evenMask 217) (s2472807,get4 s2472807 0) p2472807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h58 h59 h60 h64 h84 h89 h92 h96 h100 h106 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472807 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z906 84),Z2052,Z2850⟩,⟨⟨(R u7 Z340 7),Z3976,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1128,(R u101 Z2322 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z541,(R Z4069 u96 96),Z541,Z541⟩,(R (R Z1392 u92 92) u123 123),Z2486,Z3388⟩,⟨⟨(R u71 Z739 71),Z4163,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1712,(R u101 Z2729 101),Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z999 84),(R u106 Z2152 106),Z2890⟩,⟨⟨(R u1 Z405 1),Z4013,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1172 71),Z2365,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z590,Z4093,Z590,Z590⟩,(R Z1498 u89 89),(R Z2562 u58 58),Z3496⟩,⟨Z774,(R (R u36 Z1839 36) u44 44),Z2764,Z3761⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3938,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1032,Z2198,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u106 Z470 106),(R Z4031 u60 60),(R u106 Z470 106),(R u106 Z470 106)⟩,(R u84 Z1220 84),Z2389,Z3292⟩,⟨⟨Z632,Z4123,Z632,Z632⟩,(R Z1552 u96 96),Z2594,Z3568⟩,⟨(R u1 Z814 1),(R u101 (R Z1904 u69 69) 101),Z2790,Z3801⟩⟩,⟨⟨⟨Z290,(R Z3957 u60 60),Z290,Z290⟩,Z1082,(R u106 Z2262 106),(R u57 Z3116 57)⟩,⟨⟨Z497,(R Z4050 u96 96),Z497,Z497⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2456 u44 44) u64 64),Z3324⟩,⟨⟨Z694,Z4147,Z694,Z694⟩,Z1597,(R u36 Z2659 36),Z3615⟩,⟨Z882,(R u37 (R u7 Z1971 7) 37),Z2807,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3896,(R u65 Z22 65),(R u65 Z22 65)⟩,Z915,(R Z2059 u100 100),Z2858⟩,⟨⟨(R u71 Z362 71),Z3999,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),Z2333,Z3186⟩,⟨⟨Z551,(R Z4074 u96 96),Z551,Z551⟩,(R u28 Z1406 28),(R u57 Z2493 57),Z3424⟩,⟨⟨(R u71 Z746 71),Z4167,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u106 Z1755 106),(R u101 Z2738 101),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3925,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1008 84),(R u106 Z2161 106),Z2901⟩,⟨⟨(R u65 Z422 65),Z4017,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1182,Z2369,Z3240⟩,⟨⟨(R Z597 u92 92),(R Z4097 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1533,(R Z2567 u58 58),Z3506⟩,⟨Z778,(R (R u36 Z1844 36) u44 44),Z2768,Z3775⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3943,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1051,(R Z2217 u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z477,(R Z4035 u96 96),Z477,Z477⟩,(R Z1232 u96 96),Z2409,Z3298⟩,⟨⟨Z644,(R Z4127 u60 60),Z644,Z644⟩,Z1560,(R Z2619 u59 59),Z3575⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),Z2794,Z3820⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3962,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1102 u30 30),Z2276,(R u121 Z3132 121)⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2461 u44 44) u64 64),Z3331⟩,⟨⟨Z702,Z4151,Z702,Z702⟩,(R Z1604 u96 96),(R u84 Z2680 84),Z3619⟩,⟨(R Z887 u20 20),(R u101 (R u71 Z1997 71) 101),Z2815,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z945 84),(R u121 (R u106 Z2093 106) 121),Z2875⟩,⟨⟨(R u71 Z367 71),Z4003,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1149 7),Z2345,Z3200⟩,⟨⟨(R u28 Z560 28),(R Z4078 u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,(R Z1469 u30 30),(R u121 Z2519 121),Z3437⟩,⟨Z758,Z1765,Z2748,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3930,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1017 84) u92 92),(R (R u106 Z2168 106) u122 122),Z2910⟩,⟨⟨Z440,Z4021,Z440,Z440⟩,Z1196,(R u106 Z2374 106),Z3252⟩,⟨⟨Z602,Z4101,Z602,Z602⟩,Z1543,Z2579,Z3527⟩,⟨Z795,(R u101 Z1890 101),Z2772,Z3782⟩⟩,⟨⟨⟨Z247,Z3947,Z247,Z247⟩,Z1060,(R Z2222 u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u106 Z481 106),Z4042,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u57 Z1245 57),Z2430,Z3307⟩,⟨⟨(R Z651 u69 69),Z4131,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1568,(R Z2642 u123 123),Z3589⟩,⟨(R u65 Z853 65),(R u101 Z1934 101),Z2798,Z3827⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3966,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1109,(R u37 Z2285 37),(R u121 Z3142 121)⟩,⟨⟨Z523,Z4060,Z523,Z523⟩,(R u28 Z1346 28),Z2466,Z3341⟩,⟨⟨(R u7 Z710 7),(R Z4155 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1630 u30 30) u64 64),(R u84 Z2688 84),Z3652⟩,⟨Z895,(R u36 Z2022 36),Z2830,Z3876⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,(R u84 Z952 84),(R u121 Z2106 121),(R Z2884 u64 64)⟩,⟨⟨Z386,Z4009,Z386,Z386⟩,(R u71 Z1165 71),(R u106 Z2356 106),(R Z3209 u122 122)⟩,⟨⟨Z574,Z4089,Z574,Z574⟩,Z1477,(R u121 Z2532 121),Z3467⟩,⟨Z770,Z1817,Z2757,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u84 Z1022 84) u92 92),(R (R Z2193 u44 44) u59 59),(R u57 Z2925 57)⟩,⟨⟨Z457,Z4027,Z457,Z457⟩,(R Z1203 u20 20),Z2383,(R Z3260 u123 123)⟩,⟨⟨(R Z621 u5 5),Z4119,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1547 u96 96),(R Z2589 u122 122),Z3550⟩,⟨(R Z807 u96 96),(R u101 Z1896 101),Z2783,Z3787⟩⟩,⟨⟨⟨Z284,Z3953,Z284,Z284⟩,(R Z1074 u69 69),Z2255,(R u57 Z3106 57)⟩,⟨⟨(R u106 Z485 106),Z4046,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1288,Z2435,Z3318⟩,⟨⟨Z681,Z4143,Z681,Z681⟩,Z1591,Z2647,Z3610⟩,⟨Z869,(R u101 Z1939 101),Z2802,Z3831⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3972,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1123,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨Z531,Z4064,Z531,Z531⟩,(R (R Z1388 u89 89) u92 92),Z2477,Z3382⟩,⟨⟨(R u7 Z725 7),(R Z4159 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3658⟩,⟨(R u84 Z902 84),(R u36 Z2029 36),Z2839,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3885,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z907,Z2053,Z2855⟩,⟨⟨(R u7 Z341 7),(R Z3977 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1129,Z2325,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z545,(R Z4071 u96 96),Z545,Z545⟩,(R u28 Z1395 28),Z2487,Z3390⟩,⟨⟨(R u71 Z740 71),Z4164,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u36 Z1724 36),(R u101 Z2732 101),Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3920,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1000 84),(R u106 Z2154 106),Z2894⟩,⟨⟨Z410,(R Z4014 u60 60),Z410,Z410⟩,(R u71 Z1174 71),(R u106 Z2366 106),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4094,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1499 u89 89),(R Z2563 u58 58),Z3500⟩,⟨Z775,(R (R u36 Z1840 36) u44 44),Z2765,Z3762⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3939,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1046 u5 5),Z2201,(R u121 Z2939 121)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,(R u84 Z1221 84),Z2392,Z3293⟩,⟨⟨Z635,Z4124,Z635,Z635⟩,Z1553,(R Z2615 u59 59),Z3569⟩,⟨(R u1 Z817 1),Z1905,Z2791,Z3803⟩⟩,⟨⟨⟨Z293,Z3958,Z293,Z293⟩,(R Z1097 u30 30),(R u106 Z2265 106),(R u57 Z3117 57)⟩,⟨⟨Z500,Z4051,Z500,Z500⟩,Z1331,(R (R Z2458 u44 44) u64 64),Z3325⟩,⟨⟨Z696,Z4148,Z696,Z696⟩,Z1598,Z2675,Z3616⟩,⟨Z883,(R u37 (R u7 Z1973 7) 37),Z2808,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3897,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,Z2064,Z2859⟩,⟨⟨(R u71 Z363 71),Z4000,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1141 7),Z2339,Z3187⟩,⟨⟨(R u28 Z552 28),(R Z4075 u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R u28 (R Z1418 u20 20) 28) u60 60),(R u57 Z2499 57),Z3425⟩,⟨(R u71 Z748 71),(R u106 Z1756 106),(R u101 Z2740 101),Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3926,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1009 84),(R (R u106 Z2164 106) u122 122),Z2907⟩,⟨⟨(R u65 Z424 65),Z4018,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,Z2371,Z3241⟩,⟨⟨(R Z598 u92 92),(R Z4098 u60 60),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1534,Z2568,Z3519⟩,⟨Z785,(R u37 Z1876 37),Z2769,Z3776⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3944,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1054,(R Z2219 u123 123),Z3095⟩,⟨⟨Z478,Z4037,Z478,Z478⟩,(R u57 Z1239 57),Z2414,Z3301⟩,⟨⟨(R Z646 u69 69),Z4128,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1562,(R Z2620 u59 59),Z3578⟩,⟨(R u65 Z843 65),Z1931,Z2795,Z3823⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3963,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1103,(R u37 Z2278 37),(R u121 Z3136 121)⟩,⟨⟨Z514,Z4057,Z514,Z514⟩,(R (R Z1339 u89 89) u122 122),Z2462,Z3333⟩,⟨⟨Z703,Z4152,Z703,Z703⟩,(R u28 Z1611 28),(R u84 Z2682 84),Z3620⟩,⟨(R u84 Z891 84),(R u101 (R u71 Z1999 71) 101),Z2817,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3903,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z947 84),(R u121 (R u106 Z2096 106) 121),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4004,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),Z2349,(R Z3205 u122 122)⟩,⟨⟨(R u28 Z563 28),Z4084,(R u28 Z563 28),(R u28 Z563 28)⟩,(R Z1470 u30 30),(R u121 Z2523 121),Z3443⟩,⟨Z764,(R u36 Z1773 36),Z2753,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3931,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1018 84) u92 92),(R (R u106 Z2169 106) u122 122),Z2911⟩,⟨⟨Z441,Z4023,Z441,Z441⟩,Z1197,Z2375,Z3257⟩,⟨⟨Z605,Z4102,Z605,Z605⟩,Z1544,Z2583,Z3528⟩,⟨Z797,(R u101 Z1891 101),Z2776,Z3783⟩⟩,⟨⟨⟨Z264,Z3949,Z264,Z264⟩,Z1067,(R u106 Z2250 106),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u106 Z482 106),Z4043,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u57 Z1248 57),Z2432,(R Z3314 u96 96)⟩,⟨⟨Z652,Z4140,Z652,Z652⟩,Z1569,(R Z2644 u123 123),Z3591⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),Z2799,Z3828⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3967,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1117,(R u37 Z2290 37),(R u121 Z3143 121)⟩,⟨⟨Z525,Z4061,Z525,Z525⟩,(R u28 Z1349 28),Z2468,Z3351⟩,⟨⟨(R u7 Z716 7),Z4156,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u37 (R u1 Z1666 1) 37),(R u84 Z2691 84),Z3653⟩,⟨Z897,(R u36 Z2023 36),Z2833,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,(R u106 Z2144 106),(R Z2885 u64 64)⟩,⟨⟨Z387,Z4010,Z387,Z387⟩,(R u71 Z1167 71),Z2358,(R Z3210 u122 122)⟩,⟨⟨Z576,Z4090,Z576,Z576⟩,(R Z1494 u89 89),Z2537,Z3477⟩,⟨Z771,(R u36 Z1819 36),Z2758,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,(R (R Z2194 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R Z462 u42 42),Z4028,(R Z462 u42 42),(R Z462 u42 42)⟩,(R Z1205 u20 20),Z2385,(R Z3262 u123 123)⟩,⟨⟨Z626,Z4120,Z626,Z626⟩,(R Z1548 u96 96),(R Z2591 u122 122),Z3563⟩,⟨(R Z808 u96 96),(R u101 Z1898 101),Z2784,Z3789⟩⟩,⟨⟨⟨Z285,Z3954,Z285,Z285⟩,(R Z1075 u69 69),Z2256,(R u57 Z3110 57)⟩,⟨⟨(R u106 Z486 106),(R Z4047 u60 60),(R u106 Z486 106),(R u106 Z486 106)⟩,(R u28 Z1290 28),Z2437,Z3319⟩,⟨⟨Z682,(R Z4144 u60 60),Z682,Z682⟩,Z1592,Z2648,Z3612⟩,⟨Z871,(R u101 Z1940 101),Z2803,Z3832⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3973,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1124,(R u101 Z2311 101),Z3155⟩,⟨⟨Z535,(R Z4065 u96 96),Z535,Z535⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2482,Z3384⟩,⟨⟨Z728,Z4160,Z728,Z728⟩,(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z3661⟩,⟨(R u84 Z903 84),(R u36 Z2030 36),Z2843,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,Z908,Z2057,Z2856⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1132 7),Z2329,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z546,(R Z4072 u96 96),Z546,Z546⟩,(R u28 Z1397 28),Z2488,Z3410⟩,⟨⟨(R u71 Z742 71),(R Z4165 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u36 Z1728 36),(R u101 Z2734 101),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1003 84),(R u106 Z2156 106),Z2896⟩,⟨⟨(R u65 Z415 65),Z4015,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),(R u106 Z2367 106),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z595 u92 92),Z4095,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1531,(R Z2565 u58 58),Z3501⟩,⟨Z776,(R (R u36 Z1842 36) u44 44),Z2766,Z3763⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3941,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1049 u5 5),Z2203,(R u121 Z2940 121)⟩,⟨⟨(R u106 Z473 106),Z4033,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1224,Z2394,Z3295⟩,⟨⟨Z637,Z4125,Z637,Z637⟩,Z1554,(R Z2616 u59 59),Z3570⟩,⟨(R u1 Z823 1),(R u37 Z1907 37),Z2792,Z3806⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3959,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1098 u30 30),Z2268,(R u57 Z3118 57)⟩,⟨⟨Z503,Z4052,Z503,Z503⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2459 u64 64),Z3327⟩,⟨⟨Z699,Z4149,Z699,Z699⟩,(R Z1600 u96 96),(R u84 Z2677 84),Z3617⟩,⟨Z884,(R u37 (R u7 Z1974 7) 37),Z2811,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z938 u20 20),(R u57 Z2076 57),Z2863⟩,⟨⟨(R u71 Z365 71),Z4001,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1146 7),Z2343,Z3188⟩,⟨⟨(R u28 Z554 28),(R (R Z4076 u60 60) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,Z1447,(R u57 Z2503 57),Z3427⟩,⟨(R u71 Z749 71),(R u106 Z1758 106),(R u101 Z2742 101),Z3719⟩⟩,⟨⟨⟨Z87,Z3928,Z87,Z87⟩,(R u84 Z1012 84),(R (R u106 Z2166 106) u122 122),Z2908⟩,⟨⟨(R u65 Z428 65),(R Z4019 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1186,(R u106 Z2372 106),Z3246⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,Z1535,Z2574,Z3524⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),Z2770,Z3778⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3945 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1056,(R Z2220 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u106 Z479 106),Z4039,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u57 Z1242 57),Z2415,Z3302⟩,⟨⟨(R Z647 u69 69),Z4129,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1563,Z2632,Z3579⟩,⟨(R u65 Z847 65),(R u101 Z1932 101),Z2796,Z3824⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3964,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1104,(R u37 Z2281 37),(R u121 Z3137 121)⟩,⟨⟨Z520,Z4058,Z520,Z520⟩,(R (R Z1340 u92 92) u122 122),Z2464,Z3335⟩,⟨⟨Z704,Z4153,Z704,Z704⟩,(R u28 Z1612 28),Z2684,Z3635⟩,⟨(R u84 Z892 84),(R u101 (R u71 Z2000 71) 101),Z2824,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3904,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z948 84),(R u121 (R u106 Z2100 106) 121),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4006,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),(R Z2351 u42 42),(R Z3206 u122 122)⟩,⟨⟨(R Z568 u44 44),Z4087,(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1471 u30 30),(R u121 Z2525 121),Z3446⟩,⟨Z765,(R Z1813 u100 100),Z2754,Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3932,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u84 Z1020 84) u92 92),Z2170,(R u57 Z2923 57)⟩,⟨⟨Z446,Z4024,Z446,Z446⟩,Z1198,Z2379,(R Z3258 u123 123)⟩,⟨⟨Z609,Z4116,Z609,Z609⟩,Z1545,Z2586,Z3534⟩,⟨Z799,(R u101 Z1892 101),Z2780,Z3784⟩⟩,⟨⟨⟨Z267,Z3950,Z267,Z267⟩,(R Z1072 u69 69),(R u106 Z2252 106),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z483,Z4044,Z483,Z483⟩,(R u57 Z1253 57),Z2433,(R Z3315 u96 96)⟩,⟨⟨Z653,Z4141,Z653,Z653⟩,Z1578,(R Z2645 u123 123),Z3593⟩,⟨(R Z859 u89 89),(R u101 Z1937 101),Z2800,Z3829⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3969,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1121,(R u37 Z2294 37),(R u121 Z3144 121)⟩,⟨⟨Z526,(R Z4062 u60 60),Z526,Z526⟩,(R Z1367 u59 59),Z2471,Z3353⟩,⟨⟨(R u7 Z720 7),Z4157,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2694 u100 100),Z3654⟩,⟨Z899,Z2025,Z2834,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3909 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u106 Z2145 106),Z2886⟩,⟨⟨(R u1 Z389 1),Z4011,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),(R u106 Z2361 106),Z3211⟩,⟨⟨Z581,Z4091,Z581,Z581⟩,(R Z1495 u89 89),Z2541,Z3486⟩,⟨Z772,(R u36 Z1824 36),Z2760,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1025,(R (R Z2195 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z467,Z4029,Z467,Z467⟩,(R u84 Z1209 84),Z2386,(R Z3263 u123 123)⟩,⟨⟨Z628,Z4121,Z628,Z628⟩,(R Z1549 u96 96),(R Z2592 u122 122),Z3564⟩,⟨(R Z810 u96 96),(R u101 Z1899 101),Z2786,Z3791⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,Z1076,Z2259,(R u57 Z3111 57)⟩,⟨⟨Z487,Z4048,Z487,Z487⟩,(R u28 Z1291 28),Z2439,Z3321⟩,⟨⟨Z685,Z4145,Z685,Z685⟩,Z1594,(R u36 Z2650 36),Z3613⟩,⟨Z873,Z1957,Z2805,Z3833⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3974,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,(R u101 Z2317 101),Z3158⟩,⟨⟨Z538,(R Z4066 u96 96),Z538,Z538⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2483,Z3385⟩,⟨⟨(R u71 Z733 71),Z4161,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3663⟩,⟨(R u84 Z904 84),Z2031,Z2845,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,Z910,(R Z2058 u100 100),Z2857⟩,⟨⟨(R u71 Z361 71),Z3979,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1135 7),Z2332,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u28 Z549 28),(R Z4073 u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1400 28),(R u57 Z2490 57),Z3415⟩,⟨⟨(R u71 Z745 71),(R Z4166 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1737 u42 42),(R u101 Z2736 101),Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3924,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1006 84),(R u106 Z2158 106),Z2900⟩,⟨⟨(R u65 Z418 65),Z4016,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,(R u106 Z2368 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z596 u92 92),Z4096,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1532,(R Z2566 u58 58),Z3505⟩,⟨Z777,(R (R u36 Z1843 36) u44 44),Z2767,Z3764⟩⟩,⟨⟨⟨Z178,Z3942,Z178,Z178⟩,Z1050,Z2205,(R u121 Z2942 121)⟩,⟨⟨(R u106 Z476 106),Z4034,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u84 Z1227 84),Z2401,Z3296⟩,⟨⟨Z638,(R Z4126 u60 60),Z638,Z638⟩,Z1557,(R Z2618 u59 59),Z3572⟩,⟨Z833,(R u37 Z1912 37),Z2793,Z3816⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3961,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1100 u30 30),(R Z2274 u100 100),(R u57 Z3123 57)⟩,⟨⟨Z506,Z4054,Z506,Z506⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3328⟩,⟨⟨Z700,(R Z4150 u60 60),Z700,Z700⟩,(R Z1603 u96 96),Z2678,Z3618⟩,⟨(R Z885 u20 20),(R u101 (R u71 Z1988 71) 101),Z2813,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z940 u20 20),(R u57 Z2080 57),Z2869⟩,⟨⟨(R u71 Z366 71),(R Z4002 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1148 7),Z2344,Z3199⟩,⟨⟨(R u28 Z558 28),(R Z4077 u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,(R Z1468 u30 30),(R u121 Z2516 121),Z3433⟩,⟨(R u71 Z751 71),(R Z1761 u100 100),(R u101 Z2745 101),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1015 84),(R (R u106 Z2167 106) u122 122),Z2909⟩,⟨⟨(R Z436 u89 89),Z4020,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1191,(R u106 Z2373 106),Z3247⟩,⟨⟨Z600,Z4100,Z600,Z600⟩,Z1536,Z2577,Z3525⟩,⟨Z791,(R u101 Z1889 101),Z2771,Z3780⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3946,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1058,(R Z2221 u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z480,Z4040,Z480,Z480⟩,(R u57 Z1244 57),Z2420,Z3304⟩,⟨⟨(R Z649 u69 69),Z4130,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1566,(R Z2641 u123 123),Z3583⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z2797,Z3826⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3965 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1107,(R u37 Z2284 37),(R u121 Z3138 121)⟩,⟨⟨Z522,Z4059,Z522,Z522⟩,Z1341,Z2465,Z3339⟩,⟨⟨Z705,Z4154,Z705,Z705⟩,(R u28 Z1623 28),(R u84 Z2686 84),Z3641⟩,⟨(R u84 Z894 84),Z2011,Z2829,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z950 84),(R u121 Z2102 121),Z2882⟩,⟨⟨(R u71 Z370 71),Z4007,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),(R Z2354 u42 42),(R Z3207 u122 122)⟩,⟨⟨Z573,Z4088,Z573,Z573⟩,Z1475,(R u121 Z2529 121),Z3449⟩,⟨Z768,(R Z1814 u100 100),Z2755,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u84 Z1021 84) u92 92),(R (R Z2191 u44 44) u59 59),(R u57 Z2924 57)⟩,⟨⟨Z452,Z4026,Z452,Z452⟩,Z1202,Z2382,(R Z3259 u123 123)⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,Z1546,(R Z2588 u122 122),Z3545⟩,⟨Z802,(R u101 Z1895 101),Z2781,Z3786⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3952,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1073 u69 69),(R u106 Z2253 106),Z3105⟩,⟨⟨(R u106 Z484 106),Z4045,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u57 Z1254 57),Z2434,Z3317⟩,⟨⟨Z659,Z4142,Z659,Z659⟩,Z1590,(R Z2646 u123 123),Z3596⟩,⟨Z864,(R u101 Z1938 101),Z2801,Z3830⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3970,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1122,(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,Z1384,Z2476,Z3372⟩,⟨⟨(R u7 Z722 7),Z4158,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2700,Z3656⟩,⟨(R u84 Z901 84),(R u36 Z2028 36),Z2837,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3910 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z997 84),(R u106 Z2148 106),Z2887⟩,⟨⟨(R u1 Z398 1),Z4012,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1171 71),(R u106 Z2362 106),Z3231⟩,⟨⟨Z583,Z4092,Z583,Z583⟩,(R Z1496 u89 89),Z2560,Z3488⟩,⟨Z773,(R u36 Z1830 36),Z2762,Z3760⟩⟩,⟨⟨⟨Z141,Z3937,Z141,Z141⟩,Z1028,(R Z2196 u59 59),(R u57 Z2928 57)⟩,⟨⟨Z469,Z4030,Z469,Z469⟩,(R u84 Z1215 84),Z2388,Z3291⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,(R Z1550 u96 96),(R Z2593 u122 122),Z3566⟩,⟨Z811,(R u101 Z1901 101),Z2788,Z3792⟩⟩,⟨⟨⟨Z289,Z3956,Z289,Z289⟩,Z1077,(R u106 Z2261 106),(R u57 Z3112 57)⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,Z1296,Z2450,Z3322⟩,⟨⟨Z688,Z4146,Z688,Z688⟩,Z1595,(R u36 Z2653 36),Z3614⟩,⟨Z881,(R u37 (R u7 Z1962 7) 37),Z2806,Z3837⟩⟩,⟨⟨⟨Z334,Z3975,Z334,Z334⟩,Z1126,(R u101 Z2320 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z540,(R Z4068 u96 96),Z540,Z540⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2485,Z3386⟩,⟨⟨(R u71 Z736 71),(R Z4162 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2722,Z3665⟩,⟨(R u84 Z905 84),Z2051,Z2847,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472807 ok2472807)
