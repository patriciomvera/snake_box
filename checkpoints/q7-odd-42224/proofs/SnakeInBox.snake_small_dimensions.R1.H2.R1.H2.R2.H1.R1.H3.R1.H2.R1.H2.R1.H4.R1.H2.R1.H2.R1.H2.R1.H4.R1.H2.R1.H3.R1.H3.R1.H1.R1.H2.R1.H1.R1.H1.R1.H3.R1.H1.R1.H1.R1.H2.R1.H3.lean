import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2438475 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138553498501216) (lf 155653) (lf 155653)) (lf 6641602578041397330052) (lf 5436448841) (lf 1126035161941164210)) (node (lf 918820095555379332) (lf 7449485359) (lf 119311307448473) (lf 3195163)) (node (lf 118208171548823) (lf 4501275802401721630746) (lf 53332690001951) (lf 3219847)) (node (lf 10805829787) (lf 1630279) (lf 128108608659657) (lf 13892943916))) (node (node (lf 1409359877) (lf 1035923583015338118) (lf 6107619411) (lf 16846119099)) (node (lf 1140957193) (lf 26941189365801) (lf 14832853147) (lf 3162411)) (node (lf 972878684850667656) (lf 1564735) (lf 53332488618016) (lf 16912539772)) (node (lf 10625473221738958618640) (lf 43985364615176) (lf 876645) (lf 15436513382))) (node (node (lf 1122313) (lf 32438613270563) (lf 46734747664404) (lf 8188051518)) (node (lf 1543675923) (lf 1466419) (lf 68725987057741) (lf 3342661)) (node (lf 102815008776339) (lf 17248493729) (lf 15772459235) (lf 92369446043676)) (node (lf 6644129827) (lf 1794253) (lf 7449960551) (lf 14362894422))) (node (node (lf 110512261111941) (lf 33538124898341) (lf 135804250415255) (lf 3178761)) (node (lf 46731190542357) (lf 12349513892) (lf 123709890928845) (lf 3178845)) (node (lf 121506572230797) (lf 55531042086981) (lf 1892455) (lf 102265856147496)) (node (lf 95119098552483) (lf 14027432133) (lf 1007699) (lf 15302516836)))) (node (node (node (lf 1106053) (lf 56627600613411) (lf 5436416017) (lf 1024123)) (node (lf 385055) (lf 7449600047) (lf 1008925627771322520) (lf 3178785)) (node (lf 18143619768341) (lf 1126004372998078618) (lf 6376054815) (lf 11543830572)) (node (lf 12819095707) (lf 1468229559387799623) (lf 128108541542600) (lf 125355869110316))) (node (node (lf 2483200005) (lf 26940786647049) (lf 14430150867) (lf 8389369917)) (node (lf 5435957257) (lf 3288703017) (lf 16846119067) (lf 3326251)) (node (lf 32437539397651) (lf 4228341807) (lf 9445746397716005191840) (lf 12080840728)) (node (lf 15100813471) (lf 128107132035269) (lf 8389484589) (lf 12482895930))) (node (node (lf 40134925950981) (lf 102816082665643) (lf 990910679573217476) (lf 17249042656)) (node (lf 3422740499) (lf 3959840803) (lf 51132995575837) (lf 3162443)) (node (lf 981886983952621714) (lf 140750240481440) (lf 1876069) (lf 13087506460)) (node (lf 12013838499) (lf 1794243) (lf 909359) (lf 16913031292))) (node (node (lf 110512261243017) (lf 4094009381) (lf 9076798002144061571222) (lf 3244301)) (node (lf 10182981046450943836164) (lf 4161159206) (lf 123709890863261) (lf 3244383)) (node (lf 120956816408716) (lf 11953940565911115702276) (lf 61029808136231) (lf 13892911144)) (node (lf 125905692565667) (lf 14832738445) (lf 679987) (lf 16913129596)))) (node (node (node (lf 1204359) (lf 6912532515) (lf 123709085524113) (lf 1007707)) (node (lf 1302673) (lf 16040468655) (lf 6241869851) (lf 3326241)) (node (lf 17593863946260) (lf 68723570860077) (lf 1004422578034032798) (lf 13422878792)) (node (lf 1318945) (lf 8486466157489704943750) (lf 909419) (lf 1597620))) (node (node (lf 11074117765) (lf 26391030841352) (lf 14430134419) (lf 140754468946140)) (node (lf 2951695242168969035784) (lf 97318524526761) (lf 68725987057755) (lf 3195197)) (node (lf 10404224882845128286226) (lf 12819325103) (lf 1859683) (lf 10201194520)) (node (lf 10805780625) (lf 8560262138234951729288) (lf 1024077) (lf 123157785346106))) (node (node (lf 40134926082057) (lf 129205167038635) (lf 120960776315076) (lf 3219847)) (node (lf 12013723795) (lf 12148170899) (lf 105181121531399715726917660) (lf 3293515)) (node (lf 33537051025429) (lf 1728707) (lf 55531914428452) (lf 116558702215196)) (node (lf 1351717) (lf 1679437) (lf 7449927727) (lf 126457259802696))) (node (node (lf 15944059559941) (lf 95119232770189) (lf 123709622509781) (lf 3260687)) (node (lf 47830433718291) (lf 12416622761) (lf 139103053717661) (lf 3228003)) (node (lf 4228128799) (lf 125908377215173) (lf 60480052314150) (lf 125355600674856)) (node (lf 125905692598437) (lf 778319) (lf 2023635) (lf 126458065109076)))) (node (node (node (lf 1597603) (lf 127004935774371) (lf 1728595) (lf 16980599019)) (node (lf 1695903) (lf 12819226791) (lf 4501428942933745877018) (lf 3326245)) (node (lf 119309428007063) (lf 1423205656064114732) (lf 53332622934096) (lf 14362402902)) (node (lf 18143888220177) (lf 44535120437257) (lf 16846282987) (lf 14228553812))) (node (node (lf 1122439) (lf 8560118005452542083208) (lf 46734814781461) (lf 8255168575)) (node (lf 14026940553) (lf 97318390276241) (lf 68725718605853) (lf 3350935)) (node (lf 102815008792731) (lf 12819308705) (lf 7181492323) (lf 123155503644696)) (node (lf 2617548835) (lf 876635) (lf 8389435437) (lf 13423370312))) (node (node (lf 92918464454789) (lf 1053937981860438178) (lf 51682885648454) (lf 3285391)) (node (lf 15944596496403) (lf 101167217918116) (lf 123709890977949) (lf 3342673)) (node (lf 51131384569877) (lf 55530505183301) (lf 1044961022799544484) (lf 126454307012636)) (node (lf 55528357437477) (lf 6241755205) (lf 7449747505) (lf 14362992726))) (node (node (lf 95118293082253) (lf 95119165653132) (lf 123709622509721) (lf 3211543)) (node (lf 5838659603) (lf 101716906541208) (lf 53332690034775) (lf 3195245)) (node (lf 4228112407) (lf 125908377182341) (lf 8781695141208057757862) (lf 102266124582956)) (node (lf 99517413499013) (lf 1827023) (lf 2056371) (lf 126458199326806))))) (node (node (node (node (node (lf 286725) (lf 126459138850916) (lf 286725) (lf 286725)) (lf 8412490009117514285188) (lf 6510223437) (lf 16577781975)) (node (lf 918828891648401540) (lf 7449468971) (lf 123709622395033) (lf 3244315)) (node (lf 711652314142883974) (lf 4501284809600976371738) (lf 6510338079) (lf 10201653272)) (node (lf 10805829783) (lf 56630687899719) (lf 128108608659625) (lf 116559775957036))) (node (node (lf 2483101701) (lf 1384489) (lf 5839151123) (lf 2072701)) (node (lf 2214731789) (lf 3288719405) (lf 14967070931) (lf 3195179)) (node (lf 7969822190145161576584) (lf 4228341807) (lf 123709890961617) (lf 85772107743256)) (node (lf 10625756950164884652048) (lf 119310502125765) (lf 1024107) (lf 16912908412))) (node (node (lf 22541129293829) (lf 10994736874783114616866) (lf 414377900465750036) (lf 7382745150)) (node (lf 1812111379) (lf 483379) (lf 53332555702301) (lf 3211591)) (node (lf 120409073901723) (lf 104465954111648) (lf 15369789603) (lf 94568469331996)) (node (lf 3615787041520735256611) (lf 1925325) (lf 909419) (lf 15033983072))) (node (node (lf 92919001391241) (lf 3020251173) (lf 135804653068439) (lf 3211529)) (node (lf 46730922074117) (lf 4228276263) (lf 139103322218709) (lf 3277149)) (node (lf 87971467575436) (lf 55531042021381) (lf 61029808365639) (lf 13087604776)) (node (lf 99517145063587) (lf 14027432077) (lf 1007667) (lf 15435874383)))) (node (node (node (lf 1204357) (lf 3154452519) (lf 6510223377) (lf 8389615707)) (node (lf 647215) (lf 11879702699) (lf 1794139) (lf 3211553)) (node (lf 13745439023113) (lf 1126004372998013082) (lf 105784551419033653416149022) (lf 1474695)) (node (lf 14966579355) (lf 127008023060679) (lf 128108541313192) (lf 126455380754476))) (node (node (lf 4630683653) (lf 216195324652584968) (lf 14698586323) (lf 68727664771132)) (node (lf 3288604689) (lf 3288702993) (lf 9224371956933029675162) (lf 3178801)) (node (lf 50031738724379) (lf 4228341791) (lf 9445746397716005126304) (lf 102264782405656)) (node (lf 10805813401) (lf 128107668906181) (lf 1024101) (lf 13893058618))) (node (node (lf 22541666230281) (lf 129204361732267) (lf 120960776315090) (lf 3162371)) (node (lf 5570256915) (lf 3959840787) (lf 68725718556701) (lf 3195211)) (node (lf 1286173) (lf 140749837828256) (lf 6778806309) (lf 109961632350236)) (node (lf 11476983971) (lf 1925315) (lf 7449960551) (lf 116561655005256))) (node (node (lf 7379382255801213173892) (lf 2213825486369090469900) (lf 9076770979996205891734) (lf 3162383)) (node (lf 1237015) (lf 4161159190) (lf 139103322218653) (lf 3277151)) (node (lf 120957017759884) (lf 117111747322053) (lf 60480052543558) (lf 116559507521576)) (node (lf 125906229436579) (lf 1695823) (lf 67076786634802) (lf 117661971955796)))) (node (node (node (lf 1335431) (lf 6912598055) (lf 1008921229322191048) (lf 1007675)) (node (lf 1302663) (lf 11745452199) (lf 6376087635) (lf 3178789)) (node (lf 13745371906056) (lf 68723570860061) (lf 1843297) (lf 1105999)) (node (lf 18144022470681) (lf 1646665) (lf 876587) (lf 13423247432))) (node (node (lf 13221601413) (lf 26391030824968) (lf 14698569875) (lf 16980590812)) (node (lf 10805715085) (lf 11879702701) (lf 53332555816989) (lf 3244349)) (node (lf 10404368998033204142098) (lf 12819325087) (lf 6913040483) (lf 13892780056)) (node (lf 15100813465) (lf 8560262142083443769480) (lf 1024045) (lf 125356808634426))) (node (node (lf 9740061028098951421956) (lf 102816082649251) (lf 1761367) (lf 3227907)) (node (lf 12013756563) (lf 12550824099) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 33537319477269) (lf 1859779) (lf 128108474179749) (lf 117658213859356)) (node (lf 24741763391523) (lf 5436448837) (lf 131407344681134) (lf 138551887888456))) (node (node (lf 42334217707533) (lf 792728653582860428) (lf 119311441764553) (lf 3293455)) (node (lf 2080579607) (lf 12416622745) (lf 139103053652125) (lf 3309923)) (node (lf 6375612447) (lf 117111478853765) (lf 135805726957799) (lf 126455112319016)) (node (lf 99517145063557) (lf 909391) (lf 2023603) (lf 138552693194836)))) (node (node (node (lf 873787397950718084) (lf 127005338443943) (lf 5839167571) (lf 16980599003)) (node (lf 1695919) (lf 16040452263) (lf 14967087323) (lf 3211559)) (node (lf 828750302635278472) (lf 1423205656064114716) (lf 53332622934048) (lf 15033491552)) (node (lf 53328528777241) (lf 43985364631620) (lf 16040943787) (lf 14362771542))) (node (node (lf 1237127) (lf 8560118009301034123400) (lf 51132995510293) (lf 7449862207)) (node (lf 11879587985) (lf 11879686289) (lf 53332555767885) (lf 3178821)) (node (lf 102814874558611) (lf 17248542905) (lf 6913024035) (lf 125354526933016)) (node (lf 6644080675) (lf 1486246157188972620) (lf 8389238829) (lf 1597519))) (node (node (lf 110510650499205) (lf 1053944579064422562) (lf 51682885648406) (lf 3293443)) (node (lf 46730922074131) (lf 12349513906) (lf 139103053766869) (lf 3195219)) (node (lf 3394345040695296950284) (lf 55531042054213) (lf 1044961022799544484) (lf 138548935098396)) (node (lf 55528088969221) (lf 630853) (lf 663601) (lf 15033172047))) (node (node (lf 112711552868493) (lf 96768634421388) (lf 119311441666201) (lf 3227927)) (node (lf 5838725143) (lf 1531963) (lf 6510338139) (lf 3285391)) (node (lf 6375596055) (lf 7822338331541218279556) (lf 9076843046387410583718) (lf 13087637548)) (node (lf 125906229502117) (lf 1958095) (lf 1859795) (lf 138552827412566))))) (node (node (node (node (node (lf 286739) (lf 138553766936676) (lf 286739) (lf 286739)) (lf 1368103) (lf 6510223433) (lf 16577773782)) (node (lf 253969) (lf 4228243495) (lf 977398781112287384) (lf 3277083)) (node (lf 963857191810515078) (lf 855786745484361882) (lf 6376087639) (lf 10470088732)) (node (lf 12819112095) (lf 1468220762757857351) (lf 128108608430249) (lf 117659287601196))) (node (node (lf 4630585349) (lf 26940786663461) (lf 6107586579) (lf 8389615709)) (node (lf 2214731785) (lf 3288719401) (lf 16846151899) (lf 3244331)) (node (lf 972878685320454280) (lf 4228341791) (lf 141302345441489) (lf 92369177608216)) (node (lf 10805829789) (lf 128107668906183) (lf 876589) (lf 13087752250))) (node (node (lf 22541666164741) (lf 10994736881380318609451) (lf 50583239688212) (lf 67077592039486)) (node (lf 3422724115) (lf 417827) (lf 68725987057693) (lf 3227975)) (node (lf 120409073868947) (lf 140750240546992) (lf 15772475619) (lf 12080873500)) (node (lf 11208532131) (lf 1794255) (lf 909415) (lf 15302418532))) (node (node (lf 110511187435657) (lf 4094009387) (lf 9076798002144061571270) (lf 3326217)) (node (lf 46731190509573) (lf 4228276247) (lf 123709890928797) (lf 3162463)) (node (lf 120957017759898) (lf 11953868503918762827780) (lf 61029808365607) (lf 109962437656616)) (node (lf 125905424130211) (lf 14832738501) (lf 811091) (lf 15436734566)))) (node (node (node (lf 1335429) (lf 56628003282983) (lf 101553310987325458780586000) (lf 8389615675)) (node (lf 1216014783430770704) (lf 11879702695) (lf 6376104027) (lf 3244321)) (node (lf 18143619768329) (lf 1126002723126591642) (lf 123710025195735) (lf 12483354682)) (node (lf 12819095703) (lf 7896134315035445444742) (lf 128108407095464) (lf 138550008840236))) (node (node (lf 4630814725) (lf 26391030841380) (lf 14295916691) (lf 141304224768221)) (node (lf 5436088337) (lf 3288670225) (lf 1810525) (lf 3211569)) (node (lf 50031738740763) (lf 516143) (lf 9445746397715736690848) (lf 13087473688)) (node (lf 10805813393) (lf 128107668971721) (lf 827469) (lf 116560715481146))) (node (node (lf 40133852274697) (lf 102815948431523) (lf 118761551708356) (lf 3187075)) (node (lf 3025491222364862709779) (lf 12550840499) (lf 68725718491165) (lf 3244363)) (node (lf 18143888236565) (lf 1614019) (lf 55531981545509) (lf 10469629980)) (node (lf 15235113123) (lf 1925339) (lf 61030076833839) (lf 117661166649416))) (node (node (lf 7379454313395251101828) (lf 97318390292645) (lf 9076798002144061472918) (lf 3211535)) (node (lf 17044108140563) (lf 3355754518) (lf 139103053717709) (lf 3318163)) (node (lf 2214846491) (lf 125907840344261) (lf 60480052543526) (lf 117659019165736)) (node (lf 99517413531813) (lf 663631) (lf 2056439) (lf 123159530176596)))) (node (node (node (lf 1335443) (lf 10847144907794660253730) (lf 941365585509941392) (lf 8255266875)) (node (lf 1433735) (lf 12819226795) (lf 6376087579) (lf 3227941)) (node (lf 17593863946248) (lf 68723570745373) (lf 53332690051105) (lf 1695879)) (node (lf 53328528793629) (lf 40136939708425) (lf 7449960547) (lf 1474639))) (node (node (lf 13221798021) (lf 6789194545579406164104) (lf 1744981) (lf 17181941980)) (node (lf 14026940557) (lf 11879702697) (lf 68725718605909) (lf 3277117)) (node (lf 10404369013426501148690) (lf 105015844126878) (lf 7181475939) (lf 116558433779736)) (node (lf 15100813457) (lf 745549) (lf 630829) (lf 126456320278586))) (node (node (lf 9740205143287027277828) (lf 129205167055019) (lf 47834326425623) (lf 3252619)) (node (lf 14161240211) (lf 12550824083) (lf 123709890978005) (lf 3178833)) (node (lf 51129505521685) (lf 1613893) (lf 127558718603460) (lf 123155772080156)) (node (lf 55528088969251) (lf 6241787981) (lf 909393) (lf 14227767375))) (node (node (lf 9887797112474236461060) (lf 96768634470564) (lf 119311441764505) (lf 3326223)) (node (lf 5838675991) (lf 101716973658265) (lf 9298167940976811344076) (lf 3342691)) (node (lf 2080595991) (lf 125907571875973) (lf 9076870068535266394310) (lf 138549740404776)) (node (lf 125906229469349) (lf 1712335) (lf 2056419) (lf 123159664394326)))) (node (node (node (lf 1089541) (lf 127005338427555) (lf 6107603027) (lf 16980598971)) (node (lf 927837191354318982) (lf 16040583343) (lf 14832853203) (lf 3227943)) (node (lf 972865490711134344) (lf 11658900734477227884572) (lf 436900847076114464) (lf 15301927012)) (node (lf 53328528777233) (lf 40136872591368) (lf 15772442795) (lf 15033860192))) (node (node (lf 1368199) (lf 8560118009301034107016) (lf 50583239802948) (lf 8188182622)) (node (lf 7674638256168252833928) (lf 11879653521) (lf 68725987057749) (lf 3195205)) (node (lf 120407060603027) (lf 12416589985) (lf 13060772241828668530722) (lf 126454038577176)) (node (lf 2886000675) (lf 1695949) (lf 13429788190295175299116) (lf 1695939))) (node (node (lf 92919001325701) (lf 1417261) (lf 47834259308566) (lf 3326211)) (node (lf 46731190509587) (lf 101167217918116) (lf 121510733455517) (lf 3277139)) (node (lf 3394471143134332141588) (lf 46734143692805) (lf 125909249589412) (lf 94569274638376)) (node (lf 10773096719422698307588) (lf 761933) (lf 7382630448) (lf 15034081376))) (node (node (lf 95118293049477) (lf 3288719399) (lf 123709622493385) (lf 3277079)) (node (lf 10256777031044749778962) (lf 4501284810151336230954) (lf 53332690034719) (lf 3252619)) (node (lf 6375858207) (lf 8412634141899923931268) (lf 9076870068535266164902) (lf 109962706092076)) (node (lf 125905692565637) (lf 1712209) (lf 1859763) (lf 125359358771296))))) (node (node (node (node (node (lf 141839281831940) (lf 138553901154406) (lf 141839281831940) (lf 141839281831940)) (lf 2751782947) (lf 53331750363153) (lf 2056315)) (node (lf 385041) (lf 7449468967) (lf 1008925627905540248) (lf 3326235)) (node (lf 1253401) (lf 1126004372998078634) (lf 6376087583) (lf 11275395112)) (node (lf 10671579287) (lf 1468229558850879559) (lf 128108474212521) (lf 123156845821996))) (node (node (lf 1409392645) (lf 26940786663433) (lf 12470404365078758055954) (lf 8389615677)) (node (lf 3288473609) (lf 26941055115281) (lf 14967070875) (lf 3309867)) (node (lf 1269787) (lf 516155) (lf 8302034753247350751392) (lf 94568200896536)) (node (lf 10805829785) (lf 119310502125705) (lf 8389484645) (lf 109963645616186))) (node (node (lf 40133852209157) (lf 10994736881380318601250) (lf 121510599237829) (lf 17249050849)) (node (lf 1812127763) (lf 417811) (lf 68725718556749) (lf 3342663)) (node (lf 981871590655615122) (lf 140750240546976) (lf 15504007331) (lf 102265050841116)) (node (lf 11476967587) (lf 1925327) (lf 7449927727) (lf 15436636262))) (node (node (lf 110512261177481) (lf 4094042157) (lf 8191327264458147414166) (lf 3178765)) (node (lf 10182728842672787832836) (lf 4228177943) (lf 139103322218701) (lf 3211615)) (node (lf 990879889489084556) (lf 11953940561512800755716) (lf 56631493189671) (lf 11274936360)) (node (lf 99517413499043) (lf 13758931085) (lf 811059) (lf 16912449615)))) (node (node (node (lf 1597573) (lf 6912548903) (lf 123709085556937) (lf 1007723)) (node (lf 1187975) (lf 12819243183) (lf 6241869907) (lf 3277089)) (node (lf 18143619751945) (lf 33539064438813) (lf 1008928926708908190) (lf 1597575)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 1925227) (lf 12483723322))) (node (node (lf 11074084997) (lf 22542538801160) (lf 14698602707) (lf 17181942010)) (node (lf 5436219409) (lf 11215841098488869093392) (lf 53332555817045) (lf 3178813)) (node (lf 50031738707987) (lf 516127) (lf 9445746396616225063072) (lf 109961363914776)) (node (lf 15100813469) (lf 8560226109437932765320) (lf 827437) (lf 117660227125306))) (node (node (lf 40134926016521) (lf 129204227498147) (lf 120960574963908) (lf 3195139)) (node (lf 10403111059) (lf 12148170915) (lf 105180088500219139439820828) (lf 3260747)) (node (lf 33537319477275) (lf 1630403) (lf 6778560549) (lf 13892812828)) (node (lf 8338730055520019054755) (lf 1053962173398220994) (lf 7449960495) (lf 125357748158536))) (node (node (lf 1155085) (lf 97318390292621) (lf 9076798001593970114710) (lf 3244303)) (node (lf 1677910035) (lf 4161060886) (lf 121510330736797) (lf 3342687)) (node (lf 2214846487) (lf 112713432342661) (lf 56631426072614) (lf 123156577386536)) (node (lf 95119098552453) (lf 647239) (lf 2023651) (lf 125358553464916)))) (node (node (node (lf 1597587) (lf 96218610196643) (lf 1008921229322190992) (lf 8255135803)) (node (lf 1433759) (lf 16040452267) (lf 6107586587) (lf 3309861)) (node (lf 17593863929864) (lf 1423171021246398492) (lf 53332555735073) (lf 14228185172)) (node (lf 53328528793625) (lf 44535120453641) (lf 7449960491) (lf 1695924))) (node (node (lf 882795696314450053) (lf 8560081976655523119240) (lf 51132995624981) (lf 8255299647)) (node (lf 11879456905) (lf 11879686313) (lf 51133398294557) (lf 3326269)) (node (lf 87421711769747) (lf 12819308721) (lf 6778806307) (lf 117657945423896)) (node (lf 1335331) (lf 876621) (lf 8389435469) (lf 138550948364346))) (node (node (lf 9740205152083120300036) (lf 129205167022243) (lf 52232641372183) (lf 3260675)) (node (lf 945853788618670227) (lf 101716973740197) (lf 139103322218715) (lf 3211601)) (node (lf 33537050976269) (lf 46734412161093) (lf 127558718603428) (lf 125354795368476)) (node (lf 24741763391493) (lf 663629) (lf 909361) (lf 14228774996))) (node (node (lf 86321394720901) (lf 96768634470540) (lf 123709622509769) (lf 3277077)) (node (lf 2080563219) (lf 12416524441) (lf 1826911) (lf 3178861)) (node (lf 6375596059) (lf 125908377247941) (lf 9076870068535266394278) (lf 12081004588)) (node (lf 125905424130181) (lf 1695943) (lf 2056403) (lf 125358687682646)))) (node (node (node (lf 872488965) (lf 783718705347707014) (lf 5704933395) (lf 16846250171)) (node (lf 1187857) (lf 1450033) (lf 16846135515) (lf 3309863)) (node (lf 972878685320454294) (lf 1423205656064000028) (lf 53332622835744) (lf 15436144742)) (node (lf 53328528744465) (lf 43985364631560) (lf 1126030764498763946) (lf 15302295652))) (node (node (lf 1630343) (lf 1400875) (lf 50583239802900) (lf 8188182590)) (node (lf 1204243) (lf 797232803100295312) (lf 53332555767837) (lf 3227973)) (node (lf 120409073885339) (lf 17248493745) (lf 15504023779) (lf 138548666662936)) (node (lf 6644097059) (lf 1679555) (lf 1957999) (lf 14228676692))) (node (node (lf 110511187370117) (lf 3288703019) (lf 51682885550102) (lf 3350935)) (node (lf 15944596496389) (lf 12148162724) (lf 139103053766813) (lf 3342675)) (node (lf 3394471143134332092428) (lf 55530236715013) (lf 127558718357668) (lf 12080971816)) (node (lf 10773348923200854310916) (lf 630797) (lf 1007715) (lf 15301640271))) (node (node (lf 112711552966797) (lf 4228259887) (lf 123709622493337) (lf 3326231)) (node (lf 118207768879251) (lf 4501284810151336230938) (lf 6510338135) (lf 3187075)) (node (lf 3468267126628559306774) (lf 8412670172895966150788) (lf 9076870067985174806694) (lf 11543371820)) (node (lf 125906229436549) (lf 53331750395977) (lf 1728691) (lf 126458870415456))))))
set_option maxRecDepth 524288 in
private def p2438475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf4368469d8dfa1a7234ac6fd0d2919ee37e867a8d8b1bf4362466f8e0219ba365c7010d95193e380864e8dbb1c0437c46bd8e021af2358c7010d6119ae37f866a8d431bfc35046db8dfe1b9229ec6f30a791b46378853c884f1b7c21346738dba109a337c6db084d0eee36883ba811b19cc046466b8cd6023232dc66f0119001e32d80068caf195c003465d8cba001a04cc09911110dfe433837e913b180c45445598b06156202fc48100bd21ee167887a90ef0b0c44e450b87e2142a206c3ed08191b261fd86c8882b0b3c43b437b869a0dea036c03900d901ae01c806a87eb0fd420a441787ea105a209c3f50825041601d8104820700ec081481f8526207a10fc03d043d088601e82208a1f0fe4287437d869a0df22e9c3fb0ba514461fc851087230d3c1c8438d869e0e321c7c34f071d251e14b8946914f0fe44534837807620da4c6c5c5131714cc2b64989922e18aa4c3c603071615d24c2c41b01ea116a48dc38b1235260e2c8863c86170c2c04648ab81fa001c45586788c9f193c00349818b8a18fa4bfc5c5105d093e127827492fb06240b2497b8c4619224bcc5130c91218e3068976817702ec4314977897a18aa37ac0070a7a197435c86f492eb093418349738c3e0c1a341c43301ad194e09980070ca61a0a4b8c3c304b11c363d5870c92df17ec2fb859e92db187c128830692d7051c1844815902a02324b4c9550879259e2a1855c8d131a2404649658a7e180c2bf49638be611ba4b0c08d03421a2633586ff0d1111b610785c50ae1119e23385f108d9257e301838b08d9257632686ba92b7081410788c50f1519c62c0855486171bec3384305861617e4182449f893e12841844959864224f24abc321060d25562f284390aa115660f8853f0ab1254e2df863e92a3063404e449b893a126c2324861857a21824a7c383129b106c22e422b808208aa4a5c6090c55252607584688e1b1c3404e49478b3609624a2c1f70aad250e1ad88e4928304ec0b2493f884213e422c493d8c121902325c6ff0c96001a35fc6fd0d7d24ee07a8112927301a411d4937880a177249ac0ef022524ce235846d085e143a498c44f08a210a4243492f8c1a24b6262862a92570bc417046d38da60eea494c2cd05bd249e2568632924b10a4239844a9247101c1cf43a788d20e9c2374921889a17fc16f491f8bf615fa48ec2dd0bfe113248dc0690761246629c853b102d245e2f0843e922b03cc077881892270144488c4050741243e27b846e921b03d4175490b870615ba484c2bb05660272355c2af0d560232483c19b0a4119b6336808c920b14cc2b549038316052236ac08d0daa1bfc335490185e20b6a47fc4bf087d23f608b811111f7012c32848f9883610fa47bc5f910df07d443748f583f60b7a479c3e70ab923c607088e091df101429048ed8bf20b7a366c6cd077523ae20d843c91d3010411948d1819e2342473c4bf11c523962a885e50881238e1ad844491c3066c46e48df86aa111246ec051022d236e2fa85870aad23662c1855691af01fc0b548d583ae08ca367c6e30cb30eec32c86ce8ca30b0c07780f3000e193c328866d011a234e105832305d123460c38148919f014408948cd86ea156a465c5dd073616fc1c0857e9193094413c48b18a7e160c45848c7880a0e7a462c53f0c060e2c2c0857a9187083c17448c18c12222a45fc20f045d22f6250814691770bcc45cc2cd05b122de1bb8448916b14fc1b885810ab522ce0fb83790ab522c60f28556915f15042aa405f80be0dcc1d848ad86d61122364c0bb05220272326c64d0d920eea455c7010c9d22a61c588750bf615ea453c18b094e143a452c41b08b5228e1ce80a90735228630982fc913f178c320489d864e0baa44dc5e30c55226615a8343053208ea436c2f110d9225e1b88554912b17d43194893871611ba365c6cb07752246126830c911f13c4446c429089521961988864911713fc3204889830221fe184830d030a21fa443c26b0b26091a442c5fb0895220e11d81c50479220625e852090ff0a5404e487d8a7e155243dc1e705bd21e60fd855690ef079c16c48758716180c23548738c1a18aa438c5ed061121be17882d890db0adc0f6823c90d70dc42ad48698036219e1a6834f07612196199809c90c70a3c0c2809c90b30dc442c855a90c30ad404e485f83c60b6242ec5330aa1216e16782d886ff0ecc1d883e106fd21662fd844c90af19e4340c7010d01215615b81ed05e208d2429c4bf08891a8e38086a290a317e4319484f83da1e223dfc7bf0035213638b87d70139212e20d8440909310b406b47a58f4a1c3400d48478316051a422c5f305b5210e1938640908302341dd866d0e021b2a41fc42906aa113241ec4e5089520ee16882da907318743004837830e033c081483589fe146a419c4f70c7920c62788632905f083c2b6482d88521192415c42d089520a6265862a904f023402b866b0dfe1982412c56d0bce0bb2411c2f505c119d6363865f811a197c33a4821898a146a40fc1cb044120761788344903710cc3004819800e023432787010cd9195600386538caa194a40bc0070776194c37e86cc8d5719ac37f86aa87970f2c00d48158cda204e328864f040e001a408c2130b8e15b2407c45b0bd20baa406c40309861482405c4b309f2146a404c3710891) (q (ReplayFast.packedGroup 6 0x296c39849a78e66186430d89a694b7191c39c8a1505860c9c43b82e9040e27cc06080fd14b619e4072864e8e63191c39c8a5b10a612fc50786130e620f6c19386410c7e170c2ea89d314bf06742904a5b8c8e1ce43098723064e19044f789f30e6e1cf430184f70c8e18cc2fb861b02ca2344237846907161222268ca3709a12686116802304611b764d086dd01c6296a52ec78703f61ff252dca5700960ab411981d110a3214416f4a5980a208ba52bc6131432267a52ac4af0a35294e29d856e94a30b4416f4a4f89fa146a526c1bd0459292e1a883530c01292615282850a9e08b2523c6d30c9a197435d8a4585921efc1b34a43854a0144202823114830a1c2ee4a3f841608c251ec045005a08ca51dc1bb045928e63658a37887e0f6422044d18cb21b8c2684a29944a19ac18586e10dd6142c20d884b087e0f6426846dd945215360258117015a02ac08989d1144e08c42ee82330b220b0c2a6469b8c9e1a6a2a6c1b90c2603bc51686dd0a9a193c01681d7088a0f742de4a2d8dce28b251ac9fd143210fc2f584bb0a2a1b2c2ca863c945328a451386131432283c18586eb0586289c5164a33883a04ac25b8a25093128c61618a2c945f1ff415481fb0f0d28b63098327121a1904515ca250a1528a63098a191307260c50bc117008a267a4c1c9fd144e184c50c8a0f0cda1a0433586af0336260c2f4841f142204cc18f832705fd279e301858113cd260e4fe8a19087e12ec28a89830d9526863098a1913420384071874510ee267c08486470f3a05ac0378a16934326844e886470f3926864d08a278c2628744fd81109343184c50c82c3064e21dc4cf86470c8218fc17480ef00061e7451285c3041626844ea8a110cd9289620e848d087d0b2e16580db01c6284c32742cb93fa0b2a511c19f142d288620e84af09f6126250dc495143527ee309817b13f5287e335866d0d76193c20f843f08820f641b34a1d82e205cc32046898d12068a50dc0c70ca528661f983f10c79285e02582ad081602c2509c2c914252856309850313f5284e0ea853712aa17aa508c5a50b6a1b2a507c613065228362e4863e859728342f482c9059611041b1864e941b15342d08a0d11c915360ea81db0c9e107c2f5854d088128361b086ca912b22542ae4a038ed2280a505c76902ca05ac43d807f00fa1bc409e89f9002d28262df8576940f07e41704a058b5a1b32501c00f0032005c3784a0189ee27fe2e2863c93fb1074257843e93f70cac320467186da19c24fcc6190c651cb6007872c93ef065c08849f58afe1f924d1c00f134527063cb89c091ff038447f49f38c26222a4f8c1ff119927be309898093db07ec16c49eb8aea15ec4f4c29b0ba5279e1c5853f118a15d414d821f038a155a4f2c65d13c712bc25d86d293c3101c1ff89d293bf14fc2ee85bf0aaa15d41aa89dd87020e6a4edc65b13b31b141c349d7841e14cc2b749a5801e26920aec9d1033612fc18581110a36057434280ef09f604d24eac08d06161a9c342824302660c0a4e9c4fb0a0621024e8c04b139f067c08b49cd80a208ca48fc91f08dd272e08b8111009624524e4c045045d271e20f80ef01992686289819b134126b600789ac938b267c02582ad0465270e20f843e9383006400b800f0dfd26fe10582e8937b266c042899e93770b3c38b49b981d621da4dbc403108126d627b89b38702119a4d8c597135f001c3538242935b005c00c86ec90af031c099885701f926ae2fd84649353074416f499f864e0b0c4cf8876934f006400b8700934b006400b87a49347006400b86f89343038408b8111008a012c4d084bf0a420fb44cf49a18fb6267e4cc82e8933b0144463472d80321cb24ccc20b1331266e161861311420bfc3208241092a194a4ccc2071229265e1ae8444932b081c0e9822e93270fbc33a8388857f024415f49918bee112a40cc7db10311ae635c8818931f0adc17b834292e709344b9801891530b544b6801691130b5424f84ef0276005c30f830890e31884255486788ce11a4301838e903f150430047c985aa0b4c1e447c787ce113a3e2c6210e920c223e1c05901791ee615982bb0f711f062f988708ce713ec27f86d30cb219cc32e87bf8a6e17aa3dec2d510911eee2d587708f73219404e813906091e46169830c8ef717dc22647638bfe113a2bcc5790bde15f23a4c14507911cb600b87048e370d3422740998126026200dc71b00351c5e390872c8e031c0c38046ff8e161bfa382c7170f7d1bf638c86fc8df71c7c37d46f98e0a1be2379c71d0de51bc638386f08ddb1c2437646e58e221b921e7c715079d1ae638986b8869f00fc1a7470f807a207a1c8c3f707210e361fb838c871f0fdc1c746df8e2a1b7a1c4c3ef07110e1e1f78386870b0fbc1c243cf8e1e0f3a00cc019079d003e00783ce802f005c1e7401b8f86006a396c7c900351c06396801a8dff1e4400d46fd8f82006a37dc7c700351be63a4801a8de71f1400d46f18ec6006a376c77b00351b963dc801a8dbf1ef400d46b98f76006a1e4c3c900350d3e1a7801a86a30d4400d43bf877e006a1a6c34d00350d4e1a9801a8cbb1ae432e46b78d721ada354c6b90d511a6635c86988d231ae434846878d721a1a33fc6b90cfd199635c866487771bb41dd408d8dda0232003c6ed000d195e37d86568da3) (ReplayFast.packedGroup 6 0x19445058a3d04c929be53681a3141605bc467416d82e205b41814a6d854a1a240b8816f0226089c1774a438a9212f40cb819f0b62168c518810f02120b0c2a48a3101c6036c51a8a11083a10f453686bb06ce290c20288c70cda146432784f90ca2264c2eb8209104929b6325866b054a1942518ca35088a27f45184a3587da0fc428c4a31908219341528a430d76282a37ac549062218342d885a30c5228a450c82c301c6036c2a48a11083a10f437a8051022a099432882a5055a176c07a80f3073e17ac29d899284cb1954325864f0d4a1a4c0ef89cd054a0ab4336824304c91bd62a483670bd61aec37a864a94231b4c32e820714220ba417682a5055a05e44204a29887e260c20e86bb143219324aec9fd12ba260a37ac1bf037608bc08582ec84cb05e40ba830280df0c4c188860d00de16ac2d885a30c52099420e843f01b6038c08482c305da081c10786f50bd509963ef86d30d961a643738265141e2874344804b055a08c411981b903be038c51842658fbe193435d86d3032e067c13282a51486282c22280db01c6043c509c6510cb9282e51e836680df0c4c30685ab0fbe1d5c2d885a30c52282c20e843f01c605ac037832710ee267c31f810b055a17540584a0b8fbe1b4c32686bb1306036c071865d137b0b24103899b864e0ba24c1c8dd022e1114022836691bf18a446f855c912714fc2c085568ecf1dfc42042658fbe21020aec0ed0ec2057431a877482bb1dac39287750c8e1dbc3098a1502ba038406d80e30ebe1d0450581650eba049c161832713360994181415d8eea05743b3819f009a045a3b3c405142a283c3b3832710ee03d44f7810d13260e7a3b3ca0f0ece101430988ef0a3e12ec4e985c30d3b0c9c31f415d8eca0574205819f0a3e045c08884f709fe029c075876d0bba171431987730bee17b4449415d8eca285450786130ece19b40ae82c3064e21dc07a8a3513de1904075876d08321dcc27b82618c06224a0aeca0f0cb61a7408b882700060b0c19382e913de0852076c0ed02ba09843db48d58c2a195436ec04511a918560e9820704591536174899905d5098639f87f30c26098419589fb142a28743208801022a13dc28480510a521fec23b87d284c31f9c2a680e101c61d6c0b2812704c20ab44cf426181c6036c30987e70c2a0b0c4cf83271422012c18182ff0c9608cc13086d78d26077a30ac0e101c6036c50786130b5e1684509864b000e1abc353831f04860b0c180454d8fce283c2a6830b0dd619b430986150fce1b721efc3df00e9194611981b904610b2e0cd811081db05743d1815d0e7e1fcc3db80ed0f1a29d415487e70596038406d80e30eb605941618a11024e1954324804b0466184c19389bd04c20c0a324c2c30cb6194410582ec85971f9c2d782a90b6a19243098a0f0a9a144c335865f0d761694369841d146611043448a3d11ba0d9a076c15d0e7e1fcc3db87e714ea03b440281fb059619243098a0f0a9a144c185866d0dd6185619389828597038416f875b05a20b3c0b5807d0e2d03b63db8a7504ba1f9c076858f05960a94156830b0cb619b437586490c260c9c289861485971f9c3248613141e144c36b82cb01c2036c0718a130eb619540b283270d4a0b0c093824306050b2e50786130a9a28cc514884281db1edc3f380ed054a0ab4165861314da0c2c32d866d0dd60c9c30ac98301b6038c509865485970ab415287e714ea197c3368a6f07a229c43698615059529be3f38a67091629ba53ac0f3058629ce19282ea94df0ab4152866d11af16842d686ca81db1edc53780ed14da184c3f386d711ae038451940ed8f6e03b4538c41d11fe235e46b875a94df1f9c533848b01da1b5c536c9fb10ed1b5e2d08a6d0dad03b6537819701da29c43f385a1045a08cc02285ad0da6081c32e40ed81b603b40884a71810a02243f381db03aa0b0c192891505d529be3f38a6f0b4208b4119804b0b5a1b2c105866c94df1f9c536c1db03aa29ae2d685a10a9e1b4c32e841f01b6110236ac6d5081929062df859e8daf27341168233009616b436586d70cda10345204a678fd2006400780170e2d05760ae87350c6a1e6431986190c361cb41e885f90bea1f543d68a6b0f060aa432387ed14ce1fbc5078a1514da22542aa81d103fe07ac1168233139a1c14022804b0f9602fc32d85810caa08243f84a6d86aa0db448987ca94d718cc30c861b0e5a0f442fc85f50f5a191c3f68a670fde07ec2ae82d907ce29a619f827a94cf283c30987d51352299c2d082ad13a6210a533c7d504660114025899e8e5b1f5c39649a78c361864399800f134d05760ae863494cb0a9c1194a618096066408b4a5b8c32186c4e049839432190431f8a250a16170c20d8a388dbb15344c1415d8dba1ea439586470f62057407080db01c61e3c3a3816b02ca01bc0938a2314c2193c5318a650b92296a532ca63122a19b4281819702fd298e197832d0cd929860db8207058a284417682a902161de4117807d03a229443d24a11840e0b14176810b0461057639586470f6205744e88a5b0b92284252dc63f0c0e18ca508c7a90f5618cc30386190c3618fc32089a50b860f444e9415d8c8e1ec44fe89d114b60cb432387b10f521eac33686b1142218cc3bc83190c32186c0ae89a511ae1d1a52dc1970e6305e408846dd8dba))) (q (ReplayFast.packedGroup 6 0x184431e4a4786e611324dbc40b136d290e07a890d0bd2116a51dc5e90a9928b601a837a942f17842494a11855227324bac62f0c6a18643d584db12e9282e0f981e30f491f7e16e891d05a20b3c3ef498381d613dc433497d8bfe112a4bac4ed1349232e0fa892a90530b7c2fe82d1059e15743efc37906991f5617682e90cae05e433e80fc8f7f193c3d4c6c307091dee149877a8f2b0b4c4ba477f85aa04ec184477b8396096237ac3850d8a1b3233ac56d0ad6083433a838481a3034408246cf8ef60f944c84649808a037c08b46298bc618fa2c9c4210846205a294c2c5058e193a249c4ff0c790a6e14d821e89230bfc06382fd05fe164c09986870da5123e16d82e105a20b3c0fd843383fe1bb2192c83b0dd90c8e205819f1101099619389f2826f0b0c19388c2825f14ac1d68528819b10cc168860081130c444a5406f80de1e3c3d4806f81121ca4044879902ba0224037860d0c5612f426384b5025a16ac2d185b30e8a1ddc3ca813680df05740378089025a1d143cb870b06221ddc17c8347069625f4484408982ba02245058734811705bc0bd851a811301bc0ae80890b5616cc3f7878303f6022c16f85fd05a20b3c2ae8705006600741ba816b04f61f2c3a8829f00a2036453f408b8b661e0c2d587ef03f616c42d1860d064618ac18980cd0116012c1568113022e08c407780f5015a08141078a810fd61fc451e853f1126180c46587ca811729d416187d504ca04bc344808b04162682097c7d5142d033653a82c30faa27445168493019a0a7c367834901ea0434190812f05d103364e88a7505861f5419280cd022608c407a812e864b1944103810d05d90c8e2d885a30faa18a4324832300960ab453081130462133c173848d12790c8e3248a750586183451684b9091e124413285eb05fe0c9419186888c9329d425889d114590c9608b8111008a03bc32489991475099614f82650692045c19080450a990a06022811284cb0a9436780f30d11070616487be81130574037808882db0a1c140822c825b18341898828811318342d185ab0b6616c404480db01c605b45408a1901c6036c132841d087a192416485eb037e07040dd822f045a014414f82a506ce0d2435d83210cd604b4181426581c60c920b6c60d0112038c06d85b10b4612d450840898b6216cc2d585a30c1a290c31586f5087e111418985e9083a107c1aa816d0c9a022435d826482db1dfc3ef8a4703f61572044c4450d960eec326868b0d4e1aec4c181a301122a140b683670006090a521c5b10b6616ac2d1860d0c52132c25e84b514850c9604582c3064a2102045c2c301162a1a469c2c311a52a1e191854c950b233c0b788dc950717942b74a8180960ab453fc65114f708cc36bc64b0dad0c96192854c948f0fcc1f785310a7e15ac3f149898d9a14dc32a406f80de1e3c03787a98e561eb40ae8a7b0b5616cc3d9877903f6291c4c485b10b461ea425e8625096a1b2c3738a7d141a012c08980f50a16190415682e7046128363658a63141a210253eca1d01e6044253dc5ab0b661ecc3bc81fb148e237c298853f12fe1ed2523c0e105be1d1c16882cf148d29e620f82c70bd5291e3d28a2980fa05aa037c15d00de1cd45058728944f0d8c0ed88e494171834513862b0b6616ac26587270e76282c3914a2786220c4c39387230b561cec505c1fb1415284e1938980941705ac16f807d05a20b3c3804699824e092e1618a7680df057403787990c1a16c412585ab0c561e542d985a3099612f425a87770e8a04de369869901b6038c0b5816500f201f403f81368d331b4c34c86cb144e282c523424b8c1a16c418883130eee1e543a285a30b5618a45078a1301b6038c0b5816500f201f403f8127026e1b1c36086d3083a126421e850506ce01444cf82ad081217741cf85c5071104de0938a0f0f2e1c2c3ca865d036e1bfc09e8137002e242404e824b04ea0744514832b0cbe293602582ad0ca128a6164863f0606175c5264a13887e11145138a29083a107c42080ab0da6012c51e8a1294ef0c9c1814a71883a10f2523c6cb0dce1b4c3488a271082068c19488dd0222045c32080450a16106c42580f1148d29be2e7863e80df057403785b30b561e0c3f781fb05c20b7c19f85fd05a20b3c13d855d00661c1251fc19701e60452463c55d0f960d54212c051073904be107820b0fe2264c44988c70f9503361618045021a1924212812f019928b61618a2d108223f61528a3e89270b0c3ea851b0a42045c47e85db145a081c249822d037617aa536c5c30c7d1b3e089822705d9133e36784ce91fb045c02287d511f901be30685b100de16ac31585b30b46132c25e84b51486036c0718a11858628645084a439486286432686bb0da61a1c5368a7114de00040228a3d1342044c220816f0bd204cc17382fe94df1a643488a6f0cb929c61648a2d0ca129b61568a6c94df001420f81df088229bc1b382ad1399290e46e81171432011432686bb06ce11042f48a2c946305d417f4a2d809601142a6832506462102505c04b055a194411981df147a11042f48a2c92bb01441cf46498586153419286550c911bd651a89d112ba065c518406f8b6201bc2a486f51486282c08488769417183450c83130622168c3148445087e17a420e841f0da6193434886bb14de099602582ad0226) (q (ReplayFast.packedGroup 6 0x23d2065c7ab07ee1e5c3ee85ab0b661f843c08b630602032c00e86df059e0b7a180c9bd0f55032e1fb860d0b661e043ee85ab0fc22d8c2d8862b0b461e5c38a83eb10521f5c25a86cd0caa0fdc30685b30b5616c42d188d305860fac36983bb0d52090c18080cb018e17ac176820f0a791f763cb83f70b5616cc3f0878103f629423ecc81505d91cce20c860087f70fdc5a885b30f010fe62d587e087ef088c1e2809b078e0ef43f4879716b21f744f989a50c3a0b344fa83f916a61ccc5b485e31302222c3f287d907f620dc1fb821f03960714183833b11710fee166830906760b6a1fcc797078e0f141de89f3134a0b341fc8acd0e650fe604d82230f2e0f1c1e283bd13e6269416687e90c3a0c8418381cb0612041c41b8b7d07f60bb41fc80f50bbe18dc3ec856d07ee1f921fdc3c7078a0ef44f989a50f2e0b343f4861d06420c2408388370136088c18381cb065a0cbc5ac87dd07d6083c17387e515720fdc32d87d90d8a13fc22d845f070e108c2028051119e0e84015881487f30f1c1e283bd13e626943cb82cd0fd218741908309020e20dc04d8223060e072c196832f16b21f745ab80f50fb20fdc3f285c516f627fc2b687e109f614e44db8b6116d617721fbc3f707f20fec48f4b7d96b21f742f182e305ca2d5a4fac9f50fd12d4e1668acc93e72d643ee82c3064e2d4c4f987d896b31fa432389f58c5e1fa430e89f516b12dee107898c96f305640a9851a96ef06ac1a14b758c3a18ba5b9c42908992dc62f089fe96df18743194b6d83d607fc216835096d70aa43c041cb8396087a5b4cb53121a1f625b3c4c516cb0c544a54b6383fa07a436f4b6183f624a24d5c9ab0afd0eae227844b0aa600d41d5837c96bf083c1774b5d85e220ec495885f03e61b7a5adc1ed125527d62f685f507ee0fec102820f13e92d664cd87aa96af0fac17682ef15720cb41978adb155a14a4117802902252d5622a856e96a70fdc1fc83fb11860ba417587e5040a03ac48f4b5183ce07e436f4b4f81820bb25a6c2c701de0bb248fc603123d266e161899a96970bc442f4b498b56200a4b9c5e705d1224630f85d284ef004c12688910f7209da448c013001a224403f8973002601e44324b4793021e82491c04f12452d160b281690166020a5a1c2cd05b5224609f86210f9222425a0c0e3144d270e06d89c2967f0ab415289d2967b17542e485210a32067c4e94b3b8c2213ec31e85d50a312ce61a0806e966f166c2e94b3583a20b82599c33106092cc620d84ff08b12cbe1bc87628f23095c3c84b2d83d60b7a595c76305bd2ca632082890c792c9e025811484ab0cc412a83068f23187c3c84b258c4204fc1844b2380720b8441d802f0796254616782da816f00e41a58347051e02dc4a84b218a36147c2e184b1136d2c7e0288114963b079c0fc87169637227c4614a09840a282258cc13f02d12c5e09f88709573012c55c4b15809a248a4e3c0db138d1f1600887c4962700f401f8578953312f44a5467387e219ca506ca19141927861f889e094670fcc54c49b787da26da27cc3f109f1185e30b8a3293a70fc44e946f587e21bd23a6c74d108125ce1698972925f0c4c4974ac58b022b124e3c2c7138d1f1631087c49443184451046718a7e19c204cc091013126b63c089ac934b1eac4d24ad18c3e2b4255ac2cd15690e4601f8390871f00fc1c7424f83d2093a588c5ed0bde0a5414e859e955b012c0228aac961f12b421e4b0d84a20c32585c37108990b2e07a82ca961310141cd4add87c20fd23e2c14505aa005400583cd0f8a2b741864a8587062a1422e4b078bde155a56bc2bd15ad2c161ad84408deb13fc27d86f496070dc4457c587115d22561bc855d112a150426d84ed001d0e3601f838c960313cc31a4aff8bfe119202cc2bd00b208f2569c5c515a52bf6203851e95f704ec0b44af98a66242a57bc40707412bd61ac835f102d2bce304863c95e3078c0f9835095df113422583e506f92bb616882dc95d7066c262852095d307bc11e4ae78c122602572c6fd10bf0b3c42f4ae38c3a268a570c38b07612b7e19389ee95bb0a5412c4adb94c619b4281864095b316ac3cf4ad780ce08f21d2c577074a15fa56ac4cb11f124b6304892c93470b34184474f8e9e268a569c38309fe15ac2ef863c8afb180c2c2838b0af92b4630e862114cd216e0f5885a959f0b44566c2f305b52b2e1b98920896712cc27d851a9593101428c49898a6a262254dc4b915352b1e25984fb0a31060e0928183024106960d681a501390fa60b2816307d2020a562c53f118a0a6c4c34ac38152029428f4a8395061162560c8c3041e179c2b64abf8ef22af62dc87b2957703d408a817112192ae60cf8114902b082c40a4ab7831e040a55ac2cf05a21e92559c20705d92ac62d58366955f12f428d4aad8a5219b2555c5e908b92aa62d381d5102d253e07a894e954f044c552c0db01c6193a551c0db02252a8629482ec953f17c42264a9d89622a6e305862a89f3140427c8840953317242e18840952f066c41049058b8a241254ac1fb0fbd2a4e202851e952326042ef856a945b07b416c4667945a155203ac66b0cce01d2545c60f15152a3e20d8458940b16845024a8d8b8a2604321860f13a52a2e308884095130d641cd4a8781d6119a542c5e50ad52a0626d844a94ff) (ReplayFast.packedGroup 6 0x199e333855697b30bd441d8bd9184d30e63d0838b0f3529c625a8a7084270044004870084230ba41758213042224525e6c58703ea2162521c4ff148520e65e68838986f0b0c486483990720b541a745a98b7616a4369481f8c3e207a61ac62106ed30ce29c856a8cdf142c33786e6955703d455549838c26260c43b4b1d963a1e32555caab121930c61af839c975703d43148bab05dd00d601a834c985f188400c4be380922f8a577c06900ba2bba606c1f3181930b605282328c5318a44864c2b929a0454028804b07dd292e0078019149530a660382e0984f282c1704bd9859a2f620b7c16f143a178c1754c258b92082c5de4c2382ee05d444f82ea819706e4065457d8f4215f43c94c1d8b06307236acc1105b10fb61f686d49237161448d4bd783d2259a5e2cbd717892cf62e18b3c89a318242684b3984462ce24dfc32d137d01b60c6806c80df088c0374ba185aa2e8248dc47b12350dbe2c2836e984312045234c1f8c3a0c22570c4e315c10df617982e085270f9c1be41cb8526072a60ec53f16d1110e2f28442983717741eb840c983314a417544d18c1e18442f084d08faf1f5c3da4895802e003c44a4c178c32186c3a74c1589ce18d2609c4eb17f12d460fc89288faf0b343ac87d70f152bee02882308dab012c02886d48faf026c5a8892903f21bec09d8c1315f6059403f80790fae18845e04c1389b213a45e0cbc10c3e005a608c83b180d303e0318124981b078c38b4c0b89920d8421e4c09896a18aa4b5c3cd0c3e25aa5cfc74103e61be224bc1f5173d04d624b841f0269301e60381ed03c607cc3764c078eba07e40f386f09413266c504863e980b00cc1bd4bf581c62fd2601c20b15591346268891697ab10545ea4c0185a21bb25ffc5290a992ff635b86d2885f137c2174bfb83c607cc38046d98cca1b625fcc61d0c612fde561811497eb011408b4bf386c211125f8c4bb080614825f7c5410aad2fb6279863297d7184427d864097d307fc1704b6d86e22db445a4be786e224845b6cb6d08992f960e8892897c32f844a64be3809e20525f0c6c3070d2f7e2fe82dc952317145484bdd8a821572540c42b150114d621d853497b726242a84b8d90762e341704bd985ea0b6a29ac5350aa12f5e1f983f10c852f5641d8afd95fa0b825e9cb9d05c12a0e1c18a8297a313fc5644bcf884212624c1c9830c810626183818906192f362a382d3107126ae43a838b13552f2e2ef855097930e044914bc786ea157a5cdc5c517352f165198a8b0c7d2f0e20d841f01f906260c4814690370b5440d4bc185aa04ec5868016977f16944db4a87841e15c44128381150d262e107898a977b18a41744bbb8122020a4a4c5f312910dfe1bf803507612e9e0ed8ba692930b042ff894905d501564d08054935703ac4d54bb983d607fc37d49ab8c060bbc17582050bc6227c31f84f70b7e26aa57fc5f315fd2b8626d8ae0976f160429f8878976b27e44f2c5f70c360ddc227437d80660df229ac5370a6a27921e3c3c7070d2ece2d88a328537195c33b80e6838b15ec2ba81c505352ec61668838972702ac5c94baf83f20b7a5d6c36308792eae2df82050af12ea629482e8974f0d8c2a84ba58f120d6c3be4ba38bd618dc2b64ba182761dfc2fb80d6973f07fc0f586f0973b2bbc01a844c973715b42ef89fe96e32dc422d4b9980d20dc42c383b0824300e40904b9782f2116a5cacac30461297e2c08a5e972702bc28f4a5589f629525c8c423018211725c7c1e303e6006a5c6c1e303e61c1238dc3510e352e2e2e2864297132b0c1194b878926158c2f5468d8d1a0682032c03900c92e163c0818902c52e0e0f38afd83f2006a4edc19d15f90fbe1f789da961f075432a496986b625a44714a31961e18ca036c091030a046c017806c892328c42484b63801e00645b14b8186f211325bfc37916fb07f42ae4b6b8362069c04e4b6983e2155a5b1c0170e01040608f81250202018c04e4b5d801e005c00c86f296b313741bb4b57903e0dda032c06501392d4600880090df526d607589b495c313b44f94ab7886a0fe41fd4a5f8a7e225a528c4310c0127d6007801700321bf24f9c017001e006400d437786f20ddc1e789bd802e00641a64933802e006400786fa9213150c30048f386ee157a454c4e30c61225600c86e49113264c1ce487f807600fc23548658fda13ac3a8486182f2045210fc1c5043d1b7e55b846484ef10a436f409b813609da05bc09b016d20a604d88609013026c44a41a581360692007c09b001d005e04d80168fd3026c44447e5813622a23f0c09b12111ee604d87b88033026c00c40bb813602ea3eec09b12651f5e04d887e8f57026c432409d813602723cbc3c707110dbe030836f15c11e060b1816b094205223b4c5a110811c5629f89f913d50a5e14b85d2894b129430046df88e62022217c42f162d1a5e01988f306f50f5628d83d50a3d0fee3f9875b09de137453343f989e2136c276874e87ef02a42ee43eb8816297a1e3c65d0d8d0f160d5898e877b168c506430186421f020eec4750fbd026e04d8b5d0f2d032e003869703b9026e04d876880d701ac11a409b8fba1e5c1fd809b12521e5a04dc3f707f21f743cb83f70f56032c188878116a20ef41e283c706261d3c04d8301001a01f412d827886031e5c3ee86df059e)))) (q (q (ReplayFast.packedGroup 6 0xc9c43b899b0ff218fc077820709f616442ea88430a4212b41ee8b39102e193421a86490dc2134a3c5c9b70a4105862c7890705e61cf432587ff05e21dcc3f1825f100e18640b084fb0a061bec4db878b0f6a210c49385209087266c103887701de0c9c30982c30336067c4cf89d510070aa436e478b8c961ffc0b085030b1e009c12f880709f6241c178877305e61cf437d89b70c320cec166830704a218cc3c584ad055217742da8b3c8df70cb46124161804e241c179873d0c961ffc12f88070c320d0419f833b0e3e1fe43da82cd15c60c1c12a82570c6612b428d851903360ff43ac877f0272058416f86fb013a00bc05e47f98c26210a12fc0270c9625ea020c52109f6140c1eb825e804f01044038c85120e0bcc39e864b0ffe010440382f10ee61f8c3da85b1004d1f5e18882fe8fa30d5448943bd8c762c82013c60914ea234c1938877133624f431f80ef040e13ec2e18a33102e26dc62e819f13a2012c01380b084bf182420583bc808318bc32587ff120e0bc43b982f30e7a1f8c30e8a6f0f6a0c9c31a8b0109da1d643f8819b073201043c588d304bd192e3258bb9100d1b5e09489c68c971f4432583271691192e3e88759120e0bcc39e86d701ea1fe441e87f105e21dcc28981af190218242d887d717ea03bc40182ad00961944119864b03a21a4c494806f095a18ac13485ab03bd200e3f18bff184a19b23ebc90705e61cf407782f10ee61f8c084810d0fae23f434447d78fe2241c178877305e61cf43f182ad0ca216cc2d585a30f16200c5b0806f095a111461d8a3d102d1b5e64087d1120e0bc43b9851305e61cf43f186d714521f5c48682ef0582082c5568689055a26a41194a29920e0bc43b982f30e7a044408a8051009600846438b9115511f5e36b8c810fa21d640d7890705e21dcc28982f30e7a1f8c34587f109ca1f5c1428689055a012c11981d10b660b7c3c582d1059e28a437d47d7920e0bc43b982ed05820b0c16f87d703a20aa4116468b930a2ac41768c8d010e0a940d189a10a521a2a558c28519191b5e64087d10eb2241c17887730a260bcc39e87e30ff220f43f885b11562322c1768285040e323c34482ad009608cc08980e301b616cc2d586d6991f044408a8bf50096036c40a4c8d8d120ab4056863b0bb9322e28987e305c60cb45568231022a322605586889563144c3f182eb05de0b14163820b155a044c08a80e3154a1a2449e864b0d861b9c05686bb0712142c1cf8ab114e11cc607981110e6205cc4074c81920e0bcc39e8a750fa22d262d987d68fa3241c178877305e61cf43f1871f19021fe407a8ad50fe21f6406c80df164e2aa40c9811500a21f4423e8be716912c9e0cc8b269553241c179873d01ea0bc43b987e3102a0bb416085e90a52117433682df190e0a9455447d981ea298464188cf02260114643845d0bd2108c3ec4c87870e0fbc361820b1541320664087b5190b16cc2d5878b16c2200a641c0f303260442640c609062604b431587f1095a10a4238844a982b09f44c9404180821ffc5dcc647182a18bc537c61b0c3224ca020c0e1033612fc3f18117088a10fc2908041004a17a405482e90a9a081442a877287a718643174399897e038408b811110a627f448b828b073202a4079802507a60d9c35d866b0c9a0cb4537425f81c20764472836314c204444e589990a6e0b140e1825f0c29241e170883b1772320440185af0f150a2e25f890684db09b414582589153191c4544c8183f2079c37d416798b6059a09ec13d168931fe1f7845e98fb101c28c4bfd97fa0c5a057c19f00961484057823298ef16dc1ad89889507083c4c9490b841e0e0c541890b127e15c428085e70a7614e44b982ed051203e463b48d98a7e23625e3c587178d31ee0e981d7102d240e253890298f30a94156830a81ff10c407f846a98ef248c420866d07fe193c024839e98eb0d2c1a281b10f5531ce01380c10ca903f617682e902f203f24dec37306d626f2638c7a306261d12637c78910ba1e2a636c5c7041a15c2635c04f18d30ab41184c67864e260a34ec6130d39319607a841b08ba2614176890d040e083c105817d07de0e1c0258aa70d85318e1618a750fb1265e071899698c318dc2f54c5f841e2d7c4c582ed05122ab261ac61f1869317615682a5108130ce30f8600865713fc22f417786560bfc0bb86408b8317046194c5b834a0924599432986520bf4141863e878f106c452845901f20f1a62cc45b08b203ec1f74c578b8a31561078c53173626d42b84c538b8a083c4124c518c7a190c13f8a8a824300ec0904c4f8ec60b6a626c1ff189d2eee0b2816b189a00c45dd4c4f83d60d4255fc62b0c1a2afa626c42d08560522625c47f024921860b88860989310042048bc4935710a423989aa907b10a4238883c9633137458c4b59889a2d642254c478b561fba622c90f1525310e27484d9079d27664ec86cc95ab038456a4bf389762fca620c85b158930fe2058520987b20541164a4b879e292a61dc41d087d292e00b8a4a98131d6c2748800955307444e6473182e21cc20dfc529037e17aa423c4a7108d28660ff82de8fcf166c3bd41bf837e0bb2305cc0712510b263058c088483286430487e6842f0b2412088a0839f085c0e7498994e226245548550961b187c5864c2786ba0e72602c3e71809) (q (ReplayFast.packedGroup 6 0x84c09080090022006c01f803b09ee140c020884d085211cc23787110c06009c07482390322066c37c8929050207441f34239858e0b142f1801300120044088811705ca011c026863f0ba21ae2074c7dd0e32048404780950126010442684730e2200fc27b803b085211bc301802700260024008801b0a0613ec00f82c30e1a1c2c1608213047203a4256893106aa052416f42398056052449440e9858e0b142f187130026002400885290cae19dc074819b0a42101c1ff86b914c6205c2e6863e80831f7427b80130012004400d85030126023c04a801f05861c3438582c7058a17a42f182c10e32084c0908713086a23fc24486f90082038c55282df05b619740e882f10e0e08e405786b914c605b431f42398e2612f44f187210b1e18742178bed079d01063898239087e1c1c28a8bf50df6272a00fc70b00260024008801b07d21c1400f83a50e4212f40208aae874b004c004801107d2048424487dd0e3200f422387a51336184c34e87f90b7e13dc2d485fb083217c41d285eb0aca009a2d4c03b04c21714013444780260024008801b04260fa438281210912007c3ee83930e321c4c01d8b6f095a146c29089c30a0613dc20585db0baa111c11c843f0e0e10642f282610cea009a223c2cd0e26038c16f8b4303a20bc461e870687d31c2c3ee8719024211cc388801f07d2111c2f982de888f10a400980090022006c01f803b18890fa61f480130012004400d82130fba1c6409084730e2210a401f803b088e31120a4c1d100220a1442e8148888f074400885ed0c06009c1428497180e1c742dc86330e410fa600980090022006c10987dd0e3204842398711085200fc01d84ad0a3613dc23785f30c060b7c16d802703a20bc41f3c707050b014445f4149892e1c72086c051139a22fc60a822e803f1f7438c80130426048400480110036023c01f803b0322066c37c801f021a1c2c142848908520f9c0a484dd02d624c40b280830526129c4b188f48293064400982130012004400d819b0df2048424483e70fba1c6414087070e22024c1e78149088e16a43c0892903a22734117827d07d116a627887210012023c04188fd03f62f720a4c3e70126023c004801102d624c40b2808305262d840a443e789de05ac1f38930850b1c2c0098213003e043408480ef0012004400d8197033e1f7438c8121007a1c4c1c984730e0a27f411c8707050a16a438f88c50e3a2d040ea88150a9a245413f82308b531c4c461820f046209fc32f866d0d8e0e142b785e50a7228e2142c03d0e2608bc10789990e3e2d04462871c847300e401e88550e120bc42d4823903ea0a122d4c587050b16bc38e401f8026084c3ee812105d60bb4142801f09121c2c1f4c7190e22002400880130036066c37c8197033e06441408707041e1ffa140c429011e00fc01e8039001200ec008885505e20fa45a182db1206258a00fc71300260024008801b0426067c0cb828506161ad4190819b03221f7438c8121012a024c047839308e61c14140872110ee1c34385831b15c6049c4e3801f0226038c5a1881505e21c1a00fc713011a1a9c3358661003e011440a401f807a00e4383805710aa0bc40018023003e1c241a1829f110d0a060cf8713032e0a14336803d0072004c0048011097a270c2d4886306221c2c37688550e0e081c40a8aa5050116a625e89c3032e1c4c0cf828506161ad4342865f033604c454c8a210b520c5a3eec0130012004400d82130242114c3ee8486955303d448682ed050a083c1f74a6f85e22d0a514c713180527de0cf8bf68fbb0e4c07a84ff14860cac22d832d065e17a42f082ed092615a42df871f07de2c4c55c85850e0d0c062b482ec8243004c0048011003604841098301007e17dc01d85ed08d61c643ee80950126023c27f8265130a1c3442686210d9e0f3a3eec0130012004430f82650f490c063ee83010e311f763ee870a914f26dc41ac19f0a411f7604780950126229c42680130242084c07a87dd0012004400d84ff04ca290c197832d106a146422d870d156a0c840cd841908420c2437c844b094213bc1e7858f136d229e00981210426002400888a7003525ee38982c50586226c32a865d0b5224ce35983168fbb004c09082130012004400d83010e321f742568013001200444c88705114f13fc4c247dd895a18cc00980090022006c090821306021c6407a87dd0e41201e43b87a48fbb12b404a8093011e12f4426844b083213fc22d4301807e00ec23384f7012a024c04787dd10fe229c3fc870d0602201a3eec093007e00ec2f887dc920f03cc4fb412182421c2a47ec5ab0e3904861798120909305ec01f803d0e26259458985830b021c6438387110a0a03e422b8be318920e7a421c6471825201e3018b8b004d02de05b811e8f430bdc63a8347057a1eaa013c0270f411ffe4c9899c832b10145638bd109fe130c28f89db032a28cc62885dc8fe312045cc47e380d20bdc11e47b5952605be0b8816e8ee70d2c1a382bb0f551da627b87f88eb31eac04e8139183d1cf617b8c748c9710a423a844a84bf0f0458c813f00622d120b0c2d11091009e0b08907004e0cec179873d0c961ffc17887730fc6097c40386fb0f6a0b345b784ad093e2cec49983d109e613b43ac87f1033603841cc89d119061da23dac73d0df61f8c3da8a750c26) (ReplayFast.packedGroup 6 0xfc0b2814b0e2600243868ab512522d0c04180e903a20bc4183870706421424486862905de05b45148115191208ca01ec6090012004400986f9025e024c04780950e1a00f418a86ed16c223f201ec093011e0254097870d00761c640098039003e021c4268121042603d401e87130012004454d862b099a16cc37688550e0e2d8438e85a702aa036406f8817058a2aca0aac0f50e261f64089873118bd051e0aa8114825f007c0098039011e02540498087109a0484109803b0e32048e07a8876824306cc1798c4a807f00ec38c808f012a024c043884d003e00f401c8013001200443fc8609127a1c3455a89590c7a0cbc2df803f01d20c1c04186f912d6211c0a388bd04b20f0421588550e0e048c09086010c0a2c4c1d582de8247007c00981910366084c07a845b08be2c9c08a85e900a22aa2090c5bf0b8a1c7c589853f0b1a11f429383a90891020e04a808f0026002427281af125205ac1388971010503a604780950126213400885f70952187c0a383cf09ca06bc3e3816a807f00fc01e87c1061217d42bf812e8077023c04a8093010e213400f803f0076004441e842908e221fc23385ed09ee211c45487210ff21c344ac87c0810f007c07487190026002400881210df20a0442187210c12021c27b863d0b7e048c097c9ff004d048e01f803d025d021e04380090022004c09086f9003e03a438c812304260a0416682db05e21c1c42187210c120b7c0e880e301b600fc389803b08ce11dc388828518ee1c7c38e860303462d8423785bf128e17dc4ab863e8503004c00480110f4a1fe4193869d09ee16fc0d189ef004d068e01f803d0076247a043c0090022004c09086f9003e03a438c81230426144c04a8093011e1c4c26883af0e1a0a0442183210e4224f453e801f0e3200fc01d84f708ce11dc38885130e26134431f8a2b0dce1bac3778691010e068c1858117050e011c5d440878dce007c38c803f007613dc23384770e2216fc5128713010e01340898117015a0e841ab835d06b61b2c294871d0b960ba4424871e875f007c289871309a21c6401f803b058629d443b899b0ff20c9c34e8a2b01de13dc51282870dce1bac2338681061611dc0998711060601342cb81170d9602b41ab83a08503048400f85130e261344004801100261be40748719012a024c047803f007a00ec3868ab510861c841d7828107c61c7c301846f0bf617dc2bf8b37060d0f8e512801f0a261c4c4c085b102fa28ac37385a30d950ebe27b82818242007c289871309a218f42df80e90e3200fc01e85c50e3e04be4b288fc8243007c07487190026048c1098093011e0254090870d00122ad4070812f08ee1c4464182db05be0bc40e8870714c2233c07780510e260434117839d06ba2052097c14b007e00ec008846709ee211c16d82f10e0e04bc23584190bee10fc18484ad09960cec5fc8720825f180c3e0802706422c6a091c039007611e40d982f3024504860748719003e00fc01d87f909ee048423c84668243007c07487f90d3a1c64289803d00721c4c00980090022084c0708a75024211dc388899b025e0a1c51586ed0dd621541858a610e0d04be18780e10c2e29d41618713064e21dc34e87f91142085c0778a2b0b2e1ba437386550d9613244cb4121807e00ec3b4846681d3007c0048011002603a437c812104260fa44c284f7035e114c21a808f025e0e4c242852707ea0f8c0b5412f803e0024008801301d21be4090821301ea0fa414087210b622614282841b08ba0ebc09783e68503004c004801105010f9e07a8095007e00f4389860907ce18a4217871f070e15e436185d30b1e1b2a097c985091a13dc004801100261be40d78711083603d422e85130e2604bc3238721098e182428483e70c520cb4217871f0b0a1c1c3458c2a885f209417185670bd50f9e38985c30b8a27621d7c01f07d2004c004801101d21be40908213130a13dc0d7871101ea1c4c0b583af025e191c390894b0a0a21dc2d885b30b462ff21d7c0130012004437c8121042623ac1aa88f901c6270c388801f035e10d4047803f00720ebc1d8840f0a4a020c436870700de2d8438e863507ce1c821f4c0130012004407486f90242084c00f803f007212b462184e911d60d541f4842f0e220ebc29183b0885f10d41c9894f06b61c7c38e85450ccd0fa600f80e90026002400886f90242084c25689c311d613ac39088f901c6106c07a845d130a144c38983e9129e0d6c1ca871f0e3a04542c181730e0e1a2c282897b12190fa607480130012004437c8121042603d438883e90e3a232c2c0870718a6009a1f4c01f01d2004c00480110df213ac2d5872087cf319416282c3113616e41d2c655126503a61d28703003e06cc01c803b01d10e9620d801f0026002400880f501c22b5421f8721095a0a06323823997f2201a00fc70b00260044004801b003e17cc2ff8ab50472099438c4239807e00ec3b4846e803f2b3400f414986760c1a090c1ab007200ec38580e985e6046a020c22d014e08ba00fc093011e025400f82c30e1a1c2c16382c50bd2178c3ee87190026084c09080090022006c0208b290c820cbc17289f70d7203a407180210056213423989290e22052444440e9812a024c0478113008e0094388844108e62132020c093011e025400f82c30e1a1c2c3ee87190026))) (q (ReplayFast.packedGroup 6 0x14bc00d41b5836a006a0d4c1a900351436286801a89b3136400d44d789ae006a26ac4d5003506ce0d9801a88e311c400d447988f2006a23bc4770035120e241801a8823104400d44e189c2006a274c4e90035139e273801a881f103c00d44e589ca006a275c4eb003511fe23f801a89c7138c00d41af835e006a23ec64700350fce23e801a87e30fc41f986070c791c762fb86190e291c66140838b012915ce2568a3485730c9c2b9402790ba22fc1ca89d680371c7412e80270f3a0ae4013879d0e320b7c00d876f0ee717f41bc855c8e730bcc5034719804e1c643d8871d0b561e745b087fc8e331c7438c87390f3a0bcc5ea47198ee61c64083871d09121e7416183270ff2243427b87f5129223d23b9c76f004d1c6601387190edf16ac3fe47198fda1c643b78393026e0b0c63283e90fe90ae62d58a5c85630ae4158809c8ed30adc40e475991aa08c4025865a8eab16fc0974749855226a44e641b18362303a39ec4810ab10a36146821e8e3b009c2d987868b7718241618311064e04b443b82c90b761242334c3710fe22dcc01f45cd8a860d4a1efc2f7127109be041860082cf1734302826f0272059a00dc2cf05a2006a013c0270fda1c643b787db0e3a12b439e87390e920aa41ef875501c2298430a86dd138610fc51d864f14c50f7e38e880109e6137c4f9858f02961c643b7874905521cf439c80270fda12b43ed86150dba270c32a86690d4a1acc1ef81d103b21ff45ee8355087a10742da881687bf1b7430a822d0466082c025899918c60c6c1ef88868e931e743a482d105be1d2405f87190ede1cf439c80270fda1c74256879d0fb6074452e87590eaa0384472836106c629846418c3b0b42205462e822c8eb31e7452e81d10e921e1c38c876f0e7a1ce401387ed0e3a20043ed84f309be2f043d88b4113891d263c3879d17061e1c3a4879d0eb221ec00d47598f0e20043ce8759175e01f42fc8a690c5d1d6600e87190ede1cf439c80270fda1e743ed875501c229844cf89290f611d265ea879c8e7b1e741798acf0e7a1e1c20a8afc8e7b1cf42d787fc8e7b1e741798acf10b62fa400d471d8e321dbc01388010f3a18cc5b786350bf20b6c1798b38804f1c6440080270c3a1ec430c8ae10c3627cc30385ed0bee17d438e89e5089e0dac193858d0ae51c7640080270e321dbc30e81370f61009e3ce87190ede009c10781370f620b3416f81d1131a28bc11640279002009c0438768804f1d243ce8801004e0b6c19d82df03a21cf439c87190ede1f6c38887f501ea1bec43b87b1060e0c240e381270e3a02fc3bf87550fb22c9c06f87590f0e09443b4cae10c651d6607a82a90c2a08cc40c810f065e14240bf471d8f3a006c38e81f90ffa16bc3c340278e7a1ce438c879d0bfa0b042f982cd059e0b443d8801b0c260c9c38e8573121a163401387f48e7b1c643b7879d05e62b3c566884516860b842fe85ff059e1ec401a801b026e11340ff873c8e9318bc400473d98421c8623a838d0e3f16340e240ff871603fa38ec8010f3a07fc1bc8bdd15c2113c2fd855c8e3711cc1c847198f3a0bc441d8b8f05c11c56570844a8d37266c43b821501de1a6a389c5890611094e204899281e303c408941cf85a6094c0e7409b802a093404d81888e2310a41408600801300243d0470f80121dca386c0090eb11c2e004873c82cf00240b3470980123132383c00918b51c0e00489bc8dd300246334035801200d236fc0091305156600485588d9300245f346b980121c6a348c00916d50406004810083bb00240ee468b801220a2342c00915e119c60048a94834b00240d2464580121f7a314c0090e91185e00487c88c0b00243f0434d80120d321a9c00906a50f2600483c88c07002443443cb80120f2a1a8c00906a1173600487b8877f00241df45a98012219a05dc0090175162e00486c88b1300243d5409d801202722c2c38514a5160e2818a1d0a35160623984648af717b42fc82d905e20bcc378857b0e0115fe36f846a8af70024309832705860d441a9834f133621dc461890d040a03ac09786fd08de16fc27b8644804f26ac013457991b2009a2b0c56118dd15de62080268aeb20e401345739412009a2b3cbab004d159660e80268ab32db401341c5838a009a2a3cbb7004d151648d80268a7f297c013436f86de009a292c95f004d148e38a802684c3098401345158ac22d1a266c987004d12a64f58026890b21f40134449958a009a223c671004d10be449802687eb277c01343e993ce009a1f3c965004d0f8e2ac8026879f22c401343af916a009a1d5c89d004d0ea64628026872321d4013421d843a009a10dc21b004d086610c802687170e2c013438f8a8e009a140c603004d08e62c180268443161401342138b02009a0d1c5610e1d05562b08220825f15fc01341218af2009a074c577004d02562bd8026812715d4013408f8ae6009a043c545004d020e29f8026807f15841c8403d8ac2162201dc561071d00e62b0858a803f15843024013896a30ea004c0090e15004630d8630801300ec38c808f012a024c043884d003e00e400980090022048410980f5007a1c8432384e3047100f601d8719002600e400f808f012a024c043884d0242084c07a8877003e023c04a8093010e213401e84e5035e144c00980390242084c01d871901ea) (q (ReplayFast.packedGroup 6 0x1fcc31a862f0c32186c256815d0e5a1fbc27984e70ea2168445e8735033628545078b3b0f151a5e1c68092830b1a5c0c2889d0f5a24ac09b876a91530c4c54d4185913a1eb419381848d2f07ec6234295810610bc34b855c830b22743d682c3188e07ec2bc8083085e0df43b5855d0f961cd44698355121a29d402883a1081222a2059c27b04ea02cc0c28294917b0bcc20a8739116b2b3c38248b187161632455c2810716126a44ecb61113922a6041842f1326231a44ecc47113922860d481b5013922763f9861d0c5e1fca370c4d30c9a1b8244dc20f00a20a1457d899503ae0a8415384a4852b0a5404e406780ce08da449c61f0c421cb2444c1c7006921fe253850e8f8f2d143e381688faf1824093813b0ec20b0c19387d6827b10140fa81ff03d60b5c47a81d1027a1bb43ae80bf00a227344ce8a3f045e0e84156810d100203d40158112827b074450882d711ea07d42028393020e07fc0f586f110fe23bc28c819b0e8216cc3ba815d027a13c4244862f06761dfc27f87610eda0c9c21886de90ff12b409e85b30ee904f60ae887f13f22fb409e801690ff074405f887f0e861d740cd8051139a192451f822f055a200243fc1d110fe28443a0487f82ba21f60cd892711dd160614084290b011afe35f86cc8e670d54399843c90eb16cc3f9486d8caa196a3acc0a50d11090612087588b7709042dd4195848206521ccc241073121a6120890a90cf090463c48658482281242ac24118b91c561208714909f0904631484d84823142424c24118f514d61208534908709044c448178482205a420c24117b508461208210907b09045f144d18482134241cc241151520a61208960904f090455646ab84821aaa40ec24115e9206612089e2902b090456d480784822a32400c241102901d612080748923090424845938482164a33ac2410ce91ff61208a6a8d130904344454d848215323fac241143d1f861208a62899f090426747df8482235a3eec24110810eee12083ba8c9b0904326465984821962365c2410d951b4e12086d28cbf090432f430b84820c2a336c2410cd90236120808c8cd7090433547ab84822662366c2410d99196e120865a8f4309044e54647848227522bdc241123112961208914888f0904413415d888e12940ae861d026e1e3a223c15d0c3618644e084a502ba18742f685f707a21dbc223878f0f260c9c4698877142a09943fc80eb0f3613dc27d846f17922f12291c99b10ee099410388aa894b129429142018016005410045238af6186c30c861d0bea005c00c89a5140600d42aa8adf047112960ae84a50c3a181c3c785230f5608e2291c61d0f1e1dbc30385ed0bea15541aa83e506da1e4c202839b07021eac29144a58ebe05762bd86470c36186430e862303ea1f740ae84a51406125c56787250ede10141458741107613cc3d08b008edf11f43b744a582ba15ec0fd81eb03fe074430e84a50ef21e945678a110e55129612087dd02ba15ec0fd81eb03fe07443ef86ed017e2b3c3938051139a08bc161832714ea243415684a510291f7e0ae857b03a2181c2f685f505521f7c05f824105860c9c116864105d608cc0bd8be28fbf07ac0ff81d1069e04dc11683ed840a04bc2df869c82bb05742bd81f50c3a181c1f687610eca284c10943ed8af618740f581ff07da2b3c3d287df0dc90fb60fd81d107da1cac3ef872e87db181c3f08213130227fc0be83ed0fdb04dc3bc43ed8b8a0aa411682330bba083402585b50b4a274c1f647e184821e9c3be82a90dba0b0c19382eb1336081c47d82328fbb05742bd81f50c8e18743d6876b0fba1f2c3efc13704251f762bd81f50c8e1dac0ff81eb0e0a2b3c39a81fb0f061ee60e88a1082bb15ec0f581f50c8e186c30c861d0bf217d43118555006a005c56783e50c6a05741a0c34105b515ee2bd861b0c3227042fa855d06da1e4c2ab83550c3a1e3c2f685f70f7208e43af899b0d3a08142df812f07020e341cd839d0dd2101402884790e511f6e5078a150fb310141cd83a1009e264a3e4c47d0c691ee62bd861d0f1e181c3d5c3270a290afe04b82be8af717d42bd855d07ca21423d0c34102b915ee30d86190c3a005c00c800f0af62692323c61b0c3217d41bb855d0c32186c1bb85f70f62186430d81d10c8e1e842fc8a03138207ec56689ad1422269a323c6190c360ddc2fa85550c32186c1bb85f70f56191c3dc86e50f62005a3dcc6470bea186430d83770aba07ac3c947ab8c3618642fb87b1001d191e30d85f70c32191c10985f506ee15743d587b189da113a3d5c7a10c36186430e8607134a280c2e289c103f626b415489ff141e28542ee84fb177d1e8630c861b06ee17d42ae81f5176a13b452d44a58f0a082c541895b184e1df2251c4a309491e760fa884e8b8f171c15185dc803710440da801a8f0f07d457647818856135422543f187e61562120c3f1048116061c585808edf139c31a457383e624aa1f8c57307e218ba296c52d0e3b138c318457388fa15cc1f886328733066c1cc43298c260ca238ac17112c105de309817684bf137412f4669890219a2323c3f30e2906c617b81b081ff11ec07f452d87e61c72289c4e310c91226289848889eb144c27a44878a26121a20bc513082d104e28984128a1f144c287401b8a5a006a293c527003514ae295801a8a5f) (ReplayFast.packedGroup 6 0x2d843a1411f80da1c8c07a88770e8e000c30e80a388fa18ba036c7450146000c17981b308fa0d1c1a5828f029e088c5a182e1066a06340368483023d053e179814390761d045a58b9f1255028e3ad874505e616ac2d9848f0ead024e103853718c20ba2042c143060900fe04181210126087c583400389fe02144c28003064e00fc0b3819506422a3c452814f01d60b9c3db875b0e7e2e841be81ab01320bcc60681d102360a7c1158774810b00fc042819500060cbc19384ff04ca0ad417280a301ea053c19542e596861eb43d382db090217fc5238ab4856b13fc0018327065e065401f808502ce09941908af3056a053c19580eb05e61cac39182cd12522e8417285ab0e750b9650c81eb0e01053e27f8af300060b94304803f010a053c05684c109620c0422a85eb07b216541c383bd8d8a1b32180c2ed0ad20e1c36185910d950ad627f80f513ee053c22f42658f6e0b345a1890105e61dd439f80f513ee117c1728aa882cf00fc042819500060cb4197832709fe059c26287b7059a0b6c17982f10e7e1dd407a826513ee31fa0b3c03f032a000c19384ff0a36066c0b38af30f6e2d4c39f416780060cbc27f803f065a02b428d819b010a0f540a7c4ff05ca0cb419783ef08b215a42b1408582ce02140ca8003065a0cbc0a782f305e21cfc3ba80f503362c7a0b3c19500060c9c0b38b430f6d059e0428003065a0cbc0a7c4ff029e2bca04cc2f316ed02160428ad3080a124c2ee891b0d3d02160ca8979000618dc5e885c309fe2a4c0c8819500060cbc1938321010a1edc1a382f309621304395819f141902160018321010a24cc04c8740810b13fc5498191095a06540018321010a0d2404c834705e60a7c0b387750e7e1e34028865101ea0f7436e8592810b06442568003065e12f425884c1141a24a40cf81d1128219ac24b85ab010900fe0ca8003065a0cbc19383210f461e3c304803f0f2625e45e884ad098a1d1424983bd03220d240b385b30eed053e30484ff098a208449689db0a32053c2c883ff179e1f7210ac2b50d2100fe0ca87a3072608543cc803f15b108563048003065a0cbc27f841b097a0b945988b87151e02b41f7403f8a920e4c21a853f032a1e8c304800309fe114c01f8265042a03d4172845f0602124a132c00309fe083c22c82e50ac50656330826500060cb41978327064213fc0ca80ad081612b428f819d08421b8c5b7872a8843000c19384ff065e0cb41328661032a02b425684210fe32dbc3b046e396de1d1c1e287790b5e1ecc35cc15d0c65130e26188b909a70bcc1788724898724ac3b043d5927e0f52056c0ad0a35116e041855688431984132862300060cb419784ff032a247c156840b05ce177428c88a508b616441ee84210cb21b8c269419589fe06541f78c59127e285c1eac5c3146626dc1ea8519098620a20cac4ff032a24c234fc4ff00060cb419785e1107231641ee8bd089a7146428f819d09a519ae27f891b1711198627f80f508be000c132845b0bc2124c196832f13ee0fbc2108bd107ba28ca172c5e905ca116a2b1c56305d9116627f85e507b211622b1cb5517450f662ef85630925099600184ff16e20b9c5cd42158f321ca43af87930fe21e7a0dccbd901472d0c395408d96861d84505892a810b1dc439d87ef05ea20ec5a582e103e61ae2001ca4309fe203c4458643113e03ec07c85e10c22183c1748459050e15a44db8519010a19ac0468c591072198434f83d9074220f402980030429021627f888b0c22190c307880f01f6227c17482870bc211642b489b70a32147c07c88c104ca021448d8ac3033a028c1d083d90da6196432686cd0d6e1b8c37b84d306b60d742de8655037206f418d826a815b02b428c4085810a13fc44585e10c22183c22c89b7070e146436183dd0d9524ce27f89331116203c321889f0c22183c07d80f905d20a1c103883d136e14641d083d91072205c0168042926713fc197893308b617a42f0842308420bb42498207107a24e4203891b18fa0e8411983d9005a170c40b4939907a10145648a3307b20e82499c32d065e13fc07a82e7123e24c64148a92923f13fc5ca891b89fe2e4a485c41512151d660888759022524661618a75064e1fe434e890d0a16170c48ac6590dd5242e41d8a070df1241e1688a508b0b03d4079865b094a1b142c248138a52306417480ef1025110e072836308862e9a47dc801045d2366041855c8ffb076c4e44229968208a411681d5169a195447d88190cb61ff420e89fd095e042c21e8a4905dd08a647d881916820a9411485a111b223f44fe8bf3120e215247ec10b021e14d417682ef0a3605f441348fb90322d0451f88d70462075415284a5154e19b240cc04b18d113f65a085a10416081c46c88010cba065c40c851b17e213f440b48d9883e036c51b89fd120e1f7246bca3f046608bc15282ad040e1294551880090eb17fc168857e8f17161c4354787883e205a1f0c2f50f0d0ec61d983e10761010e1568043046506160c2878310ea22f43c548d585e6231e42d883b17d21c12462c589060d22f60ae862e90bf027c108426d841e2be20c0c205070204ba04cc2f1059a0d141a3868b0132060430f83051172217c13645938b26116a44ec76b05e22e320d4c2f1068a0d1c0d4868a8f171fbc0c285af0f05061644e87ad030a))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc003878307e61394228897d08960dac16f8bbb007e0c840c740998b2a15640d58099024a137427789ad16461dda04cc4750b2a1ddc330837d10760b6c3148099180e034411182be8cc306ac3bb837d05e62d0c41d82db170a072401886ec8317062c43f462983560bcc567837d02360b6c01781c90dd90b8e3a182c105861ddc3bc890105be1d740e8803f00a20b8c11745d18006274c19684fb0c7e1b3414385d10d8a2d341748389058a195440e8047073915a60cb8a4e8957169c2db86d2803f0d7c3c6801f08a90d7e1af848b96de1de21afc5590e4e007c3c4843507260b0c53a81230f0a10a4309899b10ee1a743fc86e901de11c4245835f06b2170c339448b850e16444f083a1073601342b489928873150c1698600803f158c2ac872706ee12ac3c68609087210ac1bc83550726122c00f85c513fe1a7427b877910e22c5c41b87430b5211c40cd84c511dd122e24582810f0a03d443b87790b4616c4312875d079e1f14376462580a21bec08a83a102de10243b344ab887217b4319443988721ae43c644398ab21c9c1aa8379085612ac30484390ef230d430080830a8618a450088708873156439382c3064e21dc3fc890d01d613dc3c2846908de10e423844ab858217e430b84ab0ef1172e1678c0089570c9c48687850c260bac4cd863f0c8203ac14384f7095611bc093838114ee228c1ce81bd008e12922acc64b0f0a1564001847e8b2b0bcc3bb45638ec6113c21685628ab315644be882b0896158e3bb85618e120b7a2acc55908aa1e322acc64b0f0a06543e4443987022c2221bc4e109aa26b2191c6cf1359094e21b85ea800f1ddc2d587890ac21d74191848f05e61c9c07084390ab216ac3c482df059e0b4437682cd0ef2123c17987270ac6182400385610eba23641ba877d00a2234c53a843d073a0e8420d82528ab30c8c2b185ab0f12182400385610eba07440f5825f017e2b3c39380e301c210e4475878508921df452c8051040e1e5c1ce44398e8610d425684bd035e1564037400786aa16ac3c4856311b2097c05f85630b561e241aa88d9000e15843ae820706aa16ac2b1878904be074424282130efa29645678726800f0c8c21c802b08760d542d587890ac6001c46c825f0b4618ac29e85eb159e0e9407087268ac715843ae8323041e164c01085ab0ac500860108029045d164e1638b4e8ac71e242b185610eba083c191859306aa123c179872701c2165417685e3074a18aa2cac20f021608bc0e882df0bfa15722c9c5630ac21d741078323087a17a417685930e4e0bcc2474593841e042c11781d105be0b343f645638ac21d7419184ad087610dc26384bd099612d43a181af0ac61e24247855905e61de439382c30c1a038c06d857b0bd5158e2638533174e189453c88428ac3232c22a43a585860b141d245598eee1d0c166894104be0b7a2a6c1d114b1121e27b852686470c8c39385ab0f121ddc567825f06f90c8e2d180130ab21d7430485b10cb21bac36585ab090e2b9c4ff832d065e1f842a683230a15156630485b10cb21bac36686c50d9616ac37d87890a9a156431f845f13a21f822acc785044617142ea838907d225743be454d80062b5407a87310eb1124e16287e10a99121e3c4877708c31e742bc445f8c7a18fc197850a88b3057413744558b561e22064c42908e603221ebc3db07ae0e82219c58d0d2d108623e871c87df1ddc3a189290efe097a1eac03f12510d1e2fb86190c361c0c3d889ac84bf07ac2194209844208620c7c4e507e60d1a08cc4fb0c22295459480ad0b0620a2064c38b07220cd4416403f96860b3412f818f007e03240f581ff0dda10b409d87bd0f8e046427284ef090e26b4230881e819300fc0c7877d04be0b340e88789019210a423a84710e4e08241408351135a13bc5b785ab0f190d460438c32841321741aa8359089e12b4278878d0c1224f431f85a70b0613ec2e887dd13c220d2064c03f01921e243c281d106a2113c1aa83d50aa211fc2f3890d0e4d03260c7838d0f0a1e2401f877d03a217ec20c85f10bee10b460380c910621e32064c8c10c1224f423f863f0a0a1c9c2df8051045e0814097853310ba0e0c2e582090bd61174064881c807f0fbc0c7825f059a07d40f581ff0eba1bb4216813b089611345ac87bd0fd2154c61a8b5701d62c44186859b16be0a041c6803e87df063c0e88b9d08521e143c4835108a20d5414983d5035e05aa0c7c1d1031e10843648a9f06aa158414083ef0f0910862398785031e17c40e883ef06a2113c1aa83710ac1063e0c783ff87e611cc1ecc0030f09063e0c781d10d921e241ec845106aa21721ecc3510f0a20fc2b0418f84be0fbc3c2847308520e2c1c8882d07b2063c28784e487df0d441ec800307e50f6612f81d10ab21e242258451085a0d5401a8703038e15442ef895312dd0f565e5888a86a313c427288c10f190d1e225899108a210b44448306866b063c287432b8b0e0fcc42c430188e22232172c0870b3d017602e8ae8856b06cc23f8124823b17144c085df0ad9041627f8b9a8173114456e809101720474415864b02090a3e1ed83d707350996216835084572fb45254219871e086438c418d806200cc595406d80da1d120b3c6890229047e16689010e8101b60368723023e1d6c07a88770e8e053e2d585b30eae) (q (ReplayFast.packedGroup 6 0xc4c3c68777159a0c9429640cf819e188430f8322819f10a402c8777148e2b340678309061a1c4c1908149036a104400d852f086e1e442ce86ed0c02118c0b04149864a1e34304898101a30324455888c819f10a452380cf02921bb441d82f10d92080c068414980b210a4566883707220054423801b08ce16241c081a906c5033e2148acd106e0e44393874308a60e4c2ca82f10eba18a41f74059819e25e40c480590eba1ddc0a48727064a1e0c62b809107d21e24114820509fa0eac0758ab882930df4567875d05e6097c3c48b7b05020e2c0e285fd05b5016602c877915be01643bc861303120a0415c88770bf6069202cc189019e25e430e8187043219ac0a486ed00b207dc217414987160a0421887c507220cd42324059819e016410c838b05021bb42bf836f00c217ec2ff83b306fe1c6426684170fce052456b405984320e2c140854501fe01a417b86ed006a0ec41d98059082d061e14b85c5019e25e430e82fb0312188c229839300b60c84197832d06321e241b2856b07020e140c386c30d8e18cc27b86b10cbe12b418e840b033a14721b2c5e50a6218cc2568555112e0d5421e8782830f2bfc2338307061220dc0c381a306d506260678453072606242c382210f120c6648283850d8a16842d688650dea18444ff42978b8a26042f18a9105d626d43214189819e25e431184530726016c3ae829703121fe443b84f701d614920c4c77903120cec3bc8b430eed0a5e09b83190d661b141c2846c8313033c4bc861d07160624166877683130c1c184818b031203562cd8296819f11f43c680cf01aa084c22a41a581d60e420c4c28108ca2bfc2fd85f7025e072c18340d58b8a31543ae858708a9033e06785c501aa06240d283810a6215aa06ac0cf08fa1e341b280d508ce03ac62980eb0bda17cc2e2875d15ce0c841938779104a0c241028187106e0dae34583de86cb17cc1c0846d0eba24143c4886f0eed0696067847d0f1a06241c089050f12225c0d2436388da1d720c4c0cf08fa1e3406a882d0349035623e878d0c122802067c47d0f1a016c140838b0eee00fc3a183130ef20b341b18719099a12a43f38599079a0c340c480d5019e0e421b1c47d0f1a020c22a425784360f7a02dc05b0eed0696003878280b70dac3c1805b02bf001c3c64091832e0cbc1b2405b86d61a143c18091097e12bc25d805b0c662dbc303877905860c9c081c49110ed024602d836b0f060ffc34289c30c8e122a038c19f187d016e0af836b0f060ffc3428071095a270c323877901221d0c26f805a812303840cd828b101a12cc6418917081601de2d08a0c80b70b3431684ad0a92000c3c2810709e626b412a870d013e0244287805b00ee262c3ae82f10da901de16689c30502021c5d88907083210f421f836305be074460388d70df613f447e405b859a09543868091034a16fc2e28281010e2ec42cf89070832095c081843d16861bb45d2833f00b601dc2668525075a02f2323c2c3064e184c5078a7513360bfc17e869d0ff212542cb81bd136e0a2c290819f0c8d057e1b5878307fe1a143c4839902ba1d0c5f68633095a137c4d6854102be1de416183270c260bf434e823f1481057e2a0815d0d0a000c3c28783059a0954437870d0eba027c37d815f0502241c399825f17b9057e62985c501e620bc33685e50a762a9421f407186d60ffc34287830d3e1d0c25f819b01c218bc5ba86070c32186c3bc89ad05860c9c1e886410dae0ba417e863f0652057c2cb81bd135e01c44e9469f8c6a137c27983d313591a5e2fc86308d0b11f43b786350c5e135c30c89ac8cc311f445e45599682262c2bd80f5130a18ec5af44b9890606cc09243ff86d61e0c39382f305b617fc2fc85f316861de41ec862f08fa184c193800313021e141c5847b137211aa1eccacf06fa097c3c481d105e62e9447282db12aa17e4518436b8eee0ffc3be836b09721e342ac84ad09e21d0c31287270ac60f62312c19b11dd158e21482f308ea123c5e9455987fe1df425c878d003f27e400f44b98eee0ffc3be836b09721c9c2d58789027b123c09e82df0ee6172a25cc0990e8624bc5a9877886d70ffc3be86610ce61e341b584ad12950dae1ff877d0eee1984339878d0ab21c9c34b858f0c12252c2d585b10f121a143bc82cd06d621bc3a1875d0972158c02886cb06aa1b9c31283a101ea175422f46978c0e187c31587790b621a163fc848d123119ce23e84e30c3218c2330c437003d18a60cd86490af7083c4c589d7169a0e1436188130c9e14a414481d505da01042c2418f886a063a1ffc3ff0c521ddc33080030f0a0c943c6894b0b5612b413b8788864b000c3c28429148e1c9c4478743033612cc406866b0b8a0c943ae8c53105e1924077857a864b2d2c17883248cd72a0406446618cc20f543c646618eee18a439386090b56168c2d8878907e22f344a5898113fe1d74196832f091a083c40c87dc8c531ddc17984810b2b0b6c277c5ff148e172a1f7c6c90f11032614080c887ab11f4296436b82961ddc1f7832107a9015602a823086cb03cc611850302fd0d1e1b2802b004a045a136c783110a1ddc22585f1085a10a43848685180e1e143c4818f0efa0e34136871e831f1e0c0c7878d09e20d1c319418f8f061ddc364845481a30b7c49082cf05a20dcc376403f8eee) (ReplayFast.packedGroup 6 0xee40c381a10b7e248c6358381040a04820cec19d07110ec61bf81950c260c9c1eb83b10e5e26043fc863f17d6170c1d98a15141e1f6c1ac89d306bf0d7c49143b186fe033c239866b0e5204dc1d8872487af16bc00383270c260dfc06781950e6a26043fc8a0f142a18fc5f584f70b8626dc39483d707b226e413043d98e6a1cbc244835b13ba11921ebc3270c2618fc2df8981019e17ec1eb872f06b61f6c5ad872487af184c1d584cd04421c921d9c7250e520ec6178883b17f624aa15cc15d0e760ae42d7800685730ae439285f9076228b439443b189a61ca215cc3b105721cba1d8c37f019e187439586070bea0eae193813707160c2e4cd863f040a1d5215cc15d0c3a1cac30385f5061604dc15c430b8726088c2c641a1880a0c2c4e987dd0d1e2a4c56381a0874b264c32f8a890da50e462718634871f0b0c2f5437f88fa18d423e84e7134e18ba1b7c5b306d715741b4c1fb000d0d960ff821311990d8e20a8006846b27fc4a5848d099d07c62c381f10fc5040e2e284050816100c0c381031736190c31e820d0bbe178430788390ad61b2c11a87a882071714202840b080613fc28186750a72274c37a8c6c810b0ccc042403383fa1574019827a8113040c260808882070c4419382c30c1a2a74081435f8712264c361804f07ae1b2a1a2c503065e022c611816f02fd0c9609788b101d10c8e28189230cbd0c7626b8b5c85c703d45528be084bf136412f42bf88e619aa14ec547000d07a60f48006853300640078017069d0a461c78352851b07c4003426d9106055212fc25f09ce302212fca6709d61d3a12ac5b30f4508d62808b96845716b42d0840500a20e842a789cd0bae2cfc1568a930c8605c442640a589622cea012c4050d961f74361838911460e7c01280a50b5622040c7421b802624545154219965202b4336421596fa001a108c32f0fc2200455041b58b621f72082c20f18a62e6c082846d01d613dc4d9879a82870bc41118142835316cc00341a584461d145a582f110762e7c1704159885205620cec6c510c9063e35f8368831b11c441641898e6a11c439b418789f629fa0b0c4af0879057e21e841f083a205a0acc4710dd1052620e84b7087904f62fb86190c361c0c22740cf80061cda04cc0030fd5016e0c2879880b3000c3cd403f843608d2013c61d02ba1eca00fc6130571001e0038027003e11f434f401f807e1df404c8107000e188c013814b00b61ddc18f86b30d8a007c24481490f0a101402c8789091e0bc43ae895d18ae0e2202cc03f0efa02640038027003e1e0c20286230296016c18f86b106b601641d0804d0fc10266393803f000e009c04c878307b21dda02cc03f003e1e0c0838489000e188c013814b00b60c7c0a486b30f0a1b1406782970711007e0038027007e1df4278801e800f1e34013803f0efa001c3c180990e4e052c3bb81090eba01441718059027a06bc272816b031a172c16f81d104da2734238878501ea2aec08a80ab0d1104f63bb8455007e1df40038783004e026409e872680b3009c084875d01321c9c01f877d11a6082c3bc8be514b1009e3a1803f0efa009c3c180070f1a1ddc1ec87270d0a12fc31240278e8601643c6815f0eba009c393803f0efa016c0b0835f0ce6066c312815911b9058601f877d095a18942714027807e1df43ae8777159a0bcc1be88450ac617f424781d1071a1e242c680270389057e084877680b31ddc02c81090eb9016602d877706261de41668acd0e4e00fc3be805902be2c9c07580f505be1e140e8842908e216a4142844d173a14341408c3516ad057e02d803f0efa1ddc1898779059a2b34393805900a2057c08980eb01ea1e1421484710b5213dc30486410c7a0b9c2eb823082bf014406f815305be04540e887ab14b1016602888e1147e2bac06c80df080e0b7c400854c807f01643c280030eee01643c2815f0f0605843c6803f0ef20b34566872701ea16ac3c483f110de314c3ae415f82be058602c87850293000c342410984460bc4608892a80cb200417640598726016c229805908ee11cc23d87830e4e001c3bb806502960c7c35986c5070a033c3c488cb00b211dc239878308f61c9c03280070726114c02d814b063e1acc3628385019e1e243ae846d07d1033e003878d00b6052c18f86b10d6a1ddc48282810292036c0718161074a0bac0848a5517e2033a0b0c321064e1f843bc809f0c3a0b343868b2504aa08aa0a4c9fd17e6033e2d0865880cb016423d872708e61e0c23b845307261d0c25f80e103360e640488111022e23fc429851b0a4203ac01284190bd213dc05482610af6111c196821080b3033c3c1805902bd00fe02d8313007e1d0a02cc0650e4e033c3c1805902921d0c0c3862f01c218d4256891702c226020c3c1870eba01943bb838b05020bc443a82da830f033c3c181490e860194393818701c20e4c2ac8685033623fc08884190349061e3c483990cc101960c487790eee2b3c1be8c0705e60164032834b068a1a4414c829d026e0a041c5818f025d01960c487790eee2b3c1be8c0704460bcc161818700b20afc46182810716063c146812f0b160a440328124831f17d4317418980b22dd20c3c059030d002638582150011061e31781618c3a0c9c3bc414980b21a7a067c18f019e13bc3bb40cf8e86016402d80cf0ef2))) (q (ReplayFast.packedGroup 6 0x1c1c00342a7878a001a152cb0d000d0a862b2800685132f5c003428596d2001a13dcb61000d09e647a8006849f093c00342758f2a001a139c25d0f8909c6516800684d309743bd426790f2001a12cc7e5000d09464c78006849b181400342499192001a10cc87b000d01e603c8006841309c400342038566001a0fec251000d01f603e800683f7093400341f9856e001a0f7c25d040507b612e825883cf09e4003407f80fe001a03dc07b000d078613a800683bf09ec00341d783de001a0e9c1e1000d07360f38006835307e400341a783fa001a0cac1ed000d062e15d800683131874183416d80962992020c20f169a00040c48195045e01040b680450b0a2d7c1768529031506561078b4d03ae074c32786c3032a25cc177856f01ea0e120cac1d3041e2d340eb864f0512062c17680f3094a0a9c120418b8d86179c2b783850c7626120c4c20f00a20a1444d8afb132a075c5af82a705421954430865a82f3036c49a416f8642217c2c4414d85ee025c0d3810082630924003410584e6001a02fc28101fe0e2c03482210412017c30140c3883a13ec30883b50c7a17245108583043227f40b08ac9015a146c32d86bd0d0200ac0a680c30caa291409840f98b8a000206ac64d0dee16f2066c60f14d9015617988c7159e216c0668379069900b61798a0710f62b3c38b4021883a2f0c33f86d280030084016800108f2315a000c20f00aa00041184055805a0084083820f000215c407c85dd072e015436c8c1a8003008401681b300020a7c560832106920d0c23e82f30f4500060168021020e083c560898b105e15c441285e70bca05e4000810510ce19f40b783830fee03f406080d482df2b04107882502f203e42b88021020e00b408282a50cbe1b1c1c284571735041607c85dd0b620e5c20686d900a903e615683f681ab0e542d98441000e1fac23f879b05e619c2000c021041e041c560882502f220bc29d85e7131608bc11882a9055a219c152865b0cfa1a5406a80fd0002077a06ac20f0ae2209441785df08ae18f2066c2f3123a1c24226403385e62b3c39c841501a900b6016882f0a62083c01080cd05e6216c5678033166a08b2019c29f0552001c0fd803301ab0d342ae40cd805a20bc29c85311582083c41281790042088c02c81870206041423d85dd08ea00e442a83d10ccd00b64c5879f1316008409b8b530f650086010820f169a20bc4128571103214ec07a80f3019a0a9432d84a50d8a01141c2822f005a176c1d040cd95f626843df40218e52083c066873f13161cec41785df0ae20354010873501f21cbc1c18737031220cc54340f98a620dc41b740218bce230c10782ed02f214e429d85e5004203e43974021841e0e0c0b7843f0042164c3ea416f8706230c10782ed02f212d426386cb0c9a19e434980fd000203042208395117e08c40ef827f054e1f7207cc5e705da0e4c0b784b5098e1b2c361838501f2205c42a89a082df0e4c2f2843f087a00842c9865d0d820f6c1b340d5819a1cfc41785e71186083c17681790ae214ec2f285df13161cec06a873710d203e422b872f02de1cd425e843f12ee146c056802116f21954346416f86e2177c0b782d1085a23d416f844f000e0744256822d04ce18aa0b7c531032a06a206ac0cd0e7e20bc2f388c3041e0bb40bc85710a7214ec2f2898b0e76114c06a816f0852062c25684b109821b2c33c844f01fa0de405f870103430b3c596418b8bbe179c298873b0c56062c05f8195000e09a4133822c832b2dfc43d8700831703f433c867d0c9e219c4d0416f8e6a122425e843f072600842c987be81ab033439f8a8709ee2bca066c5c5041e024c5608571105e177c29c80cd064217cc06a81370e561f0418380d506fe18cc2508b63020609442ee82a9000d03361bf83d10c7a0cb437a8c6b13a5024e06a837f01ee05bc04983e5019e062c29885fd010621bc066418b8aba241c0f581ff0e01024e049816f01aa0dfc5b18541019e241c0c584290c020b3c38081ff1011062e049816f16c6062c39583270c2603542a0837f019e241c4c081950bfe0b3c380836509121b7a0cac09302de2d8c1bf80d50a82033c48385610c01062e06a816f0a820dfc0678907059a15845d840f781aa18ca049c0d5012618ca066c97f0e49024e06a837f09b61274049872b07621cec3098327019e2604041826f019a0b3c380836509121ba2049c4a1093a0f3406a82cd093e2ec41868331039a096407b82cd067627b4049873a82df1cec0b78093812606820b7c73b07621caa07bc62f01ab17b415c4093872606541bf8093019e1c94140822105720ec4395816f01ee03520b7c38b05020c84198816f0bf6021c2e98121040a0bbc17480eb121e227a0b7c38b0502025426682050b7e2ef206ac38b05020c241838837031609842fd84cd0b3612a2049c22306fe033c140838b05720ec439582bf0e6a024c07b8309060e20dc0c581cb04c217ec06a812e81ef0b3439440938642162404f85ad17d61bec5e28503184605bc3208643113e05fc2ef85e10c1e024c07b8ba7102d06561bf8195063106861bf872f080a06845bd85c50a66061c2ee88110b4216bc2d686cb0d5a0abc0558521095a2dba0d0c37f0e5e10140ca85490766088c37d858d0342140c0b7851e834306842d083a5880a0d7c1d241a1876a) (q (ReplayFast.packedGroup 6 0x2d720a1c47d0285030e25780c284db0ca413682fe86bf17fc1eb4347889625f41eb416b82d600ca0b2c16500650c2e2a181eb10d50bf6179836285af11fc17986448567000c3fd426f89be00ca016c02d07b502a6054803284bf137401942158be217ec309830a8413138445b41c183f20d0a0d7c3750429051617e82ff048604ac13741338a0a126206bc4d709ce27d2044c5dd0b660222054c14b04bd022620287d280af0b0c28586e70d021b2c099859714ed00de3ba87250c1206bc3b88057000602443b682df0be617fc16882cf059a1bc43b0801d125e022443b83270d3a1fe44cd803301d62fac27b828700fa11a423780a9086a0e8c24483a7006d02a61c0887701de1db43b584730eca00ec58a869b0cbe109c0e0405785ae16e460380570ec2182400182c310ee0c9c34e899b0eda03ac5f582870862035c0938a77037a165c12186a90955015e2dc8c0703a21824104803303362a5c57584b309fe169c255876d0b6e193433286bb06be1dac02b80eb0f7a05140548765068e217406440a9880e174202bc19b0222045406f80a90ba2015a104c13b0566058c03c82090b120c120d7c1af06e502265b3808886e70dcc16f8929034217f42ff82d10ec21bc43b9855d0747000c3b688770ff203ac27b846908de0e8c24443738be60b7c1b4849716ce00cc001876d050202243eb8761060e1f021afc5ab07310cae1888862863b10a42398b0a8563000c3b6426f87761a9a0d5c1ab0065050e1e98143063a18c2127c1f9069508d6132844a844f139401941af8b660da20d2c91108f905ce3ef866c82e306bc019414389ce18ca08fc73f0ff630dc3db40c785ee0bcc3af406d862621ca019c0330ea21d14063875702e20f140a182f30e821c8c5bd806d0ea605cc3ad811f057e08ac3a54173818e10620b8c0c70b5e1d5a08fc03308fa144c31a40e986e61d8a063c11f0eb600cc3a880c707f21ae2063c22700661d4411a859b018e1d2c1b88b0317ba1d040e882a901d208b2063c235047e00cc3a8811f0eb60574210858f044e05c40b9874713f212b45e88a150c2617140d287f9058621dc4cd8a77040e0aa43ed84fb018e194c51e885682e700cc3a8811f0eb60574113858f02e210844fc84ad17a217242e288ef15921d4c0b984fb04de1d041af83aa846b047c3ad815d0a82163c113859f0b7e08d40b8874a846b150408f875b02ba167c2df80330ea22c0c29f80010e8105c60198751084210142ee85b505560a8c0c389d30e9a2a4c0b88642844f047c3ad88bd044e0cfc1e28744844f047c3ad80330ea205743198ab70a820ed412786f9081a1d1208fc2b10b46047c11380330b62182411a42b18b66047c31182b10e8e31c41e282f1026e1d02158c62705610c1e1908ae68563047c2d9822715ce27fc19084f700661d4407c806d0e821d4c14681f9085211c40f0813111420944195803b0b52063441b87c0823f020c019875105621d141838711023d0c1e0198751059e0b4437c81ff0ee50ac63a285f9044e00cc3a883f111ee2b343a587410e461d2413c42278562089c3a585b300661d441838745078a103420a82f30df21c8c3e88966860f16cc21b418b92ce07ec1698c35118a062c0f042b18b660ac2113c5b3044e0ac61b48744844f00cc3a883710aba17f413c874481d3081410783e70106084c07441f1859e24220a0c42b07b101ee16a8307061204c40a28141013a0964158807b03bd053e214871a814707e40f84033829e1d1c051875b0b620fa43a282270b56168c3ab808306d21184217855d00661d043a583550e4629d4469805114e21f7420483a0829f1d14051814f0eb50fa605185b30eb50f9e140811f80da1d4a051c74501461874317847d023e0f9c0518b530e460244114820709fa067c51189d115722954639886487cf1d5c08f8223044e01b43a983e90e96028c30e8661124e1bec061834511de0eac156835f0b8624da1d5c993133a20a208fc0a3023e1d12137c2810c3a15e40fb81e50df20b54218826e81471d1c1d580a30ede305a051c0a30757184c1138327058601b43a98281034a26fc17482eb0ff227ec5f5869d019a081407584f70b7e0f9c3ab83a50e9609842fd83aa87cf088c3a9822707d20f9c3a5838106461f6c1ab86d2886f1d040848744883316ac3ab422781f206960d28740841b17144c68103030e08342ee82ad044e16842d6880710c21f721edc3db0899105e178827081e303640784415876a17f413c440d85a209e2201c57b041e1ff218ac0d9022109b609986810cd902b625e860909fe2a64445851b015a2ca418a8714847709b411d408b8586022c53943ff883e037421f43f785e60fbe1b38ab505b50fb62d58716869f0f241e583bf07de0d3c1a982f31686269409b82db0be60fb44cd43ef9406301c41143e5843220ec1ca86f282bf168447285510b5a14d429b815e87c71d8c1eb844e87bf06a456543db8352073413243d98bee0d9404d826487af086416f81a904c90f460d486f2805b073401a4007805a001a019c033000d07c60f8800680bb017400343c59216001a1dacb7f000d02ce0598006872f2ebc0034395940e001a1b3c739000d0d965a880068137026c00342b18562001a12ec769000d080612e820086930f8c00342bb92da001a15cc70f000d0ade12e8abe8567) (ReplayFast.packedGroup 6 0x67c27c83aa81d317cc2fe81370c622ce400f80e90b19046e00e82f30e7603c40858771016a20140e881a9055204843f7803187b604c2017c0f102161dc405a880505c20b6c5a181d105a21ecc379801d035200bc01882a902361cec4e681210f9e1fbc1ed80e8823706ac0b5811b006609bc4684121855208b430a88d314ea05b44e6880101b61fd2085c2f1054d03c609080f10e7604243b881bb039a06a437980bf03a2066c32481670df60244085815b11f5059e09080f10e7604243b880f902cd06ee0dd89290f6506ee090810901e21cec1cc87ef0ee2066c324813714ea234c0b380d9021604540ad80eb01ea264c3fb899d0375042e085806482cf0e643f7819b11ba044416587cf01d60dca090c1670fde04841cc873a824304840b387ef07d60ffc17983750ee20aa43b882db16860b8416787b303a207bc045822d003a20020b3c121039620ec17081e30ee2059c39d8acd108a17f42ff82cf059a07bc01a87b31842113409b872082cf20ec17081e30ee20aa40e889cd045a066c32482a90c2a082c0b380d90f41072e09082f305e21cec3b8819b0c4a0aa4324861502ce03bc18a41678336146c27b87cf101a0fac32a864f0d86059c2b4880b0cb61fdc1c28c6d0b01059e2d28816824302d440284ad097e1fbc09082f10ee20aa4428813185e21dc4179873b03a227343e7892500061fda090c4bf0fde12b41708951107600d462740b5816a1cec2d980f185e60f9205bc1b3090602dc25c40b588aa0bc43b880f106420cec19b8339026218241db86410b7e13dc2d9816713021bec3f78019045e1ecc2c48331016a14ac26a84e101762d7205ac77107fa104405a87cf0b1a01441cf83810242072c10f81048377053c3e7413188aa03c419082f10ee202441db8beb019a16c451986cd13a22ae440c8a23040e31ca097c7dd102e03bc55c40f382720592078c5b301e61154178877101e213141cc8625152e1fbc3e784f7000603e42c087f681e303cc22a82f1014203c43f740f388aa0bc43b885b3026205c400c80f30fdd0066097822707c60fcc00c41318b66115417887710262049c0dd87b3027608641e88928837718242d880a50df602444cd8877064e092c10380ef019a2f144d789d10052010a098c5b308aa0bc43b88003012203e437d80a50b621fdc09887b3133621dc1938207019a2f1436689d118e6288a098c281059a0c144d182a50262072c2fa85d3064903c60dd80f0845f0c9c22340f186be03c20ddc623095a1354270894b00da2d7415b82bb0f6503c63b880f908960c041f987f70f9e16341c680f500a2159c59388cf01e2037c108416788aa0bc43b885b301e7028430485b102ce03d407941678df6066406d80e302fe01940ad816680cb012c413806482ff0cbc50e83a702fe0bbc0668507040e205a0ccc759143a0442079c1350b621bec0798199002606ec40c82e7127a033410d41bb8c12197c5d986ef08bd066607980ef01421bec30480e30216056c33684a50f561ac4294822f062e06ec129862a82b72064156820714f504d605085b1058616ec4cd812310ee0c9c34e8a750ff2081c07780cd0436038c08bc26b0605028609680a0813b1c4c09c809c8143182426580e10b4616c46418013087e283436981990d0e045c09a80a102b511562d983e4888f0c4c161860903e7266c10385a30b6205120f1c1f303c61bca220c95d0a320e2427d83bc88071e7c3c9840517a22b24563850316f61bec1d243ed8bfa27c4188c2d1137507663ba8311021a07440ed81d503b21e8c25288d3156a0b7a086c05101de03cc07a822f021a30c4400431181ea1fec21480eb0fa6100c38d41d9803a07640ea87a306ca129446987b6841f1dd455c804b01d603d4077820f07da08ba107c0f501d60b9c10788130d860c421f6c77503a20754494865d0f6e1b1c09b83118ff6053c1c489230fa50ade15b831103520b8416685ab0f661834189807d03be079c19e823f0d3200ca188c2cf05a20fb437942b7856e0b34220831115790ade22082cd095a0ada220c5af100910de16a82d30dfd109e03e816a88331dd440288cb0f45095e12b8690868f01e403e858904ea1c5c16a813b0e2507b6001831881ff10a461080c90b0203fc14086170522128a097c227068d025e1f985f715a213844564019852605aa007c00f0532006400b8353025d02161e6809703da02121fcc3d90c690c0e309830314361902130c4f701d609820c7c5b30509011e0fd809b027e0c32015c18f0fba011c01589ce866b0cd4235416382760a920a5c07f03bd02060a580808067058c019416982d200ca1f4c4eb00650f9e274803280f301e4019407d80fa00ca0d6c1ad00650f6e278803280ff01fc01943d989e600ca09fc13f006504e609c8032827704ec01943ab87561a220c5c1e90315058620e816087af17fc2b043c58be621d21dbc6090c7d0e9e1978c2285cb188440d40bb8c3e0b9204dc2d3013502ce05d80b2874715041da401189ae00420a0c2cd028103fe14080fe850707dc5e3426b850626c2123c4ed0c65004623e801080eb19b4351888704d601d41db824684d709ac2da807482eb05d442b42e583fa0b9202fc48100bd0dd617b82a78ae60dd204fc09f0b120a9c01984bf07d50dd65a5883b0de50dce0a787f68287050c30c861b0ede)))) (q (q (ReplayFast.packedGroup 6 0x196204dc09b0022283c309804701d2000c161899b0d3a1fe41938877040e170c27d817504960bfc121831f0d421aba04dc0b3004e00440748161018a289c5f989fd02ee000c04d818581fa1f7c33c40fd840e0b1407e4177835602fc20f843f095a109c0a287a505fa1e3a0a2c61d00862d4c37f40c5816605840a2802700221bec0ea81db01860a6c06280c10b260bac112832f0b4226dc2ee854b0c6e29e20b0c011004e1ca40018b7b012605261408736828b009c4aa80e9028a10f42568b6f07ee1e3a0a2c02700221bec06185a106c210ec36983450cbe26dc42a8c2d0a4102ce02380b30e7d05060d68032812b1634219838d012900be1908589127a10442434015840e0512008c015005e004404b41398272041602d8799039a07ec0218893117201fc19f8104827305ac0b2807d02761c12008c01101ad00be023802e822f21dc19389fb060500be017801101ae02ce0748031800e1e8a017c01102e202cc11180e9005e1e8c17c811708fa0ae2017c01102e2045c017847d006100be0748011026e0b3401780a903fa058c58e81e6805f03a4008802f026f01fc129412589a2066208bc0270166012c5a08011002a03a407684ad07d2270c3db887713360c9c1618a750d3a081c08b40b3804e16ac059801101ae1e8a085c61313361a6c0de87f900ae125412540b3808e02ca02bc12314ea21dc3fc869d01de015a06ec1090ec102ce00880b301af0fa43e440b381d206a2008c01500221e640088015030a11f404bcc470fe5004602380970096038401380110216025c02580e1004e004425b84c90b42298437d8c830fb9004602380970096038407480dd004e04dc47180b3024a11f400887c907a6139c47c80d714060a6423b82f1078a09c2059c7d30eca11f40594137895a1f24092c77501ba0436074810881bb011c06e410b888a0d8461d891714c2009c641807681bb1e8c05bc47d0f92139c52d862e812f011c074809702160d9c179802701ba043400382f308fa02da06ec35b01be168406e8445087a2cd44aa40dd86b612dc26480dd12862c140ea878681bb037417081d1108104361b181608217025c01385ab01d2001c179836703660d8c127883b0de1025e0238027021603a408684430f4603e437d81250f2604dc20d8c0b07fe04e435280970a6e075416282070b42070c10a8244812f03e404b809a8273106c01386c50caa0e1c29b82c5040e087c547413788fa1e6c61c81e316ea1e3a092c02708860d6c1ff81490b5a21040ea809a821b12b43e487a28217011c07481b30ebe1e8c17b824e81bf0394513409b804e168440b40978a0a0f1a04ac9e90129005601385ab002900b61798acf005a0b8200ac0e9002a05dc0038acd08fa138c34b408782e2089c0b5816500f204e417c8589049a0d0a00dc25901760c8411e4015808e005200cc2ed05de0b1c108401582ee0064025801501bd006607481710031005612b80e907e60f7c1ea831101f2049443b87b70282025c04d8015107608d43c0844d09c21c0c12c80870676162419987110a22006a04dc311163a1c5c16c81fb04ea026c462830d0676129c00d40df84ae088c2c6804b02ee037c08f847d084225d42fa85ed026e007a06fc02704ae0b3412e87d30df6043406c80df05be07444e68a59055a20040c9810a821b29844678c83021a03bc32d81db161d09864c8804304c103ce079824c84af095c09587bb0ee908d61ef823484c305ac228816500fa04ec1a6424f88fa093a12ec47d09c62fe212bc04701d204240bb425395a20d1a0bbc7a3025711f41c841298c120c4c19382c30bd605dc17f8641025204ac337423d8b7e0eda117c33508c908b61e9862f0c360fe4501414d87b2053208fc7b7064e056408f422195560e042b3418385ee11ec0c141b78fc224f20cbc1b7032e1e8210fc5eb0c720ba210ac613071d082e1c581e283df00dc3ba82e1107630320f1c3270ff221dc10a826083971b2c3f041c7907630a201bc2f1006d044611189d103b204420ddc223041e076442741b793a22fcc4fe85a10fb906a60848774816706540fc82f104ba02cc1a541a3959e1bc20cec2d90be6024a0a7c121040a15f20a6c26f0e59049607580f5029e1fea01fc475173a2bbc0a681250d1600fc348418380d2088409281830d16095a0c4caef173a08f20b3c2cf0699058641d86e4828f01f40eb824882870f6c319412186b610140b0811b833a0e6a035c1df03c201e403e81a300d5042e028810d022903c609f816881d316bc01340b581ea051c49d40758f360bd41ca883b15c901c60ca882280970dfc39f40478b56009e013879e80870b4c023403187d22fe2017c17102d5009e05a88050286042c3b880b5100a009c0db82cf04320b6c16f82a905e607440e38233045a1cec0b680450416129401787ef02421ecc0c480910642209c175402f81e202d40188804804f03c40858771016a00bc179873b00e21bcc05f82d105be07440f780270586234c53a80430cda1ac418f8613064e2fac13640438096010c0ad4027816a20143d98027027618bc19d89a280e30bcc39d80f102161dc405a801d00e20bec16682df0df602440e881a9055205b430a80750cda1ac418d4071803a0bcc39d810b0ee202d440287b302360b7c47680e9095a01c452b41319226101447783570a32) (q (ReplayFast.packedGroup 6 0x20c2ae845b06ee163c038878f05860c4c193899b0b620052038c00b01060ed40c580bb186a0994047860080cb06cc23f822702ca20ac13089030172149a02fc00b0106000c3cd842908ea2e0401f86e90f1e10dc3888c350899011e150800a803300643d1805f001601943ba804707e21f4c3dc8065008e002c1f881071252047a023c77500061fec1408063008e002a032c00b010608e445981f505e20c4416e406380160aa404187d3011201444ce85bf030208c202fc7a30016103410c84150e2d011e109830b0891006602380530031011607a88cf02260e1c022806508461172029c00b010616cc00581a106d2103413c8773069a0dba00cc01900a600fc3c9805100c61e6c2d9805e80c703d405a893b022a054c4a5405f801611c4214815905020c04104878f09aa27041a883a3086d014e2628625007e1e4a00cc019044e041c11183010f36048c3c785b3010d006605286fb000602442d8879b00321e4c2d18024808f011c02f80530b660424005840d00c61db4091876106ca062c378406380160fc404184710852056414082090ec20d9416686f10e22207c617405f820e014c01b8b6700bb123c00540538016020c3af8239031d011e02985b30016089c023840d007a06841f183790de1014e08385b3008e00dc0e3404780160a843af403f8a7e002a01ec8cb001500b631089c08033002c064825f04ed00462a4800b8022006400580e900e21e62013c1fb03a60782008c019008e00f40088b7b004d004611180e900220bf41798367005a20ec4228291090211d41e580948023004402e80030f3610a423a803f0dd21e3c30e82470c962a0425689c10b1e100a01fc01101fe082c3c7403d81d200640088027018e014c3af800303f201d42148475007e0c641c9803d031100fe214805f007d011e03180198022009c02e800b00321cd43cc819b01222034259810d0ed6192437d808c803300640238161008e0044013805d033612cc32480910df62034046c5a1009b1f74526812e808f0ecc00c801100ba01340488047011a04342e286250d3a12b43f840478022000c02e819b096620340238011021a1d9415f876c809b004402e80190122013404685c50c4a1a742568b6f0f1d023601381ed0021013600880030f3601740cd84b3057e1e4c406804780ba004431284ad0006009c2d086330136181c0268a0c80330044013805d001603a402387f30e7e1e8c0cd81090eea0244324811101b2083c40081d9003101de024839c80bb0174046800b0022000c3f58077004e024404b820d0df6027c3d687f9064e082c27d80cd074a1f2a04fc00b0f3203a4082809f059a05340b183970e09023604b83db00ee01745b786330c36023401385a10b5a0044311800b0ff21a7427d86e11679023601380110456083400187a701921eba02ec00b00ba1dac086879880bb02bc01380770022025c074805d141e28542d685a11676229c3ee405d80ba1d84084878e80bb023402e875e815f025c1ed80270022188c00583dd0b422dbc31986e10bf22fac07483270ec2105c3c7409780ee025c02387a3020e03a40058011021208640f780bd015e1edc09b8365059a1c5c09d816307f605a2057c027002221dc07781d90376076c05740bd804e004400187fb01d212b449283e30fa60d540288af70742076428b81148167173c1db40978016025a04fc00b00b61e640748139059a0d0203bc0b300ee0f6c07b83db035605ac04f8293089e17dc319409f87b604f43194077801601dc3cc409b80221014013839f12220e241ac83bc80ef002c39a80e900e30d9c10c88b480c703a40238030804719ec07e86548017002c0088023097e066c07083eb122e20342c18011004e030c03b402381d2018c0388109004e0044011800315be1db4090820b0ec901c6013801100461d7c001869d13361e6c2df85c5029d018e031802301d201c406e808d94de2d0c116860b067601e609d8ae280e303a403180230ebe1e3c02ec61d03f2017403e81d7028e052c4e0826f01e1017602186ff086e0172031c023008e03a43ba81090f45017609d871300f20502011c0270022002c5a080c301221bec11482070046036c0cb4023840e009c32a88648017011c074806300161cfc3928729032a134c0ce400b804e004400584bf07d6030c0118a0f142a05ca011c0e900c6031c0088003004601741b38ab50da9008e0088027001612fc06183ff01d21014473802312d2039429985c5019615b2031c011004e002c25f80c301be0fac1ff8003030a0d1437d886c8017026c00880030166009c0058613141e285434e87f9064e26042e184fb00c605241d840638022000c07480c700a601744db802280a70d9c03883630345008e013835b0235002e04d800b0e4a1ca417881b8801703a404d80c707de1d7c0fc81ab0f1e09442c4806300f202f41fe802700220c84066809f00162fcc4fe86cb0cc601741ad83a111ca008c029405d8022000c01383190ebe1e6c0c187928017026c06381ab0022000c07480b300ba002c05f808d02ca12b41ec826f002e03140e8837d0f1e10dc0b140c5804e25545d680c4811b04ec069878f04e21d8202ec0c7035603a4008808d0ebe1e3c3cd81f904a20514198858900fa075c3e1805d0202052c1d68412818b009c00885a10186039c0af867706c2) (ReplayFast.packedGroup 6 0x27d42c78131136e1f342908113033e0aa44018801048101d601e80550502024c09780830502241c01e8633007e12b44e1806300ea03dc13783d9011501d60978633095a18bc477808d06aa01d40e88164811b111408781a481171d9444a82a91006030c2c786150b6a205a031c12f0c5e00540ac811b00bb077c19f805c80ab000c00a80990e6a1dac37d8091002a1dac0978633007e12b43e588ef0c4a018a026c007009a016408380ad0116046400187930ebe030c20286fb00aa0aa409540558df60a04001808301a612b41a287d906aa0d7403a80c902c21bfc05f84310a460232026c059000e0054056808b050200fc244812f0e521e4c02a80e90ebe0624061809107021bec1ae83570c66126c02683d90b1e2702056c10d01fe040404180af069a016404182810862007c046c13d05aa1e3a045c0150f31018e0cf83aa804b2b3c006c0cb05c1001e01280150106001c04c82b3001a041c1798acf12a2041419580ad16861eba006c00d0565001e2298025002a022c3f980630e7e001c08c87d3011a1dd420282a90df6030c095c5dd0b8616d436686d30d961b141c4892306461ed43364119830600fa031c281023204ac0ad806300be1dd2095c0f1030a240401f41198106044c0ac80470fa601d43e8877481170094041808b05e62b3c4a885b3020b05641b380b3869a01d2045c025001b16cc00a811302b2046c0ef81e7002e017410c833d0406096c0068037078613d4037402584aa01640458024813f085405c86cc8117027c22980b30f460bec083860901a200543cc875f097a160c04580c30b461bec1f581b4811700543cc8119011500963c7802509f61fe204fc45301661e8c06880150f321ca43c9875f097a027a068c01502be07e406881468167011c01f408b802a1e643d187930ebe2a6430483170d661ac435b86c50712248c14787e1102a02cc36940258f1e1e8c00a8799097a114c4cd820b01161a743c982870b2216c401240e98e521e4c4ce875e801b00540418075079a0f04602837b03be079c006820304b5034660281de80ab1e64394879311e21d7a01fc281010603c41c581c501f9006e1ed864a802b00540978421007e006c02a8058803700fc23a80d101d200fc22984750852006c077c6e90f1d03a600a812f084203a401f8b5300b103a601f808308ea0a0421480e9018e00fc0418475050215d411740e988560b940a280c70791027e20285b10b461102046c05f020901ce0a7818b02c500fe00a812b002a027c03980e9007e033c1408092807f00fc0c7808f011a0744097800301de05d4508876c82eb074409780830502241c0b2ca11019503be04186e50f9a0b4438840e9802a027c039803f031e1ca4001812f010603a4388879a81d308040e480350ec612b41ed86250f2501ce04f8015010603a403980030e6e0a04049819480e7027c00a818f032e03a40978083000601cc0c9876d01de0a042148711120e2ec40b287610de20c3c1ed81748327064c48940ef825e020c3b6828108521c444838bb102ca0b043b086f1064e0ca410b801d0d3501ce04187650f9a200c140842917621e9c193887714ae2fac06680ef02da288c0398848832f027c0748083032b06240c9c35500e9027e00a81050006025c02f8083021a027c09786ff0f360a0438882d5003e1e3a0c7c12f0842063c0ac81d10e5200fc023875f0f26000c0488a59139a09f415687fe831f04bc210808300ea011c01f83550106053c0c4818b82d208641a641898ebe1ca4489879282b7000c3fd828100c604143ba41458c420512008c01102b5002e2e6800a830b0fb4005418180221062015c011005505de0d7800a82eb2cbc00541738342002a0b5c415001505a6206800a82cf0c74005416583e2002a0b1c36b001505860d3800a82bf0a3400540a38146002a0aec267001505661b4800a829f0ed4005414d91e6002a06ac01101a9052e0f4800a82930dbc00541478692002a0a2c439001505061eb800a827b11640054139917a002a097c15d0015048646a800a823f1e2c005411b852a002a089c29d00150446334800a821b08e400541058af2002a041c08300150406242800a81ff0f3c00540fd885e002a07bc011073103c6109800a81d30ebc00540e78892002a06fc577001503761d4800a81b70a0c00540d997de002a069c6b90015032e24b800a81930a2400540c79702002a062c285001502f6457800a8177237c00540b980221b4205ac0110a7902be4a2800a813f22cc005409b91b6002a04bc1e5001502560fb800a811f07fc005408d83d6002a044c5550015021e2ab800a80eb157400540718abe002a036c543001501962a0800a80bf07d4005405386da002a018c371001500662c3800a802b006400a873f0f46014c3ba80310552002c17980530eea017c16b82b503a223a202fc00b00be1f4c20280030ff610a423a828103ba11342a983f480bf1cf400540538016020c11c88b305ea07d41f0855b02ce0b7200ac05300290156001801b80160bcc21a883b00aa0684170847503fe1bf200bc27b0015005600c87290b66002c30480470ebe017c23f803f0df6019400b8015058217fc5c084370f1e0c4c19381f2802f002c23f81e9034e099437f87810412112c00b84ad00da006c3c74015807e011c032847f0f02002c3af86fb0c12))) (q (ReplayFast.packedGroup 6 0x460078011025e00143c9887d0e510046007812f02861e62007c03f0006088c00287a30f2618242e284051302029401485b112f21774197832d0f1e168c2d9829f0d56029c385891100561ca2002c023000e00140078acf00ea0bcc4a8834f020e004c01480cb0985003e002800f0022008400185c5030e0e4c02c879908a611ec25f829707d60d14196865b0d8a0e142e085b50fb9004601f800305ee01a400c81ab113208ec14f80210b8a061c2ee85a50b6a102c365800300b211ec3f08296801f000c0028111007d00160118007000a00440018023001e024c2f980f912021c92007c00f01ee0102008c005006600440b382b100270aa400185c500250046039816902d6002a007c0030046171400880930be624043928103001e0052009c1030bb900460118011007a004c00a8139000603e40148761059a2d0c16f833b00f2007200ac169002e00bc0b1401180620f6c008844e801f0aa42ee4005800a003a009c00301f21daa007c0030b8a008c09787290f3200fc07b869d00321e3c007801501a612b41ec80db138210dc03280bd010e0d5404b8035087a111409d85e901c605bc184400f8032008c06280d3002617bc137800e8087000c304898113fe05f42d185b101c22b5410d404180061714000889c80670bc4019403f804e1d7a019c05f17be017c08f40238046009c01e87750b6605a400b8149005f05dc0b9834c80532b7c00140238f46008c013c0f90005008e2d980030ebe07e40af8ae706420c9c3c780db0136009c03d86fe8043000c05180f90ebd007600180410195005e0b485fd00da0e5c1a9401584e6005404b809507910056001813f04e60f3400c8015010a0f243458061046e05541348b32802b04fc31083cd003201b40e782d3013a0af403382690619004e0af8019009900462168140801f17d42fe8065149500160b380588007000c002800788fa04e2002c0050006001c00980630eea00543f9804b001e038437d8a611906197c36386ef008a1fec1c48a2b007e1f4c02888cf12ba010c25284010ca21764426400f802a1fcc025877500220aa437d88030c2a005c0e889cd02da1f4c252803f024a003c3fd40178552185440180550fa6284416f82c1059a1edc1318116802305c400a87f30096056408987d300a205e400b84ad0152265c008811b14ae09243db401781da04dc07981de8027000c0028007002616cc00e801702b20bcc45d8acf06ce254409687a4802f132c0ac8609010618ac09680bb01c2005c395401f81421c9200ec0150ed6048439a80170f5a0c9c09188a9133604a406685b10776081c05a4013800a001c001801f002603c401485b30c1216c40b8801501060564010801700de12b41f381490b46046c1aa837b03ce00cc538843d003a08fc093841f0496008c3d340298b621d942d9860902b2008449487250ec2015c5078a7106ba042a010c15906f9007e2d98015002603c402d8159003e301402e401f81060522009c5b301060572002c005002a1e643d184cb0c12007c3af80210f26252c1ff86fb0b4616c40508013083623ac47c835d02a204cc011c6cb0092205a009c6090996004c072815302ae054401186cd083a1264283865b009e0ab420480b08027004c22286cd06ba008a010c0f1002a1e642658083007e014c3cd401f800a1e8c00a879909962d9400a879901a2028c0508728800b007c00380030f461e4c3af802f020e16cc00a87990b6200141938877133603344fd8021040e085405a83bb14e2004c1ae80c1053500163048005083601c418b86b30d6a1ac40248029008e17ac2d180b880e318242d885a305921b2c1dd86d30052012432e80b514f10126162820718d61f84174402986ba012442583a10052176c11940058c1201dc18b86b30d5e1b1436d83890086008c0028a7901720ee403840778c1216c437d85a305921b3436586d30d8a1b9c1c4845f008617541cf804f0fc206dc32f817b05d60b1c0bf4047858a0b1c32b404386ba01da017c0070f46007c3c980030b661d7c39480150f3201440bc86fb005e03d44c2893b022a142407180110d1100be09a805102f200bc18b86b30d621b141c4842512ba0d7420484930ca900be30485b10b460b2436686590d8a1bac1c4845f0baa257200fc255000e000c00f8107002a1e643d1875f005e1e3c193899b0416081c43b87f9019a1e6c2d880fb0042141404f402f802a1e641c982fb00861e6c2d8802f062e1acc35b86c5070e2a3c28285a30da500be00a87990b62120c0b880f10726020c4a582c90b4612b43668427005e1b1421b8387151e253427b80eb0a4e103c07e8089029600d409d868304b1007e001800701e20e4c00a87990f461ca400f8609008e010c3cd401f81061ca43c783270442007c140879a80e3170c22f4047883603d44c28221129a142419683870eb21b0c07181bf05c5001e00380468087020c07880e7099a0374021821d1121018e1798acf12a20b84047871680ab03c40c282de80a723ac1aa8088809b014c038400f85c60b146324007844616cc0c04003800e013401e806300aa0bcc5678025055201d44a880030dfa25441e583bf07920a0406f8b430dca1e9449b899b0b7e0814007407585e6023c1704055800e013401e800300aa01d406782b101221bec06180d301ee12b413783d91386) (q (ReplayFast.packedGroup 4 0xf4004c00301f2000c00780050016004c2e28011001200643b2400980061714002801b08fa002400c800315be1e9a00dc0030b8a1f4c00cc383150a00645484011801e004c2d981b3000e004200cc2e70ae10046001875f00221e8a009c00b0006171400287930e5203d45424011860e0942005c00f001602dc12a400b8006003c005879b0ebe001c3d18609002206cc28a832104a10046001800f000e1e8c304800500761ca44c089ff00860c8427b879908e210a40c6846715fe17b441b830901dd002e06b87a30b66035c3d1860900061d7c0fc815f13020c84193878f03c2077c00581fd00fe00b2005c27503f2057c0ef807b00fa002c059400f8026003c00185c5030e00143c984050bba00443948015000617140028793080a177406984ad1592148428181910156000c01f80f904a21aac190827d023900460028793080a04bc311828b027218cc25683d904de2b2429080111382140c046858f06ae1f7415180d48027001400985b3002a1f4a009c00f000617140c380050f461e4c30484bd0b620edc2d184050b061b2c2ee88810d5a09fc42a80ab055d00462038834801f003c00880050f321e4c02c803f0026005600185c5030e10142ee85c70b6a169415581cb100d004e2148475018e006c097824703f2057c0ef81b10101) (ReplayFast.packedGroup 3 0x61714000800f001a00140038008800b000c07c800b002a0012004c00301f20602002c00301f2002c00480050022004c01c801702b9004e00180d3095a00240ac800505e224040fc806b0be618940494011801206a4006c00301f20034007c00f0011003600680030c1200240028011003e00e42d9876b130205640b48321064e03640a6876114060d9431082750de100462d981090011003600681710b66000c0088ae700120c84193876105e20702008c00902d2182a005c00500161d92006c02700120034007c2f3004900360048623006e002441d800c8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438475 : (runProg 6 (evenMask 217) (s2438475,get4 s2438475 0) p2438475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h3 h26 h27 h28 h32 h33 h44 h52 h54 h56 h58 h60 h63 h64 h74 h94 h96 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438475 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4151,(R u1 Z5 1),(R u1 Z5 1)⟩,Z911,(R u56 Z2023 56),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z295 u69 69),(R u7 Z1139 7),Z2264,Z3443⟩,⟨Z526,(R Z1472 u157 157),Z2389,Z3868⟩,⟨(R u71 Z733 71),Z1765,Z2676,Z4007⟩⟩,⟨⟨(R u1 Z37 1),(R Z969 u91 91),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨(R u7 Z335 7),Z1183,(R u101 Z2311 101),Z3517⟩,⟨(R Z596 u74 74),Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3936⟩,⟨(R Z779 u32 32),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 (R u54 Z2754 54) 56),(R Z4029 u26 26)⟩⟩,⟨⟨Z141,Z1028,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z389 1),Z1235,Z2343,Z3641⟩,⟨Z637,(R u96 Z1651 96),(R u121 Z2519 121),Z3960⟩,⟨(R u1 Z830 1),(R u101 Z1891 101),(R u56 Z2807 56),Z4088⟩⟩,⟨⟨Z183,Z1081,Z2206,Z3351⟩,⟨Z453,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2366,Z3742⟩,⟨Z687,Z1729,Z2594,Z3983⟩,⟨Z891,(R u101 Z1932 101),(R u57 Z2924 57),Z4121⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z921,(R u56 Z2030 56),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u7 Z314 7),(R u7 Z1149 7),(R Z2275 u124 124),Z3469⟩,⟨Z547,(R Z1496 u94 94),(R u63 Z2401 63),Z3902⟩,⟨(R u71 Z745 71),(R (R Z1791 u3 3) u33 33),(R (R Z2694 u120 120) u124 124),Z4011⟩⟩,⟨⟨(R u1 Z43 1),Z982,(R u121 Z2093 121),(R u54 Z3178 54)⟩,⟨(R u7 Z341 7),(R u56 Z1195 56),(R u101 Z2322 101),Z3525⟩,⟨Z605,(R u63 Z1568 63),Z2484,(R Z3942 u26 26)⟩,⟨(R u96 Z794 96),Z1856,(R u54 Z2762 54),Z4054⟩⟩,⟨⟨Z157,Z1051,(R Z2164 u122 122),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨(R u1 Z401 1),(R u57 Z1253 57),Z2347,Z3661⟩,⟨(R Z651 u69 69),(R u96 (R Z1656 u94 94) 96),Z2541,Z3967⟩,⟨(R u65 Z845 65),(R u101 Z1898 101),(R u63 (R u56 Z2815 56) 63),Z4100⟩⟩,⟨⟨Z187,(R u54 Z1094 54),Z2219,Z3375⟩,⟨(R Z465 u26 26),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2370,Z3753⟩,⟨(R (R Z703 u74 74) u94 94),(R Z1737 u33 33),Z2613,Z3989⟩,⟨Z897,(R u101 Z1940 101),(R u57 Z2928 57),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z932 27),Z2055,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u71 Z320 71),(R u71 Z1165 71),(R u37 Z2285 37),Z3475⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1509,(R Z2434 u127 127),Z3916⟩,⟨Z758,Z1817,(R u54 (R u37 Z2703 37) 54),(R Z4021 u26 26)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2106 121),(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z360 u136 136),Z1209,Z2332,Z3599⟩,⟨(R Z620 u5 5),(R u96 Z1581 96),Z2488,Z3949⟩,⟨(R u96 Z801 96),Z1868,(R u56 (R u54 Z2767 54) 56),Z4058⟩⟩,⟨⟨Z161,Z1058,(R (R Z2169 u74 74) u122 122),Z3320⟩,⟨(R u65 Z427 65),(R u121 Z1271 121),Z2353,Z3668⟩,⟨Z658,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3971⟩,⟨Z864,Z1905,(R u63 Z2824 63),Z4109⟩⟩,⟨⟨Z258,Z1108,Z2250,Z3386⟩,⟨Z497,(R u96 Z1431 96),Z2374,Z3769⟩,⟨(R u7 Z713 7),Z1752,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3993⟩,⟨Z903,(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z947,Z2064,(R u121 Z3136 121)⟩,⟨(R u71 Z331 71),(R u71 Z1172 71),(R Z2299 u173 173),Z3496⟩,⟨Z582,(R (R Z1522 u26 26) u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3924⟩,⟨Z769,Z1831,(R u101 Z2740 101),(R Z4025 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1020,Z2126,(R u63 Z3227 63)⟩,⟨(R u71 Z367 71),Z1220,Z2339,Z3613⟩,⟨Z628,(R u96 Z1638 96),(R u57 Z2499 57),Z3953⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),(R u54 Z2771 54),Z4080⟩⟩,⟨⟨Z179,(R Z1072 u69 69),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3324⟩,⟨Z441,(R (R Z1336 u94 94) u122 122),Z2359,Z3696⟩,⟨Z671,Z1724,(R Z2590 u118 118),Z3975⟩,⟨Z877,(R u37 Z1910 37),(R u56 Z2869 56),Z4117⟩⟩,⟨⟨Z287,(R (R Z1127 u94 94) u118 118),Z2256,Z3424⟩,⟨(R u27 Z509 27),(R (R Z1444 u91 91) u124 124),Z2383,Z3811⟩,⟨(R u7 Z722 7),Z1758,Z2643,Z4001⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4153,(R u1 Z6 1),(R u1 Z6 1)⟩,Z913,(R u56 Z2025 56),(R u121 Z3039 121)⟩,⟨(R Z296 u69 69),(R u7 Z1145 7),Z2267,Z3445⟩,⟨(R Z540 u91 91),(R Z1473 u157 157),(R u63 Z2392 63),Z3896⟩,⟨(R u71 Z736 71),Z1773,Z2677,Z4008⟩⟩,⟨⟨(R u1 Z38 1),Z970,(R u57 Z2080 57),Z3158⟩,⟨(R u7 Z336 7),(R u56 Z1186 56),(R u101 Z2313 101),Z3519⟩,⟨Z597,(R u27 Z1564 27),Z2472,Z3939⟩,⟨(R Z782 u32 32),Z1846,(R u56 (R u54 Z2755 54) 56),(R Z4032 u26 26)⟩⟩,⟨⟨Z153,(R Z1046 u5 5),(R (R Z2142 u58 58) u170 170),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z392 1),(R u57 (R u27 Z1248 27) 57),Z2344,Z3644⟩,⟨Z641,(R u96 (R Z1653 u94 94) 96),(R u121 Z2523 121),Z3961⟩,⟨(R Z833 u145 145),(R u101 Z1892 101),(R u63 (R u56 Z2808 56) 63),Z4090⟩⟩,⟨⟨Z184,(R u54 Z1083 54),Z2215,Z3352⟩,⟨Z455,(R u27 Z1352 27),Z2367,Z3746⟩,⟨(R (R Z699 u74 74) u94 94),Z1732,Z2606,Z3986⟩,⟨Z892,(R u101 Z1935 101),(R u57 Z2925 57),Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u27 Z922 27),(R u56 Z2031 56),(R u57 Z3111 57)⟩,⟨(R u7 Z316 7),(R u71 Z1158 71),Z2276,Z3470⟩,⟨Z548,(R Z1497 u94 94),Z2404,(R Z3904 u26 26)⟩,⟨(R u71 Z746 71),Z1799,(R (R Z2698 u120 120) u124 124),Z4012⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z991 u28 28) u148 148),(R u121 Z2096 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z342 7),(R u56 Z1198 56),Z2325,Z3545⟩,⟨Z609,(R u63 Z1569 63),Z2485,Z3944⟩,⟨(R u96 Z796 96),Z1858,(R u56 (R u54 Z2764 54) 56),Z4055⟩⟩,⟨⟨Z158,Z1053,(R (R Z2166 u74 74) u122 122),Z3317⟩,⟨(R u1 Z405 1),(R u57 Z1254 57),Z2348,Z3663⟩,⟨Z652,(R u96 (R Z1658 u94 94) 96),(R u54 Z2548 54),Z3968⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),(R u63 Z2817 63),Z4105⟩⟩,⟨⟨Z189,(R Z1097 u150 150),Z2220,Z3382⟩,⟨Z493,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2371,Z3754⟩,⟨(R (R Z704 u74 74) u94 94),Z1749,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3990⟩,⟨Z899,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z935 27),(R Z2058 u120 120),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u71 Z327 71),(R u71 Z1167 71),(R u37 Z2287 37),Z3488⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1510,Z2435,Z3919⟩,⟨Z759,Z1818,(R u54 (R u37 Z2710 37) 54),(R Z4022 u26 26)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 Z2109 121),(R (R (R Z3209 u94 94) u118 118) u122 122)⟩,⟨(R u71 Z362 71),(R u96 Z1210 96),Z2333,Z3601⟩,⟨(R Z621 u5 5),(R u96 Z1582 96),(R u57 Z2490 57),Z3950⟩,⟨(R u96 Z803 96),Z1869,(R u56 (R u54 Z2768 54) 56),Z4059⟩⟩,⟨⟨(R Z162 u3 3),Z1060,Z2170,Z3321⟩,⟨(R u65 Z430 65),(R u121 Z1279 121),Z2354,Z3670⟩,⟨Z664,(R u101 (R u65 Z1704 65) 101),Z2583,Z3972⟩,⟨Z865,(R u37 Z1906 37),(R (R Z2856 u120 120) u127 127),Z4112⟩⟩,⟨⟨Z263,(R Z1123 u94 94),Z2251,Z3388⟩,⟨(R u27 Z499 27),(R u96 Z1432 96),Z2375,Z3773⟩,⟨(R u7 Z714 7),Z1753,Z2625,Z3994⟩,⟨Z904,(R u37 (R u7 Z1974 7) 37),(R u121 Z2938 121),Z4138⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z950,(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨(R u71 Z332 71),(R u71 Z1174 71),(R u101 Z2304 101),Z3500⟩,⟨(R Z593 u74 74),(R (R Z1523 u26 26) u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926⟩,⟨Z771,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2742 101),(R Z4026 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1021,Z2135,(R u63 Z3231 63)⟩,⟨(R u71 Z368 71),(R u96 Z1222 96),Z2340,Z3632⟩,⟨Z631,(R u96 Z1639 96),(R u57 Z2503 57),Z3954⟩,⟨(R u1 Z821 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u54 Z2773 54),Z4083⟩⟩,⟨⟨Z180,(R Z1075 u69 69),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨Z444,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2361,Z3699⟩,⟨(R Z674 u142 142),Z1726,(R Z2591 u122 122),Z3978⟩,⟨Z880,(R u54 (R u37 Z1911 37) 54),(R u56 (R u54 Z2875 54) 56),Z4118⟩⟩,⟨⟨Z289,(R (R Z1128 u94 94) u118 118),Z2258,Z3425⟩,⟨(R u27 Z512 27),Z1447,(R u63 Z2385 63),Z3823⟩,⟨(R u7 Z723 7),Z1760,Z2644,Z4004⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4156,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,(R u56 Z2028 56),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨(R u7 Z304 7),(R u7 Z1146 7),(R Z2273 u124 124),Z3446⟩,⟨(R Z545 u91 91),(R Z1494 u94 94),(R u63 Z2394 63),Z3898⟩,⟨(R u71 Z739 71),(R (R Z1787 u3 3) u33 33),Z2683,Z4009⟩⟩,⟨⟨(R u1 Z39 1),Z971,(R u57 Z2083 57),(R u54 Z3166 54)⟩,⟨(R u7 Z339 7),(R u56 Z1189 56),(R u101 Z2316 101),Z3521⟩,⟨(R Z598 u74 74),(R u27 Z1565 27),Z2478,Z3940⟩,⟨(R u96 Z787 96),Z1852,(R u56 (R u54 Z2757 54) 56),Z4052⟩⟩,⟨⟨Z155,(R Z1047 u5 5),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u1 Z395 1),(R u57 (R u27 Z1250 27) 57),Z2345,Z3645⟩,⟨Z644,(R u96 (R Z1654 u94 94) 96),(R u121 Z2525 121),(R Z3962 u26 26)⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),(R u63 (R u56 Z2811 56) 63),Z4092⟩⟩,⟨⟨Z185,(R u54 Z1085 54),Z2217,Z3359⟩,⟨Z458,(R u27 Z1353 27),Z2368,Z3750⟩,⟨(R (R Z701 u74 74) u94 94),(R Z1734 u33 33),Z2607,Z3987⟩,⟨Z894,(R u101 Z1936 101),(R u57 Z2926 57),Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z924,Z2033,(R u57 Z3112 57)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1161 71),(R u37 Z2278 37),Z3471⟩,⟨Z551,(R Z1498 u94 94),Z2409,Z3908⟩,⟨(R u71 Z748 71),Z1813,(R (R Z2699 u120 120) u124 124),Z4015⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z992 u28 28) u52 52) u148 148),(R u121 Z2100 121),Z3187⟩,⟨(R u7 Z343 7),(R u56 Z1201 56),Z2329,Z3546⟩,⟨Z615,(R u63 (R u27 Z1571 27) 63),Z2486,Z3947⟩,⟨(R u96 Z798 96),Z1861,(R u56 (R u54 Z2765 54) 56),Z4056⟩⟩,⟨⟨Z159,Z1054,(R (R Z2167 u74 74) u122 122),Z3318⟩,⟨(R Z410 u137 137),(R u121 Z1268 121),Z2349,Z3665⟩,⟨Z653,(R u101 (R u65 Z1692 65) 101),Z2551,Z3969⟩,⟨(R u65 Z856 65),(R u101 Z1901 101),Z2819,Z4106⟩⟩,⟨⟨Z190,Z1103,Z2221,Z3384⟩,⟨Z494,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2372,Z3756⟩,⟨(R u7 Z707 7),Z1750,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3991⟩,⟨Z901,(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z940 u3 3),(R Z2060 u120 120),(R u57 Z3123 57)⟩,⟨(R u71 Z328 71),(R u71 Z1169 71),(R u37 Z2291 37),Z3491⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1520,Z2439,Z3920⟩,⟨Z762,Z1822,(R u37 Z2712 37),(R Z4023 u26 26)⟩⟩,⟨⟨(R u65 Z71 65),Z1017,Z2117,(R (R (R Z3210 u94 94) u118 118) u122 122)⟩,⟨(R u71 Z364 71),(R u96 Z1213 96),Z2335,Z3602⟩,⟨(R Z625 u5 5),(R (R Z1605 u91 91) u127 127),(R u57 Z2493 57),Z3951⟩,⟨(R u96 Z804 96),(R u37 Z1875 37),(R u56 (R u54 Z2769 54) 56),Z4060⟩⟩,⟨⟨(R Z163 u3 3),Z1064,Z2185,Z3322⟩,⟨(R u65 Z431 65),(R u121 Z1280 121),Z2356,Z3689⟩,⟨Z665,Z1712,(R (R Z2588 u118 118) u122 122),Z3973⟩,⟨Z868,(R u37 Z1907 37),(R u56 (R u54 Z2862 54) 56),Z4114⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1124 u94 94) u118 118),Z2253,Z3390⟩,⟨(R u27 Z503 27),Z1434,Z2376,Z3774⟩,⟨(R u7 Z716 7),Z1754,Z2641,Z3997⟩,⟨Z905,(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121),Z4140⟩⟩⟩,⟨⟨⟨Z35,Z956,(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1175 71),(R u101 Z2307 101),Z3501⟩,⟨(R Z594 u74 74),(R Z1524 u32 32),(R (R Z2459 u64 64) u176 176),Z3928⟩,⟨Z773,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2745 101),(R Z4027 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1022,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z386,(R u96 Z1225 96),Z2341,Z3633⟩,⟨Z632,(R u96 Z1649 96),(R Z2511 u33 33),Z3955⟩,⟨(R u1 Z823 1),(R u101 Z1889 101),(R u54 Z2778 54),Z4084⟩⟩,⟨⟨Z181,Z1076,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨Z447,(R (R Z1338 u74 74) u122 122),Z2362,Z3703⟩,⟨(R Z675 u142 142),Z1727,(R (R Z2592 u118 118) u122 122),Z3980⟩,⟨(R Z885 u26 26),(R u54 (R u37 Z1913 37) 54),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4119⟩⟩,⟨⟨Z290,(R u7 Z1135 7),Z2260,Z3427⟩,⟨(R Z515 u3 3),(R Z1469 u157 157),Z2386,Z3854⟩,⟨(R u7 Z725 7),Z1761,Z2645,Z4005⟩,⟨Z909,Z2011,(R u121 Z2943 121),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4160,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u27 Z919 27),Z2029,Z3105⟩,⟨(R u7 Z305 7),(R u7 Z1148 7),(R Z2274 u124 124),Z3449⟩,⟨Z546,(R Z1495 u94 94),(R u63 Z2398 63),Z3900⟩,⟨(R u71 Z742 71),(R (R Z1788 u3 3) u33 33),Z2689,Z4010⟩⟩,⟨⟨(R u1 Z40 1),Z976,(R Z2086 u33 33),(R u54 Z3167 54)⟩,⟨(R u7 Z340 7),Z1194,(R u101 Z2317 101),Z3524⟩,⟨Z599,(R u63 (R u27 Z1566 27) 63),Z2483,Z3941⟩,⟨(R u96 Z790 96),Z1853,(R u54 Z2758 54),Z4053⟩⟩,⟨⟨Z156,(R Z1049 u5 5),Z2154,(R u96 Z3306 96)⟩,⟨(R u1 Z398 1),(R u57 (R u27 Z1251 27) 57),Z2346,Z3651⟩,⟨(R Z647 u69 69),(R u96 (R Z1655 u94 94) 96),(R u121 Z2529 121),Z3964⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),(R u56 Z2813 56),Z4094⟩⟩,⟨⟨Z186,(R u54 Z1091 54),Z2218,Z3372⟩,⟨(R Z461 u26 26),(R u27 Z1358 27),Z2369,Z3752⟩,⟨(R Z702 u94 94),(R Z1735 u33 33),Z2610,Z3988⟩,⟨Z895,(R u101 Z1938 101),(R u57 Z2927 57),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z926 27),Z2048,(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u71 Z319 71),(R u71 Z1163 71),(R u37 Z2281 37),Z3472⟩,⟨Z557,Z1508,(R Z2432 u127 127),Z3914⟩,⟨(R u71 Z749 71),Z1814,Z2700,(R Z4018 u26 26)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z994 u28 28) u52 52) u148 148),(R u121 Z2102 121),(R (R (R Z3206 u94 94) u118 118) u122 122)⟩,⟨(R u7 Z344 7),(R Z1203 u32 32),Z2330,Z3598⟩,⟨Z618,(R u63 (R u27 Z1572 27) 63),Z2487,Z3948⟩,⟨(R u96 Z800 96),Z1867,(R u56 (R u54 Z2766 54) 56),Z4057⟩⟩,⟨⟨Z160,Z1056,(R (R Z2168 u74 74) u122 122),Z3319⟩,⟨(R u65 Z424 65),(R u121 Z1270 121),Z2351,Z3666⟩,⟨Z655,(R u101 (R u65 Z1698 65) 101),(R u54 Z2560 54),Z3970⟩,⟨Z859,(R u101 (R Z1904 u69 69) 101),(R u63 Z2821 63),Z4108⟩⟩,⟨⟨Z247,Z1105,Z2222,Z3385⟩,⟨(R u27 Z496 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2373,Z3757⟩,⟨(R u7 Z710 7),Z1751,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3992⟩,⟨Z902,(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z944,(R Z2061 u120 120),(R u57 Z3124 57)⟩,⟨(R u71 Z330 71),(R u71 Z1171 71),(R u37 Z2294 37),Z3495⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1521 u26 26) u32 32),Z2450,Z3922⟩,⟨Z765,Z1825,(R u37 Z2716 37),(R Z4024 u26 26)⟩⟩,⟨⟨(R Z87 u74 74),Z1019,Z2124,(R u63 Z3226 63)⟩,⟨(R u71 Z366 71),(R u96 Z1219 96),Z2336,Z3604⟩,⟨Z626,(R u96 Z1637 96),(R u57 Z2497 57),Z3952⟩,⟨Z811,(R u37 Z1876 37),(R u54 Z2770 54),Z4063⟩⟩,⟨⟨(R Z164 u3 3),Z1067,Z2188,Z3323⟩,⟨(R Z436 u74 74),Z1316,Z2358,Z3690⟩,⟨Z669,Z1723,(R (R Z2589 u118 118) u122 122),Z3974⟩,⟨Z876,(R u54 (R u37 Z1908 37) 54),(R u56 (R u54 Z2863 54) 56),Z4115⟩⟩,⟨⟨Z284,(R (R Z1126 u94 94) u118 118),Z2254,Z3417⟩,⟨(R u27 Z505 27),(R u96 Z1437 96),Z2382,Z3810⟩,⟨(R u7 Z720 7),Z1755,Z2642,(R Z3999 u26 26)⟩,⟨Z906,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z964 u91 91),(R u57 Z2074 57),(R u121 Z3149 121)⟩,⟨Z334,Z1182,(R u101 Z2310 101),Z3505⟩,⟨(R Z595 u74 74),(R (R Z1526 u26 26) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3930⟩,⟨Z776,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2748 u118 118),(R Z4028 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1023,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z387,(R Z1231 u120 120),Z2342,Z3635⟩,⟨Z635,(R u96 Z1650 96),(R u121 Z2516 121),Z3958⟩,⟨(R u1 Z827 1),(R u101 Z1890 101),Z2806,Z4086⟩⟩,⟨⟨Z182,(R u54 Z1080 54),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨Z451,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2365,Z3706⟩,⟨(R Z678 u142 142),Z1728,(R (R Z2593 u118 118) u122 122),(R Z3981 u26 26)⟩,⟨(R Z889 u26 26),(R u54 (R u37 Z1915 37) 54),(R u57 Z2923 57),Z4120⟩⟩,⟨⟨Z293,(R u7 Z1137 7),Z2262,Z3430⟩,⟨Z523,(R Z1470 u157 157),(R u63 Z2388 63),Z3866⟩,⟨(R Z728 u143 143),Z1763,Z2646,Z4006⟩,⟨Z910,Z2022,(R u121 Z2944 121),Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438475 ok2438475)
