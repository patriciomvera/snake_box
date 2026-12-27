import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342673) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 119310502125765) (lf 1908937)) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 14027432081) (lf 16040730801)) (node (node (lf 32437539397651) (lf 15033172008) (lf 32437539397651) (lf 32437539397651)) (lf 11585104751532957909034) (lf 68725987057741) (lf 14093889002893577404510)) (node (node (lf 106113677893777) (lf 15033983072) (lf 106113677893777) (lf 106113677893777)) (lf 1441187619047604256) (lf 123709890961569) (lf 3457315))) (node (node (node (lf 78582687194285503361908741) (lf 3211615) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736881380318601250) (lf 876635) (lf 1941613)) (node (node (lf 14026940557) (lf 12886007872) (lf 14026940557) (lf 14026940557)) (lf 12953460909) (lf 1744981) (lf 2056403)) (node (node (lf 10478164982626875818004) (lf 126455380754476) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 139101174472891) (lf 123709890928797) (lf 70927023611969)) (node (node (lf 11476967587) (lf 139651399532616) (lf 11476967587) (lf 11476967587)) (lf 869299194305118368) (lf 15369789603) (lf 3522861))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (lf 97318390292645) (lf 6241755205) (lf 16980484325)) (node (node (lf 1946329107) (lf 15435874311) (lf 1946329107) (lf 1946329107)) (lf 12148170899) (lf 990909030104334484) (lf 8389615675)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 8523620447) (lf 3383707)) (node (node (lf 24741763391493) (lf 138552693194836) (lf 24741763391493) (lf 24741763391493)) (lf 46734143692805) (lf 128108474179749) (lf 3522871))) (node (node (node (lf 24740957888517) (lf 3424627) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 663631) (lf 13503516619794991923246)) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (lf 103916265447573) (lf 16846135515) (lf 70926889607261)) (node (node (lf 4362346527) (lf 13893107776) (lf 4362346527) (lf 4362346527)) (lf 96114251527134608856825886) (lf 70925010329693) (lf 3473689)) (node (lf 125906229436549) (lf 8412670170696942895236) (lf 1044962122311188646) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (lf 10920688686960707141640) (lf 128107668971721) (lf 7449960547)) (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (lf 26941189365801) (lf 15101206673) (lf 130857723297968)) (node (node (lf 102815008792731) (lf 17046683688) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124557991190806554) (lf 68725718556701) (lf 14093884496544365527102)) (node (node (lf 864779649745649808) (lf 15436636262) (lf 864779649745649808) (lf 864779649745649808)) (lf 11806492703664705503264) (lf 1013431976714698912) (lf 3375401))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (lf 102816082649251) (lf 1794253) (lf 68726792429645)) (node (node (lf 11879587985) (lf 13422362631) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 1531274456545771588) (lf 1728691)) (node (node (lf 88521223397517) (lf 105565196386356) (lf 88521223397517) (lf 88521223397517)) (lf 103916399599773) (lf 139103053717709) (lf 3227907)) (node (node (lf 12013854883) (lf 15034081376) (lf 12013854883) (lf 12013854883)) (lf 1597507) (lf 8634112179769926238370) (lf 3309873))) (node (node (node (lf 2751537157) (lf 3457383) (lf 2751537157) (lf 2751537157)) (lf 130304812884139) (lf 14027432133) (lf 16980484269)) (node (node (lf 1946329093) (lf 17046683655) (lf 1946329093) (lf 1946329093)) (lf 1482805) (lf 22951903302) (lf 8255135803)) (node (node (lf 6375596059) (lf 12482895930) (lf 6375596059) (lf 6375596059)) (lf 35738356244511) (lf 6376087583) (lf 3326221)) (node (node (lf 55528088969221) (lf 138553498501216) (lf 55528088969221) (lf 55528088969221)) (lf 97926681079912863791333380) (lf 1062975421309026468) (lf 3211583))) (node (node (node (lf 112710479093893) (lf 3252619) (lf 112710479093893) (lf 112710479093893)) (lf 7449468971) (lf 1712335) (lf 16040943791)) (node (node (lf 954848892909928580) (lf 138548935098396) (lf 954848892909928580) (lf 954848892909928580)) (lf 846777897163571348) (lf 14698569883) (lf 1711436586065690716)) (node (node (lf 4362346525) (lf 126456722931776) (lf 4362346525) (lf 4362346525)) (lf 140200686117039) (lf 70925010329633) (lf 3277083)) (node (lf 1368103) (lf 927851487757353094) (lf 57731273498697) (lf 3408201)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (lf 10920940892388331913224) (lf 8560262138234951729288) (lf 15906726115)) (node (node (lf 5435957261) (lf 1105960) (lf 5435957261) (lf 5435957261)) (lf 26941055115281) (lf 6107603027) (lf 1007715)) (node (node (lf 120409073868947) (lf 11543273516) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029098) (lf 123709890978005) (lf 140203773386943)) (node (node (lf 1008911880453062800) (lf 17047249022) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115691421857) (lf 6913040483) (lf 3506473))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (lf 1053944579064422562) (lf 1794243) (lf 13429720636300764741676)) (node (node (lf 1812111379) (lf 1105999) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 121510599237843) (lf 1900728)) (node (node (lf 103914654638229) (lf 12080242740) (lf 103914654638229) (lf 103914654638229)) (lf 106115557138589) (lf 9298167940976811344076) (lf 3326211)) (node (node (lf 1351717) (lf 15436734566) (lf 1351717) (lf 1351717)) (lf 811075) (lf 59930162520101) (lf 3473717))) (node (node (node (lf 4899086345) (lf 3211631) (lf 4899086345) (lf 4899086345)) (lf 130303739076749) (lf 14832738501) (lf 130307497500845)) (node (node (lf 5704425477) (lf 98966515908636) (lf 5704425477) (lf 5704425477)) (lf 1387137825643986964) (lf 15101272265) (lf 16980598971)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (lf 8523358271) (lf 140202833862815) (lf 3260687)) (node (node (lf 55528894275589) (lf 139653278580836) (lf 55528894275589) (lf 55528894275589)) (lf 125908377215173) (lf 13208364209916567371814) (lf 3408193))) (node (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (lf 11879702699) (lf 1712209) (lf 140203773485231)) (node (node (lf 10604437638) (lf 12482723880) (lf 10604437638) (lf 10604437638)) (lf 20804255794) (lf 68725987057755) (lf 139105000063196)) (node (node (lf 4362346513) (lf 13423370312) (lf 4362346513) (lf 4362346513)) (lf 864796144299262110) (lf 12987084341976450596896) (lf 3490077)) (node (lf 6912548903) (lf 40136939708425) (lf 15638257893) (lf 3539273)))) (node (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 630851) (lf 16846282987)) (node (node (lf 3288604689) (lf 12080701492) (lf 3288604689) (lf 3288604689)) (lf 106114751783085) (lf 14698586323) (lf 811059)) (node (node (lf 1286173) (lf 13892943916) (lf 1286173) (lf 1286173)) (lf 9224227823600260169882) (lf 121510733455517) (lf 140203706269886)) (node (node (lf 6644097059) (lf 123158724870216) (lf 6644097059) (lf 6644097059)) (lf 106115557171361) (lf 6913024035) (lf 3326251))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (lf 11068532859376786292772) (lf 1679437) (lf 15906726061)) (node (node (lf 12013756563) (lf 15033171975) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 119311307415701) (lf 2056315)) (node (node (lf 8117414157133615939732) (lf 125356405981236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 9298167940976408625308) (lf 3482023)) (node (node (lf 29140078338083) (lf 17047347326) (lf 29140078338083) (lf 29140078338083)) (lf 1859779) (lf 13134568226422340206628) (lf 3408183))) (node (node (node (lf 79174032212100) (lf 3342703) (lf 79174032212100) (lf 79174032212100)) (lf 8707709976289488486540) (lf 14832738445) (lf 69826438324327)) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (lf 101716973740181) (lf 6376087635) (lf 16846250171)) (node (node (lf 14966579355) (lf 12885450816) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 1144037465621381278) (lf 3522835)) (node (lf 125906229436579) (lf 117111747289221) (lf 131407277777123) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3473789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 12396576851988690042896) (lf 16040960209)) (node (node (lf 18790744072) (lf 13422362664) (lf 18790744072) (lf 18790744072)) (lf 12953526453) (lf 68725718605853) (lf 139104060407996)) (node (node (lf 87046201075363972919820304) (lf 1695939) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356162593) (lf 123710025179345) (lf 3522847)) (node (lf 95668720124038) (lf 12101424440460528091144) (lf 15638257865) (lf 3293515))))) (node (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 119311039013063) (lf 1925227)) (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 15101206729) (lf 15906709713)) (node (node (lf 50029725442067) (lf 15301640232) (lf 50029725442067) (lf 50029725442067)) (lf 11585104751532957909018) (lf 68725987057693) (lf 14093889002893577404478)) (node (node (lf 123705863938193) (lf 15301640259) (lf 123705863938193) (lf 123705863938193)) (lf 1441222253865320496) (lf 123709622460577) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (lf 102816082665643) (lf 12175328519692063703106) (lf 68726792478821)) (node (node (lf 10805715081) (lf 1597447) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 51132995625029) (lf 2056371)) (node (node (lf 10478164982626875817996) (lf 138550008840236) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 103916399665325) (lf 139103322218701) (lf 70926889394241)) (node (node (lf 12013838499) (lf 14227767375) (lf 12013838499) (lf 12013838499)) (lf 869299194305052832) (lf 15772475619) (lf 3178801))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (lf 130304007577771) (lf 7315497029) (lf 15906676941)) (node (node (lf 3556941843) (lf 15436144742) (lf 3556941843) (lf 3556941843)) (lf 12550824099) (lf 990910679573102740) (lf 8523833451)) (node (node (lf 2214846491) (lf 12482797626) (lf 2214846491) (lf 2214846491)) (lf 7084401006900703232156) (lf 6510338079) (lf 3178761)) (node (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (lf 55530236715013) (lf 1062977070778040516) (lf 3359035))) (node (node (node (lf 9887797112474236461060) (lf 3473779) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228259887) (lf 647239) (lf 13503584176538449985582)) (node (node (lf 117110136348821) (lf 123155772080156) (lf 117110136348821) (lf 117110136348821)) (lf 101716973625493) (lf 14832853147) (lf 14020102025499227553884)) (node (node (lf 6509830175) (lf 116561118134336) (lf 6509830175) (lf 6509830175)) (lf 106115691405487) (lf 53332690051105) (lf 3490073)) (node (lf 810742502000967812) (lf 1630279) (lf 1071984270166769830) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 8560262142083443769540) (lf 7449960491)) (node (node (lf 1695919) (lf 10469212167) (lf 1695919) (lf 1695919)) (lf 35737416622125) (lf 8265082710607389065360) (lf 130857723101360)) (node (node (lf 102814874558611) (lf 98967589650476) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 68725718491165) (lf 140204578824415)) (node (node (lf 1008894837821505680) (lf 16912449603) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1441222253865205792) (lf 1013431976446263456) (lf 3408169))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (lf 129205167055019) (lf 1925325) (lf 68726792429613)) (node (node (lf 14027071633) (lf 13422878792) (lf 14027071633) (lf 14027071633)) (lf 434227) (lf 1531274456545771540) (lf 137454121795762)) (node (node (lf 121506840682651) (lf 12080144436) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021037) (lf 121510330736797) (lf 3252619)) (node (node (lf 12013887651) (lf 15301640271) (lf 12013887651) (lf 12013887651)) (lf 565315) (lf 1876069) (lf 3375413))) (node (node (node (lf 4899020805) (lf 3506535) (lf 4899020805) (lf 4899020805)) (lf 97318390243469) (lf 14832771277) (lf 15906480301)) (node (node (lf 3557007381) (lf 17046757502) (lf 3557007381) (lf 3557007381)) (lf 1387137825643986964) (lf 22952001606) (lf 17114833147)) (node (node (lf 6375858207) (lf 13893058618) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 8523603999) (lf 3162383)) (node (node (lf 29140078338053) (lf 139653010145376) (lf 29140078338053) (lf 29140078338053)) (lf 97926681115943859833552900) (lf 1062977070777794724) (lf 3277119))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 1695943) (lf 17114718439)) (node (node (lf 954862087519248530) (lf 139648446742556) (lf 954862087519248530) (lf 954862087519248530)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 1711438235534458972)) (node (node (lf 6509830173) (lf 138551351017536) (lf 6509830173) (lf 6509830173)) (lf 140200686117023) (lf 12986944728738600452128) (lf 3326235)) (node (lf 2751782947) (lf 8486430125394151096454) (lf 57731273498665) (lf 3424585)))) (node (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 8560262142083443769480) (lf 16846266603)) (node (node (lf 2214731785) (lf 11543085063) (lf 2214731785) (lf 2214731785)) (lf 35737416605713) (lf 5704933395) (lf 1007699)) (node (node (lf 837756402579759250) (lf 13087637548) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150620029082) (lf 139103322218715) (lf 140204511707358)) (node (node (lf 1335331) (lf 13422420040) (lf 1335331) (lf 1335331)) (lf 106115691389105) (lf 7181475939) (lf 3522857))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 1925315) (lf 13429788191944845393964)) (node (node (lf 10109185075051814354963) (lf 1695879) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 483379) (lf 119311307530437) (lf 1769656)) (node (node (lf 121506840682645) (lf 13893009460) (lf 121506840682645) (lf 121506840682645)) (lf 139101174472885) (lf 8265136760400524181660) (lf 3350935)) (node (node (lf 24741763391523) (lf 16912449615) (lf 24741763391523) (lf 24741763391523)) (lf 1614019) (lf 59930430971973) (lf 3506485))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 40134926016521) (lf 40134926016521)) (lf 6936768500368374268044) (lf 15906480325) (lf 139104127393965)) (node (node (lf 5704687637) (lf 102265050841116) (lf 5704687637) (lf 5704687637)) (lf 1387137825643986964) (lf 123159866671304) (lf 17114816747)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (lf 69823350956079) (lf 140202699612319) (lf 3293455)) (node (node (lf 88255274378863047984037892) (lf 138553901154406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117111478853765) (lf 13208337187768711561254) (lf 3440961))) (node (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (lf 11879702695) (lf 53331750395977) (lf 140203773452463)) (node (node (lf 2214764553) (lf 12885426216) (lf 2214764553) (lf 2214764553)) (lf 20804157478) (lf 53332555816989) (lf 139105000063164)) (node (node (lf 6509830161) (lf 647235) (lf 6509830161) (lf 6509830161)) (lf 1144019871287591070) (lf 12987084341976316379168) (lf 3522845)) (node (lf 6912532515) (lf 57729796874309) (lf 15638257893) (lf 3195211)))) (node (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (lf 58827831861283) (lf 745549) (lf 16040943787)) (node (node (lf 5436219409) (lf 12482723847) (lf 5436219409) (lf 5436219409)) (lf 11879702701) (lf 14295916691) (lf 679987)) (node (node (lf 51129237069845) (lf 116559775957036) (lf 51129237069845) (lf 51129237069845)) (lf 106115557187765) (lf 139103053766813) (lf 1148555359906676926)) (node (node (lf 6644129827) (lf 125357748158536) (lf 6644129827) (lf 6644129827)) (lf 106115288670369) (lf 106993846205060452603936802) (lf 3391789))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (lf 11068532859376786292748) (lf 5436448837) (lf 139104127639781)) (node (node (lf 14161240211) (lf 15033491552) (lf 14161240211) (lf 14161240211)) (lf 3959840787) (lf 990910679573217476) (lf 8523849851)) (node (node (lf 8117414157133615939724) (lf 126455917625396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 1826911) (lf 3514795)) (node (node (lf 55528357404707) (lf 123159530176596) (lf 55528357404707) (lf 55528357404707)) (lf 1613893) (lf 13134550210374361710628) (lf 3424567))) (node (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (lf 8707709974640019669132) (lf 15906480269) (lf 61030076833839)) (node (node (lf 117108525670547) (lf 109961632350236) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995733) (lf 6376087579) (lf 16846119099)) (node (node (lf 14966841503) (lf 13087801408) (lf 14966841503) (lf 14966841503)) (lf 8523341883) (lf 1144036915530023070) (lf 3375385)) (node (lf 99517413499013) (lf 125908377182341) (lf 131407143526567) (lf 3178821))) (node (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 12396644407632502292496) (lf 16040960177)) (node (node (lf 153933775536136) (lf 647208) (lf 153933775536136) (lf 153933775536136)) (lf 12886417588) (lf 53332555767885) (lf 2089087)) (node (node (lf 106113677910173) (lf 14227767363) (lf 106113677910173) (lf 106113677910173)) (lf 70922862583857) (lf 123710025179297) (lf 3178785)) (node (lf 126455045701766) (lf 12101532526851584983048) (lf 1908965) (lf 3342667))))) (node (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (lf 57727112224777) (lf 128107668906183) (lf 7449976939)) (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 123709085524113) (lf 15906709681)) (node (node (lf 50031738724379) (lf 15435874344) (lf 50031738724379) (lf 50031738724379)) (lf 11585104751532957843482) (lf 68725718556749) (lf 14093889002893577273406)) (node (node (lf 123708011454621) (lf 15302418532) (lf 123708011454621) (lf 123708011454621)) (lf 1441222253865320480) (lf 1013431976714764496) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 102815948431523) (lf 1695949) (lf 59930565189677)) (node (node (lf 11879456905) (lf 1105987) (lf 11879456905) (lf 11879456905)) (lf 12953460881) (lf 46734814781461) (lf 1859795)) (node (node (lf 10478164982626875768844) (lf 139649520484396) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 103916399665309) (lf 123709890863261) (lf 3162371)) (node (node (lf 15235063971) (lf 14228774996) (lf 15235063971) (lf 15235063971)) (lf 869299194036617376) (lf 15504007331) (lf 3211569))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (lf 95119232770189) (lf 5167947789) (lf 15906676909)) (node (node (lf 5704425491) (lf 16912449543) (lf 5704425491) (lf 5704425491)) (lf 12550824083) (lf 188022797254726) (lf 8523833403)) (node (node (lf 4228128799) (lf 13087752250) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 69825498701855) (lf 3326217)) (node (node (lf 29139809902597) (lf 125359358771296) (lf 29139809902597) (lf 29139809902597)) (lf 55531042086981) (lf 1062977070778040484) (lf 3391803))) (node (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 778319) (lf 16040943847)) (node (node (lf 117110136283269) (lf 125354795368476) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 14967070931) (lf 1711438235534573676)) (node (node (lf 53330676293663) (lf 123158187999296) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405471) (lf 70925010329681) (lf 3522841)) (node (lf 1026915284114751620) (lf 6912811079) (lf 1071983720075411622) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (lf 10920940888539839889416) (lf 7969930299079227113608) (lf 7181459499)) (node (node (lf 927837191354318982) (lf 10470088732) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622121) (lf 1728595) (lf 130857454665904)) (node (node (lf 120407060603027) (lf 102266124582956) (lf 120407060603027) (lf 120407060603027)) (lf 138001528610971) (lf 105180088500219139439820828) (lf 140204578824383)) (node (node (lf 1008911880453079196) (lf 16913031292) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115691421881) (lf 1013430876934635680) (lf 3424553))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 1794255) (lf 59930162339885)) (node (node (lf 7674638256168252833928) (lf 647175) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 1531270608053633044) (lf 15638143161)) (node (node (lf 86322065875085) (lf 13087703092) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021021) (lf 139103053717661) (lf 3260675)) (node (node (lf 15235113123) (lf 15302516836) (lf 15235113123) (lf 15235113123)) (lf 581699) (lf 59930430972003) (lf 3391797))) (node (node (node (lf 40134925950981) (lf 3539303) (lf 40134925950981) (lf 40134925950981)) (lf 130304007577765) (lf 15906513101) (lf 139104127590605)) (node (node (lf 5704491029) (lf 10469310492) (lf 5704491029) (lf 5704491029)) (lf 169328347856932) (lf 15101272277) (lf 16980599019)) (node (node (lf 10551960982613844549658) (lf 116560715481146) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 4362592303) (lf 105785658228184424664121374) (lf 3211535)) (node (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (lf 117111747322053) (lf 1892455) (lf 3350935))) (node (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 1827023) (lf 16040911023)) (node (node (lf 954862087049461892) (lf 11543085096) (lf 954862087049461892) (lf 954862087049461892)) (lf 846777897163456660) (lf 1810525) (lf 139105067180253)) (node (node (lf 35736342732817) (lf 139650862661696) (lf 35736342732817) (lf 35736342732817)) (lf 140200551866543) (lf 12987084341976450695200) (lf 3391773)) (node (lf 56627600613411) (lf 1035941177349128326) (lf 57731273269289) (lf 3457353)))) (node (node (node (node (lf 873787397950718084) (lf 3473751) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438747504683) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 3288473609) (lf 11543830572) (lf 3288473609) (lf 3288473609)) (lf 35737416572945) (lf 745555) (lf 1007667)) (node (node (lf 981871590655615122) (lf 109962706092076) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227824150619963546) (lf 123709890977949) (lf 140204511707326)) (node (node (lf 2617548835) (lf 13893173320) (lf 2617548835) (lf 2617548835)) (lf 106115691389089) (lf 6778806307) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941055082509) (lf 1925339) (lf 15906726117)) (node (node (lf 10403094675) (lf 14227767303) (lf 10403094675) (lf 10403094675)) (lf 417827) (lf 121510599237829) (lf 15571026104)) (node (node (lf 6936696433977169445004) (lf 116560312827956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557073053) (lf 9298167940976811344028) (lf 3416479)) (node (node (lf 29139809902627) (lf 16913129596) (lf 29139809902627) (lf 29139809902627)) (lf 1630403) (lf 59930162274341) (lf 3522869))) (node (node (node (lf 4899282953) (lf 3285391) (lf 4899282953) (lf 4899282953)) (lf 8707709976289488486564) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (lf 169328347742228) (lf 1794139) (lf 17114816731)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 69823350956063) (lf 1008928926708908190) (lf 3326223)) (node (node (lf 99517413499043) (lf 139653412798566) (lf 99517413499043) (lf 99517413499043)) (lf 125907571875973) (lf 13208364209916567142438) (lf 3506497))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (lf 12819243183) (lf 53331750395921) (lf 9372022478413690945710)) (node (node (lf 18790744084) (lf 548904) (lf 18790744084) (lf 18790744084)) (lf 20804255782) (lf 68725718605909) (lf 139104999932092)) (node (node (lf 6510092321) (lf 1695811) (lf 6510092321) (lf 6510092321)) (lf 1144019321196232862) (lf 123710025212121) (lf 3440927)) (node (lf 6912598055) (lf 44535120437257) (lf 1908967) (lf 3244363)))) (node (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (lf 10994736874783114616866) (lf 745551) (lf 15772442795)) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (lf 12953460911) (lf 14698569875) (lf 1666398938913718322)) (node (node (lf 51129237069837) (lf 123156845821996) (lf 51129237069837) (lf 51129237069837)) (lf 106115557187757) (lf 123709890928845) (lf 70927023841377)) (node (node (lf 87650737709102135901454371) (lf 126457259802696) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 7121298999747529801888) (lf 15504023779) (lf 3440941))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (lf 11068532857727317475340) (lf 6241787981) (lf 130307900350637)) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 990910679573217428) (lf 8389615723)) (node (node (lf 8117414155484147122316) (lf 138550545711156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 6510338139) (lf 3522821)) (node (node (lf 55528894275619) (lf 125358553464916) (lf 55528894275619) (lf 55528894275619)) (lf 55530505183301) (lf 13134568224772871192612) (lf 3473719))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 69826438324271)) (node (node (lf 117110136283283) (lf 10469629980) (lf 117110136283283) (lf 117110136283283)) (lf 99517816152213) (lf 104576584825608357357961242) (lf 9372081034554964132026)) (node (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 1843297) (lf 3408153)) (node (lf 125906229502117) (lf 7822338331541218279556) (lf 1071984270166999238) (lf 3227973))) (node (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 14027432137) (lf 16040927441)) (node (node (lf 1269787) (lf 1695784) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 68725987057749) (lf 70927023726655)) (node (node (lf 123705863954589) (lf 14228676692) (lf 123705863954589) (lf 123705863954589)) (lf 70922862583841) (lf 123710025113761) (lf 3359011)) (node (lf 26940786663461) (lf 12101532530700077023240) (lf 15638241481) (lf 3178833))))) (node (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (lf 57727649128457) (lf 119311039013061) (lf 7315742763)) (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 14027399313) (lf 130857723298000)) (node (node (lf 10404368998033204142098) (lf 16912449576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11585104749883086422042) (lf 51132995575837) (lf 14093889002892771967038)) (node (node (lf 123708011454609) (lf 15435874371) (lf 123708011454609) (lf 123708011454609)) (lf 11806492703664705503264) (lf 1013431976714764448) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (lf 129205167038635) (lf 1679555) (lf 68726792478765)) (node (node (lf 14026940553) (lf 1597575) (lf 14026940553) (lf 14026940553)) (lf 864788446912544912) (lf 51132995510293) (lf 1859763)) (node (node (lf 88521223397525) (lf 102266661453876) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021045) (lf 139103322218653) (lf 3195139)) (node (node (lf 11476983971) (lf 15033172047) (lf 11476983971) (lf 11476983971)) (lf 869298094524989600) (lf 15772442787) (lf 3244337))) (node (node (node (lf 1122313) (lf 3424615) (lf 1122313) (lf 1122313)) (lf 130303739125925) (lf 7315628109) (lf 16980484301)) (node (node (lf 29139004465171) (lf 16912539772) (lf 29139004465171) (lf 29139004465171)) (lf 837768498751226002) (lf 22952001618) (lf 8255266875)) (node (node (lf 6375612447) (lf 109963645616186) (lf 6375612447) (lf 6375612447)) (lf 4362592315) (lf 8523604059) (lf 3178765)) (node (node (lf 55528894308389) (lf 126458870415456) (lf 55528894308389) (lf 55528894308389)) (lf 55531042021381) (lf 1044961022799544484) (lf 3522875))) (node (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (lf 3154468903) (lf 909391) (lf 17114718443)) (node (node (lf 810733704834072708) (lf 126454307012636) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163571364) (lf 14967070875) (lf 1711438235534573660)) (node (node (lf 2214830097) (lf 125357211287616) (lf 2214830097) (lf 2214830097)) (lf 140200686117051) (lf 53332689952801) (lf 3244315)) (node (lf 1026919682161262724) (lf 98531217785703672605851654) (lf 1908841) (lf 3375433)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 16040960235)) (node (node (lf 1187857) (lf 327687) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 696403) (lf 129757943038128)) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (lf 7010609527555859234970) (lf 105181121531399715726917660) (lf 140204578693311)) (node (node (lf 1008911880453079184) (lf 17046683715) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115691421873) (lf 1859683) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430763) (lf 1925327) (lf 68726792233005)) (node (node (lf 1204243) (lf 1695751) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 1531274456545656852) (lf 1900760)) (node (node (lf 121506572230805) (lf 109963242962996) (lf 121506572230805) (lf 121506572230805)) (lf 106115557138605) (lf 139103053652125) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 15435874383) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 680003) (lf 59930162520133) (lf 3424565))) (node (node (node (lf 2751602697) (lf 3309933) (lf 2751602697) (lf 2751602697)) (lf 130304812916909) (lf 14027432077) (lf 139104127590573)) (node (node (lf 3556941829) (lf 94568469331996) (lf 3556941829) (lf 3556941829)) (lf 169328347856916) (lf 14564368585) (lf 16980599003)) (node (node (lf 10805829787) (lf 123157785346106) (lf 10805829787) (lf 10805829787)) (lf 4362592287) (lf 140202833862875) (lf 3244303)) (node (node (lf 55528357404677) (lf 138553766936676) (lf 55528357404677) (lf 55528357404677)) (lf 125907840344261) (lf 13208364209916567371846) (lf 3375425))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 7449600047) (lf 1958095) (lf 17114718383)) (node (node (lf 954862087519248516) (lf 12080021544) (lf 954862087519248516) (lf 954862087519248516)) (lf 170428463464486) (lf 53332555817045) (lf 139105067180221)) (node (node (lf 53330676293661) (lf 13422362691) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866527) (lf 106390194929471084095471648) (lf 3440925)) (node (lf 3154452519) (lf 1646665) (lf 57731139051561) (lf 3490121)))) (node (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 647245) (lf 16040943843)) (node (node (lf 5435957257) (lf 12080021511) (lf 5435957257) (lf 5435957257)) (lf 11215841098488869093392) (lf 679955) (lf 811091)) (node (node (lf 981886983952621714) (lf 11543371820) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224218816401005428890) (lf 139103053766869) (lf 140204511576254)) (node (node (lf 2885984291) (lf 116561655005256) (lf 2885984291) (lf 2885984291)) (lf 106115557171377) (lf 7181492323) (lf 3309867))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (lf 11068262641749675245580) (lf 1053962173398220994) (lf 16980484331)) (node (node (lf 12013707411) (lf 14228185172) (lf 12013707411) (lf 12013707411)) (lf 417811) (lf 121510599237781) (lf 15571026104)) (node (node (lf 8117288054694580748428) (lf 123157382692916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472877) (lf 9298167940976811278492) (lf 3449251)) (node (node (lf 55528088969251) (lf 17046683727) (lf 55528088969251) (lf 55528088969251)) (lf 1728707) (lf 13134568226422340206660) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707655931444491223180) (lf 15906611405) (lf 1957999)) (node (node (lf 46732801122309) (lf 10469531676) (lf 46732801122309) (lf 46732801122309)) (lf 103916265447603) (lf 6376104027) (lf 17114816699)) (node (node (lf 12819095707) (lf 139650460008506) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 9371954918371161129118) (lf 3358995)) (node (node (lf 125905692565667) (lf 139654889193596) (lf 125905692565667) (lf 125905692565667)) (lf 125908377247941) (lf 13208364209366475784230) (lf 3522881))) (node (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (lf 16040468655) (lf 53331750363153) (lf 16040960233)) (node (node (lf 18790645768) (lf 1597480) (lf 18790645768) (lf 18790645768)) (lf 170428463464486) (lf 51133398294557) (lf 1139548160517701820)) (node (node (lf 53330676293649) (lf 1597519) (lf 53330676293649) (lf 53330676293649)) (lf 1581121) (lf 123710025212113) (lf 3490079)) (node (lf 88859811084653856798556166) (lf 12101532530700077023300) (lf 15638257865) (lf 3260747)))) (node (node (node (node (lf 2483200005) (lf 3342685) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609451) (lf 876623) (lf 9224444023324234498218)) (node (node (lf 11879456909) (lf 12885426183) (lf 11879456909) (lf 11879456909)) (lf 106114751766673) (lf 981901281160872082) (lf 2056419)) (node (node (lf 51129505521677) (lf 125355869110316) (lf 51129505521677) (lf 51129505521677)) (lf 106115557187741) (lf 139103322218709) (lf 70927023841345)) (node (node (lf 11208532131) (lf 138551887888456) (lf 11208532131) (lf 11208532131)) (lf 869299194305118384) (lf 15772459235) (lf 3457325))) (node (node (node (lf 1122439) (lf 3506533) (lf 1122439) (lf 1122439)) (lf 11068532859376786243596) (lf 7315529805) (lf 139104127639725)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 12148170915) (lf 972894631594852500) (lf 8389615707)) (node (node (lf 8117414157133615890572) (lf 139650057355316) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 69825498701915) (lf 3547567)) (node (node (lf 29140078370853) (lf 126458065109076) (lf 29140078370853) (lf 29140078370853)) (lf 55531042054213) (lf 13134568226422339960868) (lf 3506487))) (node (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (lf 3288719403) (lf 1695823) (lf 69826438291503)) (node (node (lf 99516339626117) (lf 13892812828) (lf 99516339626117) (lf 99516339626117)) (lf 103916265447589) (lf 14967087323) (lf 2072701)) (node (node (lf 53328528793629) (lf 12885549120) (lf 53328528793629) (lf 53328528793629)) (lf 8523341855) (lf 53332690051153) (lf 3424537)) (node (lf 125905692565637) (lf 8412634141899923931268) (lf 1071984270166999206) (lf 3342661))) (node (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 15101206733) (lf 16040927409)) (node (node (lf 32437673631771) (lf 14227767336) (lf 32437673631771) (lf 32437673631771)) (lf 11584834533905444192282) (lf 53332555767837) (lf 70927023595583)) (node (node (lf 123708011454623) (lf 15033172035) (lf 123708011454623) (lf 123708011454623)) (lf 70922862469153) (lf 123709890961617) (lf 3391779)) (node (lf 22542605918217) (lf 12101532530700077006856) (lf 15638241481) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e862dd85910bea2752204c6cb0d9a1b444ab8991137224fc1568b9511d6035416787b31062202c2048b8189da27da204c6cb0d9a1b444ab899113722c4c49f8b8b13a22e5447580d5055a0b3c3d9883110161ebc39b876f0df210241cc8b81139613fc4fb4b8197022e7e23f858c97031ab42688b811341102635986b10812272c5cec4d113422e6e1df8ac0881313fc0b584af024a0eec1df805d08ba10244d04b9989fe2e5e1df84ae972b27845c9c3390df12e2e365893f01a61b2c4c889b9127e1b444ab82ad17160b34589869f0bf6170c5c983cf13412e4e3d9873b10162e025c8c16b17112e065c08ac0971f13445c6c5ff0d5d2e2e34f81b1152d2e2602a80fa970f0cdc37c4b818d3e0eec1df8b8097070d045c14b8581a612b25c1c06b027a096c07e8213060d2e062e189d096ff194c37c4b7d87ae17220e0c1c104211fde40e872f88461cbc3fb4b7b90621d8a4f8c69f0b3e27c43784b7987022dde50d875e96eb1ba434885b896e70ab452a4b718df21bcc36689f096df07c41774b6d8bce16fc0e681c711d92dae03f829f06ea0e925b4c6c1068e1b94516838296cf00ec1794b658b721a443724b638bd607c41054b6183e217b41064b5f83221bcc2288b1296bb1c8c0ba8a810dc92d6e28f84cd09852d6606982d4901f22044074b57816a2d56271811496a70c6c15e82e68f971d4442a87ca96a302a40464b4f86662a225a6c3330de92d2e31b8686969319942d185dc968f153c3894b4586a20e0a43fc87f11021eaa5a1c6351683167c2e14b3f8d3e1c52577c6cb15dd2cf6152829d01192cee243808c96731aec3724b1190d621da0c8c6f90dea18dc3238b10831b063403e8190966f123c2634b358d8a0c02599c6950e092cc634886950b76283650682cc965f21dc403c86b100d2cb61ad82f096571a543734b2987a2170a593c5a10b892c963f9842296470c8c18947718e761dc2590c36d06de023258fc225062d2c7636886d713ad1cce39987fa95bf0d8c56f4b1b8a821c12583c313062e054c5834b19865a1bd258bc6010d5d2c5636586f496271b34588c6cf086d2c3e2968b0d86721bd2585c36906d60232584ca5f09592c1e13d808c960b16742e14b03867a2c060ea82ea95ff07545794a31946204923b6c8750ed92bf61c58afb95720b5257cc62109da1bc257bc5850b1a05540c44af588a611443784af3867a0b9a578c6cb0de12bbe335871495db0d1c1c04aeb8d7618ac3724ae98d821b9a573c6930dcd2b9642d887895c728342dd4ae18e761eca56fc36501192b7641e885b10112b6e418887a95b309d40a9808c95af1ce43d84ad588d211ac20947738e7e1dca3cfc85b0f3d2b4e43a883895a30d9c1894acf8c5608fc3ce85be959b0afc1734acb86ce1c5a564c6490de52b1e24c84bc958b1cdc4164ac38de61be436689fc9583123c2564abf8a121ba23cdc8750f352af632786f295770e041658ab993ca1f423cac86f0f2928c6518876c92fb25f400a4ab7916e2694046479d8f3a20ee435883a928b251444e801494fb29f41c14ab58be61aba559c34714492ac653d8828955f114437c4aad85e62aae5108788955316842e34aa782b20452552c28f12292a8e1788aa181ea1ede3db88810eb52a7e03c84230e9a21bc3f94a9d886a14da54dc5f50d5d2a6635284b30b8d2a5e2fd85c4952b148425e4a93899a2a462fd86ae951f130422986f8951b1b44545c52d0de92a2636586f2950f17cc3584a8593362a0e2fd86b0950328b41c5482f906220ba439c56d10e621d44154a7f858203741744a7d8e0629ae535887e908f21ac42347c18e7e1f0253dc88110fd29e636886aa94ef15042b64a75910a1eee43587ba93eb0e044fa84ae94e72214538c86b102529be32083d70b8529b624c86aa94d722043e74a698c8a0a8c12e80a10d1d299e17c86b08f6b1cfc3da4a6581ee298e3d68a6190ea1d7242ec69d0dce2174440887094bf28f43d94a5d8a121b9a52dc85d0d391d0e03c80570e9621b43a14a5981c60baa3aac0790e661d5252bc5030ad929560df82cc94a707341664a5182fe061c0464a498bf62922527c3bb0959293632281dd0b89292e3918a42949319142e24a47855a29160e382cc948705d41c24a41855a1ba41678a3f93d221da51ec73b101528ee3b989f70e7e203251cc735100a27da51bc2ad059d28d612e8259034208c2519ca2d070928c643a87d0945f05d41c286e7145b1f44515c87510e528a62448588944f16440e181f10b72174441b88439102210a512c28f03e20e041778a238f9e288644087b6943f001400781e4943b06942d44a1b90d61f4a50cc1250242018408080ff142f000403c872710de1d3250ac7d10701284e15582d2942307c42e8472b80021ca63958728941f16e4506c7b11417216c41e4a0993f20b3a503c83d0e721ec45014a05855a0b32501c2ab059928060e682ab059a279e3d587418e82279a4ffc2ab059d1f5e39f87d693fb145c294843693f70b544fcc7b30e76202c4fbc48f095527d63e889f390ea20124f8c5130a4610da4f7c0bf05d527b600084230e5221a43fa49eb8a3e1bc24f4c7370f5d279e3db82f093cb21d43d649e386520c2c12c417d830605f40464433886600524f0c51b0a5e10da4efc543069e277626389db8d360bc24ecc3d10975) (ReplayFast.packedGroup 6 0x296a62ec2a30536023262dc1e905e5316611283108ecf1b641884729820e000439487668fe7108c33087f310de21423ccc30b04a51cce21187330f31315e27084df0e2d315656182ce98a7115c22c825893fb27f43734b1192962c42628c60f0e25313e35286a10c3d313633387149897112c22b868a98871b643078714985b0c7c6218c2c98930d9c38c4c478a96151c54f4c45894a12a2621c6d706ce0c7c14e8b3d02120c3c18982c3180e1c523bdc0790e9621b43bd4c4180fe01f41ba4c3f88da11a42c54b3f8d761b9a3e5c3610f9601e23a8c8550ea10c563358b3f17f90c3e18a86a3061d30f631086e29877071c48f4c3985562dba61bc4e109c60c4a61ac94f0a82255a619c065026930c6325868a96d701f40c38b6b063a0e9a60fc6bb0e09305660a8c1e985f0c74616c367074530ae2fb866b0d1930a633386390d15309e3c7820a984b2d8c611c78f05a13086143868a894b1a5c25285ba8f5f1aec3d74c1f8d1a1a3c22b860f086d30761a28c1b8cae1c0a60cc1cd037e240a60bc2ab14a930561d983b50815304e23784690d19304637386930951303e24784c8981b10d429845398b3a177229ac539085214d2605c59d17f92c4644e808c8f5f1ebc58886e6981316742cf8674980f186c1164c05855a0b4a601c5f70bbd300624a853d09892ffe35d871d0e091c96436872500011f7643487dc97fb19ac2ee4bfb8b4a1aaa1fbc3f7098a203c3f34bf982d6131c562c56d10272b144094bf78bea1ad25fac8430f112fce1678bf194be12aa5f7c6c117db140c37347fb8ff6108a5f5c2f114460e125f4c0d317a92f9e15e832305d52f9632285ca97c718045f0c4d10d5d2f7e3918bdd81f22ddc1c54bdb8b2217ac5b18ba10b712f6630086b497af13b437a4bd581f62f4e53182ce97a30be435b4bcf85560bca5e6c4cf0d5d2f2e23b83fc979312fc5e3c6a905d52ebe416857297570cc41764b9d8eca16e22cbc5970b3227b25cac4fd09552e0e1a382b307022cbe51182f096271804576c4d10d6d2b9634984aa95c3071c5094adb877e2e7256bc2d115871a6c255478f95ae1e3a537c6e913fb2cbc255483d87ca174a3d6c29f053202323c6c6e30ecb2b9441e4763899a1aca3afc32f05cd1d3656d87628e7f21ac3af41918d9626444dc8409138606444e586cd13fa2c4c36786a10e7e12ec5e084490b0a05542ad473f8d9606444e58409099a270a39bc73f0ec90646365819112111cd63a6807883231b2c4dc89911626191c53786cb032210244e1899113722c4c368895715862b841e683d71342274402a8baf0e6a24fc199833d12da249414781c304221e3439b87d315d91cd605f86cb132226e420489c315861b344fe8b130da2255c35c81c701961eb44758735172a0d043c5896d17562492570c6cb132226e420489c3158629bc0c886cd13fa1b444ab86a10976130426780bf134201545708b83175f01545e2893f06660cfc19e896d11d624941478b9103862ebc1084bc5855a071c1658bc394c603ea570c0bf0d620b8407d893f0ec60ab457082ce94df1b2c20489c3132226e4589869f0bce1abc26789a1121217bc53789d09017038c17441918d961b3436786d1132226e45898409138627f40c8880b139605745e1480b82ba26e44c8816b02ea23ac4b68b9506720e8422d813b02ae04fc05a81168f5b0ab43d687c5059e0b3406581b1039a202a5e1c4cd17831a845e1419182ba1b2c4dc86cd132210244e189fd16261a840c886ef178223ac0b589cb099a2f0e2c6844909752f0619f8b9505f5064636589b90d9a264420489c313fa06424f0c159022d20162fc86ae88131024402833f0d96264436689b913c2064239cc7390f1d2efe03c87fd10da1d2a402c6cb100a25b4368895711d62ef6159834702d203345514bbb85f20b9a402c6cb100a26842048bb985f22ede30086b0976b0f3c2ff85c29767286c1084bb190d61e325d6c1dd05d52eae1478210971717c42e24aaf819a2e42402c6cb100a2744204899113722c4c2fd8aae96e30acc1a381f116de2aac1074aaf8c9a1a7c2e285c30d620b7c55748058d9620142f78908900b20143658409132226e458986cd019a191c5d64a1b94361e32402c6cb121220140d886cb081226444dc8b130da2255c35181c3124a194c57982f912da0d1c5d548058d960efc20488050e6a1e2c5b88333067a25b44928909051e01541084b718d962e2c204899113722c4c48486b105f2191c4b6805516e11fd63fa8422907305a41c24805900a20e45d24baf8f1e216c3b04b8b8d962e2c4b68409132226e458986d112ae1b3448483470c8e2eac0668bad91d6278419f86f8975701545b8833f067a23ac4928169051e2de407d4b71937226445b886f9139613b40ba8b97174f03ec530ca6110092e8e2df8ba195a61e2a5cec5910b6d2e2e2f383bf08121b2c4c889b916261a8c19982f905d20b9c05f81b10c8e1be42768b9710121ce441e8ba0970717ec4e844098d9626444dc8b130c8e10222b1c56301e9202e4928b8311d51cee06a8b9888131b2c49f80d30d9610244b686d112ae24fc5c589d10e761abc5d3873b17461aba39dc2ad059e1ecc39d880b0f5a1cd43ae8b9d13962ea60ba80f4974f18044d04ba58b761a5c2564ba3855a0b3c3d88739107a24241df85e7038e)) (q (ReplayFast.packedGroup 6 0x10244b683450e2d32ae4688c6911a9328e4a0895518d2249a633c2b3019a319c4cf88c5131626cc4b5893d00aa0be435885e71946272464880f713ae1d6c510880f05e22cdc1a2853b0e3219f42c44ca380aa033427f816b17221d6c3ae876114421db439c81250366017c6514c67819a319a653c0551921319e6558c670566324407b84090eb61bd4510880f06660bc459b8ca7127d32ae159895d00aa324407b840912da1d6c654ca21101e0bc459b8ca7868a321629d871698cf01544978c8518cd32960b584ff019a227c4ac895f12ba01545c8875b0eba1d8439f8a210eda27cc39c882d024a12bc2b9805f07e606cc651ca1915670d5c5594c8792ca24dc6438c678666319a64fc28f193e134463f88d311c632860ba8b82993f0a3c63888d305660d1c597838298ef31ac63b8c9d11de2b444794c9d962e323a64dc2b30eb61d74510876d05de2acc64cc12503d6017c50c4c97842a285a649c047192632565108b2c9927200c41484af0ae60eec2388414992303dc3db8b2c991f324464788d115a22352648c94115a2249a647cc8b12d62b4449e4c8d8f7e1fbc2644c8b819a322c3ad80f700aa32143594c8b8566288440782f1165a2cdc1a284090a761acc38b893f05f225b25d7c73f175d06ce0f581b30419322634186f0990f24dc17c8964990b257417c892e98ef31dc6354c8194422dbc35785f9124131de63b8c81119e234c466828f05660d1c1c187cf14422dbc40288e6990332044788c83868e20e4066816918d9320663f890d05660d1c41c87cf14422dbc54d892098ff05a4066828f18da0e2a63bcc77119e234c466828f05660d1c1c187cf14422dbc63eca9b11cd31ee2f9859d0b8e171463cc45307b931de63888f118eb0acc1a38c73965e20e2638c0cd02d231be6378347121a251c147805507162ddc07d4c6f870a31b63e9873f01e931ae4a6893511fe2704470891b185a258c634c33305f2319e37c86b10d0a0e9a616c169182b0a3c5c14ad185f21aca512c2b3068e20e40b4828f0fa628945d889bf15a201543578ab50bce26f4592c1c304212b46402899695670acc0f782ee93230ccc17c82e8931b140c0b78120931323ec47a8a16930b0ca4032825293031a8425e497d92fe269c45c8a1692f31d544134977844a1d9c0094971855621bc167895b93ca1ee2496c6db09d5244e2cf86aa91ef0b141618430855f0abc158872a91b3115426048b788ae114c26048b38dae0c42453c6d715a10a6618e8299053e228e56f808d02120c3a088c4e30db60444446c2c3062d220635484c090eb23340e388e490df0aac178486d85560bba088c6db08620444162831682230444218478380222192392c3b30981074e392872b0f061fd431481d290d7096412986390c8a004c00481e690d30044430486785662aca00ac8bb0029218e463886290c32284430485f9132217a432c8b712f9216e461885a90ab223442a4849917e212241ac8cb106920c64488830904b2254412481b9156206a21bc8b3086d1fe645887f88f9b00dc3e643b5808a0ed21d4c8a507510fb623583ec87d311ac1f443eb88d60faa40bc8b3102d0f9e23183ad07cd10de45384368027004c21b4009801210da008c011086d00564c0801490c7263400a486192b6005242fc92d0029216e4c4801490ab236400a4849930a005241ac991002920c647b8014904b244c00a481b92e2005240bc97900291fe64bb80148f9b228c00a4431886200521dac3b500290ea61d48014876f0edc00a4427884e00521d9c3b300290ee61dc80148e631f34398476b8f9a1daa3a4c7cd0e911d163e68744884720942114079904a01e2000c8550001166e434859a8f0b21a43c247e390d21f8a3ecc86f16491c9e43787268e7b21b439e414d8fb20532059c7d9016500863ec80208f271f643c947a18fb21e823bbc86b0eed1fae43587ea8eeb21d43ba475790ea1d5a3e2c8750f891d3e418874e8fdf20c440b47ed90621fba3acc85b0eb11e0642d88488eff216c3f644dd910213720cec88103391d2e440874a8d3b218c34e477d90ca1a723bcc8670d391dde430869c8eeb217c34e459b906a166a26ec81b09b9108e3fc8422833b1df40ce47598f0206723abc77f033905363bc814c8ea71dd40a6474f8eee0532059c75901651d2e3ab80b280f31d4c03c473d8e9601e2396c74f00f1008639e802080031cb400047318e620002603cc07185930266098c1496d70a7c5b547f388ce1fca2cbc3b10b2d2d7e1d98b5e944f17ac513474380721d0a5e0c51d178127c61dc89f0980f0a846174b03857e2c0a596c2b3165907de01d81f68b370ec42cd466388ce198a23cc46108f10f261d583c88cc3119c330454d88ca15321e5c3ab0795015e01c805687cf00f41f3447b88c211ea57fc46f1811122e15f8afe87bb0ecc1ee4059807e0162078c4690915010602080f083f3010c0fc455788da155a24fc3b7093d0f7e1d983de87c30ecc1f04a1d877228722d4c3b90b51156e236855a8aab11b42aa455988da15621f6c3b507d90fa61da83e88ceb11bc33a41fb808607ea1f5c3b507d5016e01f805a96af09f4603412f825e2d5a632c5910ba11d463a8807898c70ac415781c50e551c9e393800098c30efc1fd4c5f83e208323e3c7d90f8d1f0e44087c295b302a456c4a5b9102) (ReplayFast.packedGroup 6 0x1b343678cad08fe32bc2c44cad801232b2660c621023d32f60b580f48cf70d1437c86f507461a7c17981e903e2254c342867b0bbd279e64f890d037e0aac06989e705a1327e19b8c7e991f256c1684c7d8a7e151454f42cb809e05cc07d424d821a0934165834506b60644378862118fa258c4e18c6b12361c5432b86410cd626f451389be98fb0d6c0c886f10c421bd41a282c90566034c2fc87ab0f661ec4510880f16f628f43cf8c8f066e327c0df8c7d023f047c17980f7040208fa65dc049041931f619c8621032223ac320871511ca31f432b8a26823f123c255811f01e91d2e249874a993f32f44924c8f85f625b438a86770d610b2e1658c8e80bf0a4402f823e98fb23ac64f88e685970acc65d8c6b123606fc16587b905e10b2e4d282c913ca1f141658c7d01962382635c9a5066e20e46354cbb8566279c2fc4cab9232191c64ec0091975326e3248b86992700444244c8f8592258c17d82b30bf21eac5108b6f197e25a2645c493095509361268c8f06b6064437a8c8b18d20ce449a8c931215322e0c886f512c6243c494833f191632aa647c24d193a31a449a890b191e102437a833919272344645cbf9162e322a647cc69121624d4647893719720ce44688bf90b1a120c6454c8f98d2242c49a89311256225c65c833911a22fe464780cd02d613fc3008c9b192603ea65cc9330df21bd431b86470d9e329600980110012217a64ec24d12c6243c4948ca508121bd419f8bf919393296652896512c60acc36282f11252243c3dc87bb15a62214382853b0b0e2fe4268833f12ba1be4310864112ce070c1df85ef0b7d3296494890f12c632e420486f5067e32ac5fc8b17194932e6487892912c6258415986c519822dbc177896903d22a6c5fc833f0df21bd431b86470d3e1b3c0048cb899831eec4428b1a95e7004c008800910c121a63c987f0849b09344948933066e2e1c37a88390c7e194c36780130022217a126c33d0df21bd4351886905f20e9c1268af290d31bd436786f90ca618fc4b08839002621a264fc5f50cd61ac41c6871498fb0ce437c86f50d721b34367830301fa04e409d802908b60044076410d821a0aac63e89c112aa034c1a389e7146d31f61558c7d129a327c48685f9051e1eac4f2880f0fa20e0c1a2835112ae102465eccaf0e2d327e1558c7f068217e446989e502d21f441c28351081219243784c7f929631fa63ec2ab18fa0c242fc8a55123531f61558c75061217e447080cb059d17e606982ce86130d1c4f3410d8bf2255449e810d12460d1c1598b2f196904361a382b3021a31cc474410d867631f41a382b3193e0bc419d83470566231c4d988c513821ee43df87bb0f8a2dec3f78885021a2724268899f07d2123c59b8055099203dc29d80f907ca02fc0b0817113a604e405c80fd0d5a0c244eb8bfd0cd61a7c38943098d8a1c0c18482690c1601e442b8660821b28843e787bf0fde2dec3de8781068e26d44d9898b118a27042ae817507120a541468cbd091e2cdc26484d3175203e42a183ef017e03140688201040e01e43aa872d027204fc39588570fca01ac0c983e710c616642e8810d0022180c3314cbd8f7622145124c9f868e0acc64f8b6f1536274a64fc7bd0f02327c3574caf8a762cda64fc5e70bea18042fd89d3133e273c0f88c878b2220f2641c2bf03aa0b9a05cc13905d202e415f886299031dfc3b04a258d8a2c6a2fcc5f918ea289263fc839195d31f603380df027d31d61a08c6698df0b0406c82e898c317bc6304c678c921be2512c5f9144a252c493833d107231d2512c347056617e45128c7510720cf463988d0944b269464188de90731bd437c86cd0d9e194c00445f998ce17e441c8a25124d20e641c890b144b0cfc06f813f00560bac35186f490730d1c1598cb50f9e28845b7837710720cfc17d8cc090730d1c65a87cf14421bd459681908bf317e4469890d18fe25322fcc347056617e4467891b02d220e464380cd0f9e320463745f98bf2327c61688e08bf30d1c1598cb50f9e28845b786af144a17e44df8c7f11cd28961a38cb50f9e28841598b6f144a31f2638c6830b1928966388a2511c1319e6338cbd084a0204044842d126601b419f813f0276036408b4cbd997a330c4934cc585e230d45994cc3867e1bd437c86cd0d9e191c6564cbd868e0acc1bb8cbd067e242c17d8cb50f9e28845b78cc1927632fe2fa86b0997b0d1c37a86f90d9a1b3c0c88b2d14421f3c65a8647197700440098824997317d432385e10022004c1da4cb7974208424f7c1b113dd32d6147838299672dbc555820a99630acc1a38bea98eb31d44aa8927067a32be37a86f90d9a1b3c3298cad802600444a24c7598ea2344474833d0dea1be436686cf0ca63266009801110a931de06680f498d71bd437c86cd0d9e194c3c1c0130f05319e63388ef11e223344838c7518d223ca633cc7718d6319c491890b190e31a44874c87919e0334486834718e220e426887d3123a1cfc5d44c6798ee31ac64f8bf997f2328c15988e9118a262c4d980cd18ce13444e484ff02d603d43ad875d193628843b6835719320bca5fccca3056632ac63384d1195a123c0668c8709fe05ac5fc80f50a7615043ad840914421bd41788333068a1c5c49f4cad891e033444f895912be259427f816b17f203d429d85411936))) (q (q (ReplayFast.packedGroup 6 0x36ec06685e70bea18042fd89d3120e267c4e78055077e07c407b85910eb61d743b0884315a61ce43bf85d10b6e083c66186570c423082676c1c719d936ee48385fb139e27245578601133d105624184148bab07c45b785d51b731e043de4db780620f7a6dac51d173d36ce288854f0b0d36c602480c901f536be34a87029ad718946b54dad892a125c4f64dab8992132c24b872b0a931fd42a4872c9b530ad415b87269b4f070c5ed4da58bda369434c869716de35ec2624da583e2174c426884b0f821fbc5b7869b098930c615184811861368e1e885c71b431a9425f4ac5958a2cda540ca810dd519c633887149b3f0be41a44d9d8cae173a6cdca55037e36663d8873916c1365e15083350745365617c8d8e9b2736343158879941621e43724d918a821c0266bc80f14f6131466b87009b1f0a8419783a69b1b18ac6634d8b8bc2177414081f89b1312b453080f69b0f07745f24d858b6e1a5c2544d838b4229326c0c48309a216326bfc3010606181c083876b0ff52e260668169171135c624884f51ae21b9a576c5ff15d90d2619783489afb123c1f28c8d05e535ee3f787be98f316742f085dd0ce607e4003819f171631e42e34d79923a0cd44714d7791a20cd44854d6f91ce037c6b74d75867603641754d7386b60acc5128a7505e128be27e8a2e86af0d641ab872c9ae321dc40384a89aa7269c6a94b5d851e2d726b7c8e701b2216a6b6c59d149910ee0ba84fd0ae612a421d84789ad7164c663434987420e9c14f8b0a82870d240a183849ad3037c06c88649acf09b4132820a8287050c1814d6584ca1fca69bc2b31a6d358e34b85d29ac3199c36987129abf036406f87f89abb1fd42ca872a9ab7222c46b8a9e9ab30a341a983829a3b0b9c17682c1057e34723afc1dd0ebd2e9656989f3078e07245d2484f85662dba318c6310847108c4274d57892212a232ec65d0e053556464898f153d354e45c897f153d354614a817107151fde471833b1239058e0b180f88a1b1fdc2864d4f86620cbc4674d4d91c6036406f80149a970ebc1d584a89a93336c6858a9e9a8f245c4498911153d35161998b4d1a0f341c37c4d438d9e33ea6a0c80f0991070602481c09a7f05c43964d3d8b420ee2661c4710906267c02a8cc29a7708440ca820e9a7301ac22e4d3786b20bc269ac9b50026002400888629a671b3c3c1c9a50f0534c636686cf15e534be36686cf192719046494d2d8c8e2bca695c47f0b11324e4d68647002600246494d298c8224e2693c641123d349632088e49a471b343678ca49a430d7c1ae87349a3f0cdc5ac81bf1219347606f89449a37013c0b880fa9a3305bc1c244f78fb612ac40e84f69a2f0d2c65a4d1589de15b2689c03901f10a16199833f11a907ee0fd8284887b10f421d84ae9a230cf419f88ce9a1f0edc1dc86aa8ae3118423285709a1b1f6440ec4ab088212b227bc72f103a143a26ec491020a13dc3ed84dc9a170ebc1d584ac9a1305841a483849a0b0a540b8838898e7058407a47db8922135c255477b8e7a1cd43ed8727092612ac2568441079105e63bd817898d3119c2328700894b0ae40db8595094a296a015c02b11e223fc4838c69068e0acc6828c73119a0cfc37c86f51a0f1b34367864719f723f467d4d05868e3412634c8f111fe0acc4798c6911de341c069890908120b3c654cca90f55341e1ad88ff1a0b23bc681c0d312e1340632b85de99ff076c1764cfd8aba134a67dc009002600444184cf9855a17e267bc7d1070533d624884ef095533ce1e28a9e8f0700243c14cf1868a195c38a4cef867e1bd2676c5bb108220fc3da8a3d05a21a6c5c24ceb8c4216bc37886b90ef1339667289c695e725845794ce18c9e1bc45c3869f1282170c15683bb19c217e2674c601128d339e5ac8a631711336651b834b19b133962478c7c9933002464c4ce38e72084261dc1bf187533862478cdf8f6628f45c24cdd8c821bc266dc03901ed1e3e3c7821099b32ae41c24cd787c6195c2ee4cd58f021ec257ec1bf15f9334e1f283fa999b16442f585b8955f033427f8ccd155d33461fd85bb15a61fa2667c8410b7532ae3248caa999b1d744f98b969997193431d8ca499931b141a58b1a994b24cc6524cc7838616e2661c3bf07fd33060ba816911c5329e3e889f318f9328e2478ba9098e327e407875a98fb033427f84aa971716745c54bf9877616ea126c3bf0b75043635886b30aba1804269402b821a09344e088c513662554159802b01a6123c2fc89e785661eac3d98a21101e2dec17882f3099203dc1ac835703e20154027867b8e5a1f8c1f34563891e1eac3d9880f16f628f459b8563095502e62f783bf174900ae4b5893d05f21acc015832f06622fe4491402b92d624f417c802b0cf6275c35988c7136a0e9c1d08b0b06d60a7c04f892317f204fc09d80df01b2218c08b82bf0daa13a417381a50d5500ae05f80cd11d20cc405c813f00562eaa33dc95506b61b144b5893d05f20acc4d9898b118a19ec4e489e70f721efc3dd89f316f6221416587050e061ac454185f50c02273c4e9899f0cbe19645cb84fb18f9279e5b78cbf13a519ee35984d1194e267a126c10d049a25044a68c9f1946243415580d3037e0b443d587b30f6228844078b7b147a1e7c4f38c9f121a252c33d833911a632f44a78cc10de2) (ReplayFast.packedGroup 6 0x31fc4864e0f93e612aa6fcc175071135066f2821102ba1e243c583a114422b4c1a285b90d320bc22b3ce0f0ace179c2fd86010bea23c44a8894712a601541f28df7129a123c1df83fb1a821f9a6fbc94b1bee18dc3238dd31bf232b2707c567023e253c1998339066e249c469890d019617ec30088f11832251c6fdc2d514c62e42675c811102a2b4c3bf87810b760fec0ff85d299c3195c38940ef92961be4379851b0a5e37ea075c0eb000a03ba2e0c6cd0de5159e2b3895311e21abc5338927129622742e0894d099e251c1f4805515da02fc67580cb11a60ce46fb86f50d421b3c36688b719592bb61558d1f01ee07a43ae85e113ca167457089508b830aac08f894f01a6158c1688ae115da25422b3c8f10ace299c493811f06ee2f344a680d303e20aac4a7856305e60b4457087b9037e25444f9890d13ee13b4670456794ce249c15585c1023e253c4a388f103e201542b34d1f85e61edc07b456787ca0bcc3de87bf0efe2dec3f783fd01f2159c2654ceb8a5a032c4694b13891e12ac6f584c48b83252c2e089511626347c493833316bd2c4e589895319d6251a68fcd1f0556047c4a786af099e2534702c5630bf137ae4f988109a3f17044a880bf1a3e251c06980cb129a234c26783d10a5a130a68fcb1312a633ae2f688f0962717044a8894b150e0be44938b13019633aa589c5c112a22a1c47882f9124e2bb41558ab5023e253c4a582d10f662dec5898947172233ae469833916bd2c4e267856312992bb60d881bf1716193c48645c1823e253c35786b105f223c449385ef128e133c4a6813181a6158c570411f823e1ac457689510b82253467584d1128e04c46748dbc826317044a68aed12a233ac2688947077e179c098862116260ccc4938ced11e133ae08f86b295db047c2e0894d15da251c543895307ca04c46f58333124e123c15585f909922b063f787b2823f17044a6813105f223c449380d31a3e1ecc5bd8e05023e2e3c4a8439983e20bca08fc13105f2249c4788399066e24340df833911a617044a68d1f0f621e7c3d98a3d16f61eac51087b50556034c2478ac113ee047c2768cea873304c42e0894d11e20be44938d1f0f6628f4069839917032e0437a4d1f81a6347c5708deb12a10e664a586cf0d9a32b42918399173f191c37c439992961b3c3668cad07321acc268894711e217044a681310666249c19c88d301aa01545328d1e873317044a681310666249c19c88d301aa148c1cc88f11a3e1ecc5bd8b9f09a238164a38c7180aa03da2e0c1311296133428f876318e21b3c36685c1195a2c4c1cc8bc098e3133435781310a3e1d8c37886f5073231c257bc95b05e504c657b8131129a337e26686ae98a317bc1df8cec82632bdc70289530d5e13444a3848f02622504707895119be0efc628895706a23844493886f170a384e51e87be9c23227435784d107d2251c24788f100aa362405f80cd11a6149c37a869f0d4617846c5819f05d531464a586cb0dea148c289857518a232b2707c6410261381609886211c1e13444a38e0519d317a46744e0f95ee1aba706c90d1c170a3c6d34e058c822542674c3e5091e16441df85b71a8220da57bc1310c8204c43248951026218844a0890d11e2070c1478bdb1b7917064a586a10d9e1b3425d8453195904c64a585c1162633a44a684cd0a3e1bc435086cf0d9a260425d86b3195a0b841ec845508922f040988af701ce0d0c03f80a9001e08c40f3825699d32c4c2e08951128238147058927067a0cfc478890d11a6070c14780cd0bea254c6748b630f16180456980b9128d382e7058dbc99db034c6764e0b91e216442f381c70c02251c503c3bf140e16ea704c5851c0f05542ad4e0592a22c4c66f8be1128d37f60b48dfd0955380e0e381f105560bbc4ad82cc9c03296c3d54cdf877e123c66f88d31bff03340b48ac11bfb203439b80f499bf0cfc1a08927121a073466f4dbd8bea254a674c8091416179c2c885bb077e33a2589c94b0de61be436786cd0a4632b22e0c5c1162625325bec0d31b7917064a589f1099a147c37886a116fa170425d4b13929627c42fd85c50b862c4c6f8c2fb0d61337e66f8b58962700cc2508deb05be2c4c6f88af507b937ee3668cac9bf31b3c37a4df78de61be43668dd29bb7131c64f80f496fb252c36786cd1bb62df46564dd39296145c6e94df58d961aaa6d2c3e51b492d7e32086f316be1a7c2e14df38c8225341a2835112ae102466e86f30d62315c19f82df0a6611442e5484b8fde212a6f8cdeb067e234c19e890d066625042048b8f128e23c41478351171205a45bc4def8fa60e026f5c94b1bd61b3c3668ddb195a37b629186f89bd71bd437985131bb537a628f86f49bcf17bc02a8de584221e446f1cb7b01f1378631b86f09bbf1b3c66e4d9d9b3a1c4a6eec5fb0b85376e4a5863b0c9a32b26ecc2f91505375e2ce85e08b8317043574bb397660e2a6eac19119b9374e2948cac9ba30c64188831f0229373e1a781650709373615580d3172a297c1674dcb94420bba140c27f05021c526dfc2791b7d37260e882d09987005c00c8cc29b8f37144318c59858631626e2c2c502160c4a6e1c2f11b8335ec59b4dbf834e08b21f5c6af0bea18041f54a438e42290a6dec35112e136ee01780e899db071c67686990d2e330e58482d09843)) (q (ReplayFast.packedGroup 6 0x120c2058413004e016405180a51b02162c26f8c0898f303bc4aa86bb0df6253c61a8b1b1112221c3e087ef13b929f60ba8b1b01f2176e39b888888e703bc4aa8dbd14fa0a341f7889d07d238fc72389570d761abc23989530bb617742f0865703d229d22edc3771b7a0fbc53e828d113a0fa471f86af08e6254c63c89510bde1ac417d80ef12aa391c4ab86bb00aa163c2ed85e30cae1c0c4448883110e1cdc3e08ad30fde03e417a89dd02d207f461a88d31a3a16ea2edc28703d2176c17a86890f7218845158b389c8f1abc2398953062b19ac18a8bfd0bc6169413f81f888e707c423982f5129e1efc26687ef1c8a253271fc055068a0d441bc895701f21d6c18a8a21101e254c0f883e505e638de34d84c895631c14558856c9c4b188c0db89ec94fb0fbc6de8a7d0bda17bc4a9895118f316740778955113a0fa460585e10bba255c0f486570d760d4453ac70314ea0bd253ec3ef1b7a227453e8345069a0d444ab86af18f213341f4894f062a389263cca7d06a2255c6de805507de227444d89431292253471f87f1103238dc4a88c7912a639161f28c0e98f30fa463c4e3786a2255c6de834500aa38dc1df895307f60f8c18a4a7d80aa0fbc6de80ef12aa22741f48e4103d207c44a985e30cae19ac4ab86bb14f9390e0718a949c83083c55582f49c7f0d3c1a687370f2638ec69d81710e6a38f607b8e35818a03443934dbd9c6a36f271dc73701f12f1e19d80e3178e2a5271ac5e703e218042fd894712a238dc71a8e398f820bd271ac5e70c02251c2fd89510b2207c471a4e378b2201540f8889b128625247198e35909a20f2719c34f069a1f043c9820d041e072414a87351c6336a41794e2f8d7e1b9a716c6e70dca111c27887f49c570a540bb838a9b3b14ec6ce4e29819605a45e1cbc305a9389e16a82cd019e0aba712c47312a5388e2678b1697e31cd43968727055e030c1674baf975e03ea598c0d3166221f443b87b5100e3152598c0d316561b9c2fc869317e112ae27684aa90f3071c2df8b3110f10d561a98355153d1ad626786b498c70b5463182ce9c43123c0698b9490e721cc3734e1f94f62ffa70dc7b505992dde1c28b7701f1385e12e82530c2a08c252bc16b14ad383e707882a8acb385c60f447380aa17b41f2889b128625240ba80f90eb61d743b0880f108628ac3bf8c010992132c1fe86930d2e15942a1855f08e611dc2e78a9f01de181437189549c2f29cc2654aa98bf62aa2708cb3906a228ca6fdc9570cd607a42fa85e29bef06c41754d1d87760efc4a684cd01c61484261484b9096132a550caa110dd333653d8c1a996f385c52144b18f7e1eec3f788850961329e70d85c2955f123c26249f587860aba2b3c6970b9d0a0628b84bc823f1a6c26340ef823e253c4fa894d0ace250414086b1155e179c2fd86010bea23c44698951128e254c1df859100aa33b4493833f194e03bc68e890d0c4206c41478cb70b712abe35885fb155d329e32489f5129a0a0408f894f067a1bcc07786a311a60b9c35881dd155f23c43008951155e251a4fac56712820a0408f8df713ea249c19e890d129e05d435986b1099e23c42f385fb128e01541478ca712a127d66fb82810d66133c4a38dfb05021ac42fa88f112a627d466689569bf7159c4a08281023e253c0ba81910d621c842f385fb11e2254402a81c717660a3c486834111a6374e0658dfa999b17b41f7811f09a60f9470886570cce374c66e8ccd12a220dc2c888430b9d38462b38941023e253c0ba87150e260d140ad85550a2e1bc46668649108224343eb828f0701339e0698ce69c1b17ec2e184491be71a3c34382770ce92e460658b9095ff1a3c343827715fd27d62b38941023e253c39086fb02ea30d44fa838b0fa21f54569882f0ada13b4666ccdd0de225443108cc5838e33324fac5671282047c4a78175051e243432486f30de20d0427688d30ada032c41987b50e6e0b5410180fa8ba31c8452187cf101e29ec258c4c70d262c6a140c8f10ace0bec4fa89510ace250408f894f02ea0a042f386010bea251c4a980550ba212c419e890d051e329e0e18de48ba318843248e0c8963047c4a78df701de253455788d2850327d44a885671282047c4a78175129612c431086370c8e1924656890d0d9e0a3c0e18bdb12a617444ab866b0e2a1c4c1a2815b0a760e041b887cf0502203c2f189db87c6132a2e8c94f06a2290c3e78a2114f6253c37d8721198912c635789f512a2159c4a0811f129e17444ed84b10d7206443908a430f9e2fd653d8b1a8963159c4a0811f129e05d437886f3067a0cfc16b890d11a61aac147848d09620e04653894c93b7159c4a0811f129e0d141a8895703221c5437886f30cce0cfc6e988d31c2225322e8c5671282163c34f86f10de60cf419f890d11a60a3c0e189db068a0d444ab87150cae19ac4a981f10bd62d8c5fa85d093b7159c4a0811f129e05d41c087cf0fa21f4c51089f317622d8c4a985a31ba625344ed8c7c93eb159c4a0811f129e05d44a585fb0c822d7c19e833f05be243446985c50b960a3c34f859f077633742768dd3129a37cc06689f49c3b17840cf8d8a9c3700cc1ee4ceb8bd216446754e058556034c7024e19944621ba3efc7310fbd385e55c82ce948b0aac5224e15899e2012708c48f019a31f45308ba898ff) (ReplayFast.packedGroup 6 0x358a3b2c7650dd136f60f88dbc9d570f0c0e885ba904f1d54413854c9d5326e4009801110693a9e3918b3189fa2cc2752c7d307113a8e2c885e90b713a862a08dc28acf203c421856709913a7e1df84ac9d3b163c34b8a4f0b8d0fa602283e89d370ce429786f8973303345cc4e998b1e07a42f04e6b9cd6220a0bbc47702ee15ca74bc329021604f2643c5e9190d3a561de83c313d92f362c885e9077e39145e685ba9d271aec38e87009d031a24346844d015603c2736c68f1cda1a3273ec8e501be39f23abc3251d0106ee159859103e6085c0dd85d30eae2112748c4c90efb1fbc3be4e8f874e0e7c1b48b3a9d1b123c28480cd14dd39fe2158e7e979b1fbc41f42f7979a0bda425c3e51096173a6c2c6e910ee201c41d8d849d1707341694e898e2a1c4c743c15b0aa930464f98a2b18213a0674086e49d0b12fc25e845107bd3a0e30b86aa8cbf053c1d0435386a6197c3814e0f82de13fc7074e818d8201ba73fc4350a651c6e5ab871a93fb033428489fc9cfb212406c88e49cf71b4415e8327062539e625e84bb01ba0eca73bc3691ceb19bc38a4e0f9c1e15b2739c503156139c6237846d0e2539be0468b0b074a055438b4e6d8c1e19d2735ca2b15d539a6159835b05ed399e3908b1a9ccb1d443b48a9f020e1b1c18144058bbe10142f24e638a9e398636a87169cbf168c33285e49cbb14244fb4e5b800a003c0f34e598a0621ca72bc6bb17d92c8e15e8b229cab279451582cd19331a5437448df91be32625a8c14f16a1394e36886db1a6909fe13d827f035d3946044808b06e92b360ec8acc9c9b004c7264e4f802200240734e4d8022002421b82c71a1d392672482f29c970cec52c4e478d7a188c3724e2f895a1a5c2db4d5d8b2635726fdcb9d15d513e627c8e2e9bf3073431582cd1b231a5437246738ce60da438a4d6d897a12ec05f83bb15c60b5261ac2cd0d3216ea3d2c7270f49302e0de872a97a317c45824ba78be235b237bc52f0c8e1bda59dc18116752d1633285a30bbd2cee0bd808c95db04e409a845900d92b9e6158a1716752b0e2f88c0a942f19ac4a8c71302b61c524a4cd630989251e34a82f0913b28844f98ac305e11e8e391834d069e1d5439e87a3113a13c428087fb052e250e35e86270dc9227639e87a30dce1bac35e86bf153e18bc14b489b82ea1c8c1c543f187e21d0a3e4c71f168901be03788f08bb706141d344d7945627cc27e872315ce2e5221dc2ab01a629942fc436185561aec17889710f721eec0658a2b110a2ce43738c1f0e06135c22386050a1901be5d389530bea10ec4a0806f14ce249a037cba712a622745e8894d19be38541f4806f062a30d2077c1ef03d6285a037cba712a622745e8894d1c2a0fa466f894f128e015457680c3019e37e407789551136250c4a4806f05e61ee43df87bb13ca2dec3f7888501f2131c0b9869319d6255c38e8b1b1a421c9c0da82cc80df2e9c4a9889d17a2253470a83e9128e015457680cf1bf203bc4aa889b128625240f481eb0bc2163c2ce8951038e17bc03782f10f721efc56987ef0b7616e426383bd0c4636b2037cbd1129a2e9c4a98e15128e22741f481e9113610ec66f894f00aa2bb40618943019e07ac39387c90bc6195c0f780ef12aa25240378d211bf501be037817306c203e435d871d0bb636425e8cdf9174e254c0778955113a034c723895117a2253c5c7894707d201545764bd181a6123c5ca8bd10ac6203416887371c9307fc07b4e478262253c3578c5109a2251a709c2a10c8a170c2e2868f03be11241ee4df98556249c21d8941174e254c17c8cbe974f10ec4a080ef12aa07c45d38df909a2253c267894d17a22ee44934bd18556388470982f2974f37e45d389270c0210ec5e88940974f0aac6fc81f10b9a03bc4aa889d0c020fb405182f3129e1ee44f98e21174d37e60f889471b7b17b46be43c1878212b26bec3e508e6132434d869705e62f366dc85d288e7206440a87c10f020bcc34c85d2887703bc4aa889d08761c7c3918957129e11cc4a68bcd09a2251c1f48ceb12a607c42f683e51c8a35f440a86990f02174a675c5f506292f36239894d0d5e18042fd85f5128e25444a98bbf877e0f946758e4488e703bc4aa843b0e46253c44d89431292133471186af128e179c2fd85f500aa25444a981f10b220f942e9884d0f8238cc17a443b9b7a11cc4a3843b174f2f344a647e5857e0b044a2443b913625245df834f069a37e43aa87e5128603bc4aa8dbd08e6251c5f0894f02ea1cd45d3843b09fa0bcc0f881eb07ce38d46078e3f9bd627da6fcc04f1b7a11cc4a38be1129e05d407c8d1d8e7e1f4c6a8443b9b7a11cc4a38bbf17c2253c0ba834f069a03bc4aa889b12921efc5bd843b18f3013c07c443b8eaa20040ba84fd0f7e20bc2b987b9145627cc21d84790d2610fc3714bbf88e6251c6de8bbf12ae2f8463c4ba78d360ad46d48e3500922e9c5ca4bbf9bf2253444e8bbf07c611cc4a38dbd17c2253c35783ed080630ac1438d1d181d37e623989471b7a2f3268ecdf90fae2062682c4fd0ad92efe23989471b7a03bc4aa889b129234743dc87bf144227cc3f7882f0f9e34145f0894f1bf20a34711894d091e2cdc21d8543177d347668e89571b7a0bd40f481f112a619ac2f14d819b521cd268ec473128e36f463c80a389a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2b32121c243182626d432289ad0492091c71f82251e1a1884792896111fa3c9c40b89a50bce25d4457845f0c02265456d8e3310813c9e38f8bf593721b5c738481791fa2fd443e87b5148a24cc15e82eb01ba039440b4bf58dca2ce435c8bf49e4b188412386450492179c4d6859111fa07c430089951e4620dc421883c9e4733144998f1f857a2eea624c46d08de3122787c2b705e53c364d88f0d085e109432a82430bea304a786c42f0c8a17c46df8eba9c7f26d4109808b085e252c118822f035606840d382491e1a25847878e3f13613c3e3228f0f177624ca787c9ad0c423c3a786c94b0d8238fc78689b09e1f394c47e4f0d91fa0d1c1598b6f06021f143dc4f0b9266394e1568a0d838e28346624e3f8bea3aea67bce3f166d309629386f497eb11bc236871313712c7e26883e895db0c340068007011a0424576488d89fa2a02435c383145a2baa186c251111a192c787427f81a626f2128c88d06520034112825104fe0a64186427f801a21ac1948251044a394c446827f163e2b64143834511e60a8c62e864b1642042412d8909026a075438f80bf11de0e0c55c89fe963f0894186486b911a0ca4006822504a20c3c0848c5d061909fe1128329001a21ac13f8f0d061d21ae4468329044a0944186c64b04b109fe4468329044a094413f864b04b509fe0068ad9050e0d144468e530652001c58f822504a23c2c0d881d510d61ae436b830d027604d42768525017e09fc5fa892912ce25a41558c2497eb1c8c67b893b12722fd449f4cf79e0a33da5facb6317ea1e2213fc96513961c7c13f4f0d82123172446c329001a001c58f822504a2004c44681091e3e3c32790caab16c53c7e0068007163e18e40094f1d8e3e2ce278dc9cd038e24ea78cc7b113d2282c43b8b649e1f094411283291e1e096a78acc530a612b5e06984fd0dc621f443b87b5100e2b5a789ca6301e93c3e194822504a20964112800d053207542fa8df09ca70944112800d000e2c7c1948f131e1e096c12c81b1033e06940ea82870532317443581090d721b447298b1d061e24f4483896b068a2b6478a813b026a274c29280bf0bea272457085df0e4233343d54f1795a6331278ac35116c62aac61c4f139e223b0a787c329001a001c58f822504a23c2c4e786d10c9221ac0ea825a92ef14ac09f4251801a001c58f832900d609444bb4f0b83ae3c2c12d486b858608941948311062e055c128800d000e2c7c62e886a9e1718f4787427f938a240449b8f0b12c90946112800d000e2c7c19482c300d601940098adf1642169c44686d902ae0dcc13f828304a2187a788c6530c7e004a435c2590c9621aa2b2c90111f2241c482854107ca1c742b24e4b83aa392a787c65100253b2e1558ecb16dd3c3662e82589dab356476a4f0b87062ae45224f098d963c1e37984570de901b609c813d013a01b2606c42b18193c164f28a2b16560b3a781c2bd05d12a762158a9c963f0ca408786db11ee2c7a4ecc4cf13b12e960688ba49917031464548b386ce22ca780c363061d3bfe29384090de93bf622484c29df717ec2e5868f0d5e112420380f09df300b40364ef78d1a11343444ef58dae39da779c1910de92c6e35d871d16353bc602a8b249ddf043c09d4eed89fa12ba745c2ad1d153bae31b86f89dd3199c38c4ee78e0a09bc3804c7982e631e242bc07910ad3b961b1822b06213b8e1d383a1054a2c2a770c69f0e2d361631583bf1b0931363698c4c911b1b644464edf8c6a171276ec6db021e0c4a3b3c6150ecd3b6e28d86f49db318dc3794ed7838e074a70fca431c3e1f3a76ac6bb1c8e2ce4373862909e22a7a769c5411561071630086b4836b07140da872a8ce7178c2ee869f0b4a19cc0fc4ed18c8618d469a4def976237ba767c1d503b6218a610cc2111d1211e1a283470e2e1b5c03745d38b2207c42f585d3109a211c3e0888516662dba592c5ef16493b3607c87b705e938ce0f880551c6638e2763c5eb1d8d3b2e3e088409d9319bc3444ec78b2207c45708cd50ba538e60f88e389d8b203442084ad13de16ea680c1e91a013b0e32586391a693b06087813c9d7f089c31c86650c3d282627f80d5141124b6087892c9d7b1a942e14d0b8322145c37844f79a1613da6fec0cd1bf938363218e0c88ef014423b474b818a1d2a656c6d70da61b546564ebb88d611bc2f14e9589fa1c7435d86e710e2203c2a08b368ef7342c3bd44f788ca13da737ce711cdd17462a085d09b370aac6cd4d8180723602708c3ab1d29371e38f8e1081df00ec0774a2f8e4628ba661c0d7198515262328548988f119462344dd8d9213726d6c3291b8d35de1d78dac9aab26dc6aa4d5b91ba356a451c31f11452626447898892ef0b0c4bb40a38c02028a1f5c04507d535c635f8d708e970adc3a54adb8bd22b6a6bac2c11ae92ed63218bb499931c846644bd18c822f426a7cd4f1aed35a60718d689a4f19246934c9d92323272656c94b1959394e36c8e528fcb0af43f243ed808a0fb275cc329027e04e4033810b10693aa64dc80091d51360602780491b01323e15580d3191e0bca75bc2f11d6b1f043bc4aa385660d1c5514eb3867a2b226fec5091bf921a643483fc9d631e4c105447788ee05cc1fe8c81990203e2757c227062d3ab61a389709ac718fc379447385e611cc3de84c90f02) (ReplayFast.packedGroup 6 0x5272cc16f1cb13d5e27f80d513ed3d5632289c48cf7118c33d4f53807a303a773ccc911a5359e0db872a988b11446b3456d877e2b4c4f98c45172d05960b2856c9acf2f4432083dd00662e2a50dc7f31ab2286c6b347019dce1fcc3804ab9957228127a8cd191e9f29ac6644f4d8d7639627a5c49912592bf61478afc9e9306fc5028ab91a2d3d1e28c852b19493d1606e80e51a1d3d0e36986d500253d062438c2a973b2e743724f3f8dae371279ec0090022004c4244f3b86561bca79cc5f31bad3cde36587149e6b1f0c59a4f338016000c42d4f318da6244a797c16b11a93cb62948f249e57043c79248fd894222bc47e4f29827204f40a8809d031d3c9e28b8ea89dfb3bf42c64f258022002400980149e4700240f143d787b60f5c78cc4370022004c1d94f118022004c004885a9e1b14a43268af08ca30f5c32885ca9e173c641664ee38cd617dc3434ed18026206a765c62103621722696c6371a593b0e337808c9d7f04242aa4ebb939e31444e04e8f95b62b7429c4e7183222a2a728c9bb0a4e2382727c99f15922452726c6f5071a1c5a71fc19f03f1383e36587128bbf19ac2ef4e0b8a522bca6e5c51f132936fe05f8bd49b6f1b5467d4d9f9b3e23e42f489049b3f17bc2f5899c9a6b12d42e585c3034a1a9c2cf8011086e00246874cc58932265262ec49919f53126365834115152bb660c8c3b11d902060408aec861b020418642518102094261fc0811e21304e0408e8e980f02047714b5181022d425fdc0811c9d2fd60408e4c95cf02045734b3b81022cea1a4c08106912e860408d9e96bf02045af400981020022008c081002120e604088388f5b02043d6429981020a62451c0811145004e040801295b3020456c4b2181022c82585c08116152e160408c06967b020462e4b0781022cf24f8c08113e129460408a5095bf02045834ad581022b7a046c081011905f6040817c951b16743228b28941f283c16649b98dae0b0c5fd49b5826a04fc2718116936319ac47349ad810230dc0088009086e343a4d4c32d1519269625d80310979265625d84bd15ea36da4bac6f30c9223b23d7c7af059925862d186d91d7d060e0c1813e92972e842dd49339a4e19144914919840203e247ec9c111d214ac28c8d34915f14b428b852911bd20f636886f48f1b0d2c1c24539877e2e12258c541096111be19086f288db133c6d1446b87ca1312234c19505e5117e06f8067027910be07782f2885b07640f0849b076d109624785411c1d0e1e05f82a781ee298c57041a7834e07e2040c8fd010211a423786870bea180422f89b0849f0d4470f4027804e0162124c1bf05a9090e1a38d1883570c9c174412f83ba2f9a045c28f113502260f882f4810323f4310846b085a10bc234846f011226b464986451da217ec29c8919136207c404089b90d7604bc49981bf05561a3416682870f6227a439c887704161b942f6871d132a028c4d4408181160204234846d08de1c64358868d07260a9a097c5fb025e299c4b0412f851e0922044c8fd0356188421784250b56093c32a83870d0a17d44d882430112252c159812f141a24ca097c9190f1a0a3c4b0833305f20e7a044c5f513622464044883d0f1a04bc1478960907b26d44994243848617d44d8808b01120d141b98e51025e24cc7658cc4825f0ccc36882bd0dea0c5c09789908f1b369c48c43879232070c310846908de1a34143838717b626c21c3c46b011611bc3c6424f91fa11ac216808b08de1924761824f070e26c42fa878d8bba3aec2d281f8870f18841c345d3838e08321c3c3870f1a258438f85d3132a18045f189a902ea20f44d284fd0a822b1241ec46b010211a4267840b15aa0f4c02c45d3870e1e344b0871f107a26941f288af135215041a885d2915f0224040846908da13342c28c3f0a42062241ec5eb15b60efc41f87ed00aa334a3c6c46908de0a84346860108bd19663c68ada870f10944dc8e71195a19644d883871e1519664dc8e710d3e11ac23785f50bb90e1e4dc84251ce232b436b86a308da11bc38c8345011602242f5859106e207c41598bbb036216e46e58836849f10b4761862101160224234846d084a11bc127838713721c64738868d0dae32b42fa89b11ca624cc1978370870f25d4457846908de1aec41e89a90d1a179c2fa8601136226542c889b512660c8c197894b12c20d2c38f8b3910e221f443b8a7b0fae20ec1a98c1f0e062b6c2db8659134a0ef42668c3f188e057414a8386936b331442087b5148920f638e8b3910e221dc53d883b182617d44d88cc512660c8c197894b1992258240bc31d073d1e761498a9e8a7311ac237853884931c7c3e442438d9639c2117c169170506ae216808b085e084c12186491956324c117822d1b7e06ac0d0862111fa070c3ce8ebb1362092440b88410f26304c1438b62902f23f40458081198a24cc1738c1305f20a9a3cec8fd0c42179c2fa89b10c022654124879d1e46382c4b0479d8b2220dc42181f110790926190832712c224cc662879d17e9090e2178425136a38fc78682430caa2464217808b045a09242fd8621102d2fd614781bf0471205e4b08f2718260a1c5fa87c98f9228b459c42498c4211ac62489b911fa092438e89a90146117e6de8994849323f462489b9167221f43da8249182e24ca124c31b05f2)) (q (ReplayFast.packedGroup 6 0x99453a4b338e4215047508b3714e729cc5994c53975a1a9c5264a25861a04bc52680df01b20ee23b6c0d11fa113de0888f148077191434740398eda1d7200ec01d007200ec1a88901019a05a427b891d051e31b41c044f782d2046419e816515921b445c1894e82cb0a1c56486490da21b3c36686f90a6604966298459189609f451a403b86a200e448088e312fe269c36f8f85051e3d944a782b3170605c40b0803b165a1ee43e289f3166a123c6e1821909ed026e3c4878b14422e942b6403b81a2031407980ef05ea2aac1044039803a00e4193806f013613fc066834b0075026e19f832700de0d2c0ba8721070a1f3c53d8ee6807705d4390809a807300ec1a881750e4200e406684ff0137346404d8124807305d4390803900de28941c241258faa20bc0ba872102ca049201cc6d102ea1c8401c8707051e2f5e636838880731b443838bd702ea1c8414783890fa61cfc63c80388e0f31ec46640399ee605d401c80d10e420a3c1c487cf0fa2288453d89f30e0e197463f873480770d4401d4d158e7e3a92251c4a30b792ebe46b80d901be0ea24bac8cd11da0c3406c883381be20c201dc03b0d8713b437a86338d9e1b3465586f881371f4c3ea873f105e18cc07d403b807601bc39081750d8a3b4a01dc1750e421b0c01d81651066026c04a8bae82cb1c842a28165156220ac4f98ae490671b0c4ba88330fae290a4bac03b02ea1c8452181258ae634543e787d10fa629ec4f9873f024900ee36881751ee600e469e829512e900e601c803b1d993dce0ba87210a8a059455888290d2a1d0269ec6d102ea1c8469e882914f61c1c4ba80d1051a1cd41c287cf0fa228844f98c7f9a9615b2361c1750e420e243ea843d905e29da092cd130e0e03ec257843d0756049232ec1ef05e915b66d482f087eb1bd43688c7e824b0fd409244258bde15b2092c4790ffe1ff43ec873d0d86197202bc28f164900760e98937084a3e7c1a8872100ae234427f80cd02ea0e143e887d30faa1db44f9873f105e049400e84ae80af0cb40ba87211ee60e1200ec01d00ad10960e989371f3e1094390832d1f4601bc1a58cb51ee71f3c53d8f729f3f074c49b8f9f084b234406684249f3f074c7c3cf871f3d109639084249fab0bac35382bf1b152c6638e8b3090031b6c08788f706251d162b18a12812f194c5794057895e15cc07d8097087a0fd423c80570e8a2002584c52f0a362bca0e9c1d314d7259470289628f3b1b4458c41d394d62c244dd89c106a2074a318c9430f39074e35d8721134625ec45a8a431c3e1f3c3e8853f14f6279451587031e3a2cfc30284470ff61fd471381d30372072c7ec873083a73f543fa8631037a07440e98fd9855e030c65b4fd5838e06fc3184b0994d62c244e483511fa93f5e782875c9fab034c4ff86bb0e3e1eac4f48a7b0fa621dc381838507063c7459f826502e20584223860509ea354a7e9c71f11c633047c5c5091f153f4602480fa94d72df44dd81750e423f445354a258f9e29ec5124fd193763ea447080cb06a20aac65b4c4599ba31145e84fcf851e06fc57d83809f9b12442498106986f1bd47838c369f0b3e144714b0986a22c2261bcc370a652c260ba80d30e420e1465b87cf0d2a2c227e5c59f0b893f263e78a7b1665110622084470b7d34f60ba872114ed2f262ff85cb0b8a0f5469e442d87a22f2421684be9f8f014c0774f219e422dba7e2c40915913f0e7c187029ccf294c51f8aea850312641404195832a07da584ca7b1ccd035e06b83c716123f0a0b2c54502c93f0e06b8dc890ff281443f8cc88e0f119c23287069f8304d409c806b048a04442984fbf8fde1e044a44fbd96562dba4a4c5ed07ca25227ddcf9319aa29127dcca9b12d13ebe1888faf062d3ede43a8a04965317fc5944f518e423d4223ac6610fe6216423a87549f6b0adc077443f864e01ba211c43f08453ece258886e9f63200c2544faf82ae04527b3c6d11ecd3eb62c88eb49f5707bc3304fa9865a1b4437a8f070de6146c31b87829f4f3e8c4858ac91f0f3e1c65c4fa5953624ea7d1c33f0682242a7d0c3e9033d3e7e37b86f50de6146c31b8ca49f3b18dc6554f9b858a042c757801098cb07c46324f9983e239a23d4c0790f520a5a7cbc1db05d53e560ec81e110b518ce04b85728847108c3194f2d8a2e3cb27c9c1f1190d3e4608d84a89f1f17ec5af4f8d81aa27fa7c5ca33167d3e2601683de833f17cc0cf41ab857a06aa7c3c52f1a453e167b4891c9d330acc3628e691d321dd253cc2bd14f131ee37a8f070de6146c31b8cfa833f16746c585e1000e067c63d464f8c9e3cea7c1c65703d2178a7c0c10b1b8a1a8405e4f7f83c207644184f5b9eb60baa7bece85006612fa7bdc6c1141d3de630084129ed700241ee4a0f855a3daa348c6950d22283a7bbc48d09893dd6195890a9c17145c70541af842606ba274c4e9093d3dce66489269ee3140c7824f6f8b2217ac6c64f6d864e0b9a68ac53f1a292ae655c878c8e4b0edc3924f6b9c0228127b4c3411592192436686cf0df214bc7924f6786562b227b2c6d1065a1bcc37a8f070c6e146c7924f63967a097279dc6d11e7529ae0378cc914d61e3262ac9e513e631527b0c54309953d7e2978ea89ebb191c65245fd8c8217f42e249b5936a055c09a4f5b83b207844304f5983b6) (ReplayFast.packedGroup 6 0x17342508fa106a2214413683e90e3e1f244c9896f11522454304848f0c52188c1e38d71122e1fd403787e3165a0f9c64643c78e3e18243118629091e1aec1e385af0b6a29343e7880f14f62cdc3818547143529366a883851ab2058433d87351b523a424fec04f070a35640b0867b1b023a423e4c71f0f2a173435d8055077e35c43e4848f1b12031448b806f05662da45968dc30c521ee4232854b0f8a1dd41d88d7e922f0cec35d871f057a0c346c5858f1d8a1f5c3e0838305ea07f40f485bb0bc6333441b47c98e3e0efc6b880550d76245c44989110c12123c31486230f91214638f87950d76236c44588dd11ae2394247860900aa0efc31486231ae21f266c487fb018a03443988d5d03d60ad475a82f484db1aec38f828f196a21ac3e787d1130628844078a7b14561f244ee8703128618bc17a854704da1fca0dbc01d17c606dc68085fb0d761c7c24789fd06a22ccc4608987133a2934490828f196a1f2442887cf0c5e189c510880f05ea27740f78c46949b239c526833b1b061a9c6b78bac96671c7c6de8b329a0324ec667cdbd125d331e0ed8be691e323c474b806b113906de0db89cd192b36f44cd41b79b3e06da128c2bd11ce094449041b78e3e06dc4ce8b33932625bc4548b32836f123c35d871f00aa0efc6b88dbd118226bc4c386091b1218a431180c501a21fd46ae872b03d60ad40db820d0f261de252ec169019a1d3452e481d82c234fa287c819101a123c262881d0a8e143a304c3510d761b946e387c910e221dc0b08171051a288453d883b0eaa1cd42b6870310b20f1c0e486610c1216f25b4c6bb0dca2da44388877144220ec73481fd0b7d25f615e897518fe25f40204c7f91da25d45f34bd7857a239448f830d1cfa2f9c0ed897d10912ebe1868baf17ce04e40ed810b0751083e02a820e8a1f143c4fb4b51947e0b524bec00b12f92cce1a886bb166635641c28d5102c22d44593887116721b9c2828a9f0c0a1c0c71c888896a313d43738b2710e12cce3e78b2794420222128c2511e6635bc5f381db10b625f608588f11d2e04e4035806515be1b6c44e48f18a2a149444ecf9b0db20042419c8ed067631bc02082e705da0afc41948538d762ce40a18d7e8e9b1d3407a485182e201445ee479582d23e2a3bbc0090a4a04fa3b5c061039e012c0108cce8eb3148c37847578b6e38bc34c86971f220c0a32ecaeb0c5621dc41d8ada89ef141462344d98c52311a235c48f08d50e2627a86e6860b23c40b2c325119905462c885eb198d010647681db03aa20c200ecb3312022ccc1bb84a103a624dc1a8801d00822474147815113920c9c19f806f045e238a0a8c3770942074c599893706a20074020891d051e25fc4d3871f0d763f4c1c1886b02320c943e787d10fa627140378a210f8629ec515873f183e1c0c3ab8b3f1286188431784f50fb21fec2fd815102ca078400a80af0ed601bc4bf88b9134e152c6bf810705720c1439882690eda0dce0b8873482cb2e2c7cc89c680830cf419d8fd313910076599801d0082070c4e281650e3e0dca0b2cb33003a01040e189c5036205941b9cf8f139109165108a7b1cd234043814165851e0d4459983830f921f3c3108a21171602244e340419666128400e81b106a2247402089c91ed219245648cc102ca3cec37c86cf00de14cc15984590702096c3e782131e690106599891d06ee12840e98937003a06c41a888bb0e3e1aec7e981191aea01046a6801517ce019c037821f167e1b94276862108be04fc12d825d04e22d42020cb3306a23f4c35d871f123a00740d8830d048a01ba00ec37709422ccc1a8801d13921c7c020806f07120dcc65a438996660ddc250801d1392010403783511fa6046435d871f03a624dc48e83891a9a087c59f86e50a0a13d41b9871f12fe22e44d38d091ab2354454f8623138a17ec6294389966624741bb84a1003a2724020806f06a21aec38f81d3126e0754122c21f167e1b9428284f5048a0dce64a87ce848b188438f897f1172269c1c18d091ab235441438a9f04aa188c0d68a491389087e64a887080830ddc5998351094200744e486bb0e3e25fc4d38041196a1f3c3e88a2114f628ac3818b3f1286141427a87d910a202247d582f482a30764593404186ee12840e98b33126e0af41a8801d13923f4c08c871f117624741868d4d05d6076c00a810b1f82057405e84ed0082054205ec10b1e523a5c05e806b0d4212747cd415197ae03d448c889d0eb501062508b3311760ddc00e835113923f4c48e81d3126e04641868d4d057a0bac0ed801502163f040ae83770df62ccc0688351094200744e48fd3123a0c340e98937057a04646a682eb03b60054057812f138a1aec38f897f117201040a883890f9e1f443e98a2114f628ac5d88c1f0e061b8c32e8b630c4618a433087f310a6214426c872b1b5216543bb4151923a0c3400a810b015e0bf44e4837711760a1c1468295123228ac371862302a205041b9807f04f6063c27b813882a322e44d387350eb21e5410f404186ee2ccc1a884a1003a27247e9830d03a624dc15e81191a9a0bac0ed801502163e041878245026a054402049198f721d7448c82f48eb325fc45c89a70e6a03bc4be856d1b5216543ac87bc98f7188c2dc4c6d9f0e2342599c351166529d6417857084cb0af47b6426184c2))) (q (q (ReplayFast.packedGroup 6 0x2f4599c52b0a321e1258fcb1b15fb1c7c44488830fae28ac7158dcf1da921ae147886a95f318a42db498582160c2c076802f13092b764ad8ae08c3b18740d685a89577288453d8daf05e12a3660780f900aa013c01e402b82ba00aa274c0bb09d129f600480131a1d297e1128fae949b0cb419588ce8c630a2c3184a1b8e4229f23b5c0c90ed524b608c892c93fb1c747a649758d962c3a1b0cd0306c124ce2f78e328ed70f0c3b5447588ce11d2496c33b175d2236391888c922f0ec46ae48f18e463962435c71f10d5237e1868eb8913b1c8c68c485393523ea2428c34b1ea1207e2f58c648fb71c7472b467b8a3a3bf201ec03d0cf51e16194889c88bf0cec22f47578be22a32308c51f1e59181e2d5893288df1b442374605857e392a1f5cb1f07d509e622a8f88834f09e40d345f9864e3dd2158c2b1059d05b60b6838a8b5f05a463b459b98e61f6c6a4450f85e235ec722450793fe297c5cd44f7867e3092256c6110b510dce156806e868328ac78e421b95ba2b6a0dbc16106e5041615585f8803b007437d84a1036e04145f183dc83fb1f041784105820a00740db8903043623bc06981fd0f6628f45f18b9b11f107f667c8b5900de07f4576421b820a00740db821b119a2f8c47c82191205086e293833f1a0e309210cc3bf1bfd07f6368832b1e761e5431f86f50a2633ea082c01d17c600740db86fb09420f7410c801d036e07f427b806f020a236c10d8915068212b210dc01d1336071c5ac87ab0f861b141a582ad06020c0c3da88a91326034c36f855d1f9e08540b081710eaa1d4440f87691f9a283c2c8867b0a1d04160fe82191336071c5ac87ab0f8613dc03786c506960ab418083030f6628f45bd88a912de264c06981690202041407f8abb051a0a5439a89f71b62141c393821b1a9113de10c801d036e1b7c368835311b605a427b8e4f0656245227bc21903fa266c0e38b590f56203c0698fcf15fa137637f8b36843300740db81fd01a61bec2508c5100aa0f7426e806f055a2f540b488e50a4e31d400e81b703fa034c02a8c5109421bec1ee84dd00de0ab45ea815d0dbe05a4472852700561b141a58cf90f561f0c180830302e205844d588bd15da247c27b8215042e08642f6881d0ea2166c3b48fcd1d6d137636883530c0a23941958aed1c5107f600e81b70df612841ee81fc8847193464e41fd803a06dc0fe892f09421f8c037842309ba236c2938c250df23bac36786470949137625687e3185a01ba256c6df1c9e245436686cf0f2a129600880091da1108e19f833d11b630b448a41fd803a06dc0fe8939003a16bc037834b0d8a24c444b892b0dbe12947d3890b11a2108c56487951a4512961a586c5077e17bc02a801d0aba0a3c0e18b250f121e2c3c88bb113e62b4c3f687d3017216fc1ff8381094a38d431681710ffe11ea211c3bf0bde01541bb8119019a2e241a1875b0eba1d8411987c313e62b4c3bf84ad09ba1d5c1ff869b0846181c18045af877e17bc368835311a203345c4875d13e62b4c2578af91c5d07f625087e300de0d2c0fe88510c0a1b343678c931bda3cf20fec2b3069601542f783bf03fa237c2d78527184a1be477587848b5f214c2d788ce90a7015442948df80aa3444429c28f164a1d043c44851867e0cf4472891f02d22e241478b788fc71b4419382bd06a62b2437a86f31e0e144c31b80110012004c0f280e905d516be3ca87c90dea16bc37947c98d9a1b3c46f47958a462dfa3c2c6cf0c4232ac14781c30cbb2e8c59241fd86a205a40668b890eb61d7439f8a2113e62b4c3e98e69017207f41c043dd8bf619044f885c50b8600cc1ee860988563e84706443f851e070c6d38f210c420acc21f86f28c0b1bcc37a8f070c6e144c79e45b58b220a3c0e1894b16c516ce1a086f88b5f18fc2d6c51311bd0d4e293879c836f00745f18353036e241c250899f1d763e842a5cdbd13a513de02a8b5919ce1ec41bf8ce286a700740db848f1366262c4628907094224f45f1899f00aa0fa41a88dbd13a617d47d089cf0bde0efc6c480cd018a0344474809b1d9a03e40f4875b0eba1cdc2f08a210b1e1a9c74c8ec5064a01ba04dc16102e203bc720828d0136359c40e409b81de1cd404d820c836f2df40db4261850e1a2210fc42b1c1907de02a843a836f00740db88ef17c6007438f86bb11f623d444784a111f20d443ca821f07d2123c1a989051f420f1c4818b370a76152c0fb826100de0acc5968eb70f76163c4428c1b0bb909864668c7f0b5a010428a849d125907de1a886bb0e3e21ac5758261052621c43968a210f0a0bc417a82b503ed0d4e1a886bb0e3e391440c881114e21f5c515888507060e1459c8b3f183e1c0c1a980990c0a13da10fc71f0d7623e41a887950bea17ec48289030cba087a2d6c8cd11da0cec63f897511e2010210fc591091e2f3475b81b1056631fc03741b7836e087c2fa83771be1087e2fa801d17c6087a1e3c81914e21f044428fc305e909b631486231ac9087e2508fa10b9a1aec38f835104da214410f83c70bde264c4b788a90c12123c31486230b5a16cc6b887f50ff61f8c1f384c91d22206415a82b70fae1cdc39889fd01a203da10fc71f0f2a00744d589831336247c02a833b17ae01bc1598b2d043e32446e187b914422cfc06285470f8a1f3c2828852878f) (ReplayFast.packedGroup 6 0x290c4804a1b8d8a015450d8cc116ee1c844e28b39123a0cf46338ac919b31b343084a1b8a5a0cfc5458eeb0df21b3c3238a1b1e492dde02a8cc116ed32de55d855d099a147c5fd8c1f18ce32dc5d986cd0d9e26043b18cfb05c22e7a65bcc8d02d236f45c1828f1241319e19e8c66991b36f44734c738a3e13343e787d314f61cfc38280fb0a7602fc2c28b5b0502260423f83df13d618dc0044bfb899a13dc3508e4295772fec55d8c730e4231de00e89ba98e700746b989ba97f700744cb4abb8aba007447f89bd00aa2fec48d8b3902d2238472884f7067e2aea5fdc33d0f2a2b243668d3296730a3c6f78b2495771b3436786f90c8e1e0a2fccb3909422aec5fd88530bf223e4497899b1332236c0e38721128d17e659c8abb17f612844298cc10bf21c844808937138a238c02a8c3b838e29360658bc28bf32ce455d8bfb0942214c66086d10bf229345d988cd0a82032c68c8fc9196d293625088530da2293437986f5159218dc61d8947115d293602a832b070a30ec3e989471762239402b8a4c8bf31b442fc8f070de61bd431b8517194917e638f85f897f71b44266851f06a627ac6e5849b0932191c31b843717f60024009872495772ce425086d1064e37a44298f070de61bd466086370a2e1844008800919f6004c6558721103601541478aba967331cc00e88ff126a2ce44cb4c73803a23fc4cb8dbd137e1f8c632c4d315353176368851f19b9309600e86fb06ee24d41ee81d2967326f40e38b3897672404266851f13d62654323863718b92ce61bb88ff03a601541a98e2911c12bf61968c248e3f23bc49c85ef00aa1c7a2f9c7310ff5143615e85f2888f2ce459f8943088e14323fdc62f0c4e1fea489c6d912251fde0e68c768e3f070c3fb45f3864a29622b2c2790981093e39e87fd08f507f61278907049e2ecc0fe89c907d2267c02a81750696274c2f9859d0bc207a41a88ecc869736f44cf43418c86170a127cbb303fa093c55a8564849f2ecc57e86bb0e3e07f41f48c6500de0d2c1278c730be616742ee8e1d0cae2e2c38186210682220a639c34b18e5290e7a78a4298cb0fa454c856586a232342b24a998be616742ee8e1d1b1617142e38a9905863192646c35118e7339c634c9991b7a271a632c60f0d561b6c1eb4c6382d2032c66c486b9442203c4354bb395fa2a4c0fe4afd95fa07f258fce27036a030c6314afd95fa007447f4afd9f420074639899684db0c346b4812e83fb09b40fe8c6515fa2c7a1aac35509792c7e4e4872106a23eca57ec2c906ee221e17d8762875f16445be436181c204fa0fec26d03fa1aec38f888706a20ebc1b041fd8d761c7c1a883af15fa31a444482ab03f90ebe1d783b105563ada57ec55d15f929d6325868e910f1aec38f8c69134e221c0ba8a7486c3339c1b04afd8e3e0d8257dc0db01c200524a3c16901962bec1c2426d84da241c136899f18ca01541a88afd13921c8450d84b1128d2bf64cf8dbd183e274a55dcd1501f11fde1478bb284db09b463287f7120521ae71b82f08fef266c02a86bb0fee286c4e247f7933636f460f89cc89b3269473c43558976269406d83b284db09b4632835509b2093e4808541049d136660f8904878f126c0204355878e0d5447c43f7857a0c944054355920205d41aa43c791f217a41aa815d02d223bc26688cd07ca038c2908e43098616342c3848d077611c429d83f686ab16442f48cf90e3e223c47a83e506a2371c6be8b77070a18a431181f303ea012c02887cf101e36aa136cc6509b209b44ce899312de22a41a88c1f163e2662136c4d918ca015435d83e906aa21ac1e3826d0362070c55d8a1b126e238c3fb891d0bea038c17586050d4e362a55dcafd138d0f1e50d897e84db01542f7826d0bea1aec38f835114362aec5bb83c711721f3c438816102e235643728e470c52354c6238495098d09b646089af130e09b44e3486b86aa01542668c1f0e3e24ec47380e30a420d44261886b16ee09e4490815d067604fa1aac0551a02307c1aa8c8d12fd0d5664688b9134e0d52646c6bb191934064c388c1135e0d5260fc4cd1535136635d871f1b7a25bc454835101121ee451087bb14561f3c44286e51c8e35446ac84d9183d33e6233846510950d560b486bb0e3e2ddc5ee80f9052a1d7451583550dc9339e2a08e1e86ab391c27c862906a93196632801d13821c7c00e897b13460ddc0e9855d06a20d82671c47f0c9634e243cc5ef077a18a443c4c6598ca00744cb88ff137601544e08afd8d76286a136c35102ea1aec38f8afd1c3e371c5d987030a7e09b2666c2ed05ce0afc6b44a1b86a2286a64ecdbd132d2d763158b5c991b15044784c778c5637ea632cc650362007449a8997138226f447f871f0386246c1a888ff00aa0fac6de89bf0bea2aec3ad80f701f202fc0b488e106763f52632c01d126a268c4bd8997138226f447f83eb00aa1c7c2f7835110d6246c63281db03aa36f443289bf015e17d470e8abb0b1e1d6c3c4883701f208342dd816102e20f0c0774c739b7a26fa632c35100aa0fac6de89bf0bea2aec3ad878901ee03e410680bf02d207a447085e106761a9c1754abb94422aec7c182f498370c346b44baf8b3e3b7a5d1c27907be114c12b416d852a05b2019c03307652dfe0268fc696fb283c2468d6c96f3164475a8b6e96d3)) (q (ReplayFast.packedGroup 6 0x1a5428282f3003607ac110401b847608e400d806284030d340ba817102c20074438880f166e3d4c6078751075a208c2a6841b0842080211bc34502ee0de41a6801d02d229cc0b88161057a059447a8313062203f410982370c5e189c100838904c50806247834d02ea05c4438887d10ee28844078737100e2cdc7a982010b3606dc35f84f501a238d46d4819910b908de47a817102c208dc1c489430dd61414131c88f153d08de438887d1442203c3d08f53047608e440e81b7003608dc6d48468846f21c443e874b0f421cac11d801b047105de5238176840300741a78b370a9a303c41083ad0fb105de100826307e20e2c3e88a2b12860e243ea882f0fa62ec439f89f302ee344c3b6823709fa22342b98c8b1a96304431587fb0e621fd43ee83c900aa0fcc69d423782ee098c1c587d114560e2411b43f18a0a18bc540423787161f4c39f8d130f9e203c00e834d069e2cdc2a68bdd1046013c3a841778402098c1c587d11456250c1c487d5105e27cc3cd87cf101e0af41a2816507e213f444684d71a961b9c608862f0c561fec05f80d10d721fd43a483110fba084c1e4817700c637dc11b43f194560e2400e834f166e1534607882110460eb43ec85050e5d098e100828f04c60a4c1a788270c6221c443e8877101e1cdc403848f13ee132425480f901a20fc2318c3890c6218bc375419983320bca550cb570e29209e1a7820104c60a4c00e84fd09ea1414318887110fa203c39b8b371a26209a539c6d7121118c614788f5111e18c252ec509019a28e2100c201148f29743498dfc84030d341a782009487135c4158d04930316cc5eb89c488330e247238a9f0a0a18a43754201803a080468988c90eb6203c65788468403080400e8345128e106426b84438eba03d220cc419003a1d343a88823071215342478dda8833347468d4201869e260400e8345128e0804438887d10ee201c39b8a210832352c39b8d130e6a03446d480c5085d106668987511046203c27e84f50a9a2cda100c981003a0d144a380d1018a080420c850501de2cac375844318221ee417942018712260400e8345128e16cc15e82010dce1bac35c86bd0c420c4c1888d5b1a8e042408582250f1a1f341d48a9e84030804689875b101e3d4a100c4a709fa0e2406880c5017e00743a888230a9a08041c587cf1437203c59b420187121d44411854d057a2cdc40c88110e6e1f0456980f90406080410382f310d236044c18bad1221260600e8345128e0a540278bdc8e5f28ac1c489f30dce1bac6088d4b0d7a110c39749478b6623344848f3f10ff010463f43898d7e0e22434c9170b750ae615c821716690d4636886f30dea3c1c1a9835090a31b3c00844118822245c2dd8e250b6d1f9e36c8eae8f0b3a5c03587848f1b000c03381db1ec5193e65385c48ba30ab47008a368b5b1cac15781b90599104627a8d5686a318dc2d6401d803a0d421eeced90c221bd21a8c3510c9e174463b43d18a820f721e6c5a11e89009626785ff00490076711801c814f269425d83cd1e310166490830d0f0a216a012c3d10822102c0538059004a008c6d14721899e2e3238fc04715a62fe420847058fb6032c5a8464f97c600722d9c3250646233a258c05516710f7625882f114e627721d7c3e510d50dfe4f28a0283fb0c9c0d584b70de9074e0658aa0805727144dd8c51126d00761a881fd00560dfc03781d3003a23fc5498b7683a70fa437d837707ba00741d781d30bf2290c2d945f98bf62a6c5e88b49096a377c1eb45b38c8217ec54885b30de2184425a8b408b671a7c36686cf043e3c921eec3af1f1e0cf419f8a4311c630b448e43af8df62a4c1ee437f86fe0d0c47783af12021c847d943af803a317447f437f868630942508c5d075e24bc4cc872110a6193c46d837f12290ebe62e84a10da2015466e88530c9e13b466085b30e4224dc47183af123916ce66083850fa61f5439f882f01f616cc0658a7711c516ce53b8936875f032c0df8bc286ff06fc4a34343864e3e3a015c35103fa17e403786c51436007401588f9125e266c4cb81c710fe2664266851f183e26746cf83ae80571bec00e802b11fe2ddc2ae84cd0a3e2ecc36686cf0e0a33ea015ca1b00aa00ac1a18721126e27140e3878f1c520a3c7c24343868605d466089371ed23d2448e434386861e343e787d114f627945238cc913890d0e49b88510e3e2ae20e9c1d3126900ae02a8a1b003a17e401585b3099a147c60f834302ba05a41bf8db50b1a161c238853b10d21e3c4e6898111ca17b41f280e107fa0f7c3f384bb101e3dda3c7c1c70bde1e3c523486992723e9455c85ef07ca21a459243438d8a1bec00e85b3099a307c02a8343055a2a946df89818a3e13345ad898105022bd44f586371e792a9628f8055038e17bc59c8bc516fa02fc2c88981124219244f543438a3e0ddc49c8cb916723e8c1a1864913d61b3c691870588fe38245e045b380aa24d44de81c70bde291c3d987b116f61ce4108837f01f100ae2ae80551436007436285f90056133428f8aa502ba05a42c3853b0e0a22243eb87b51a2e2ae47db8a47123e349c2d94ab99f4e2342552c6c518e60e12015c6df126a26f463181c71ca200ac55c4a1b9576286c47c8aa513321c846b94aa58a3e32dc6338aa4996f2fec11788da94372aec65b8a1b16ef) (q (ReplayFast.packedGroup 6 0xe63898667075a1494695401b803a01c40a5816906a2007400d807113ae10241a28039139610740b2403980e200740b2814b003a006c03889d7068a39ec07e803886a305dc49f414b80e200744758351091e006c4eb8409068a12840a5893f01a6107c196801d00e2059220fc4090dea3c1c276851b17e63aa415482ad0ece255a0a5c34509ee052c0b24351891e007400d807113ae102437986f1067e0cb4276893f12ae034c1568bf282970af473d83270296043c78383510de5107615e83270dea3c1c379851306a31d9c754407180360d441a3807086a30de41a843e1868e253a1e4c2bd06223cfc1898edd0792127c08486ab0aaa06b438d43c9857a0f821bdc6470a5e2bc21a8c3c906a20d141a38927083a24dc00e84090e2e14ec65180cd11a20cb43ce851b06f5107600e84090e2e14ec59b88190e6e16bc57e88d088371c5437a8c5708333c1c379860f0759052e1938c36807305d406685af0072052a1d6c43707590fce19e8abc86a300741a883f319820074204848f068a2bbc38b853b166e376c40c80cd0e6e1f0446e88d711ce03e41a6834f119a07c46c082f287e710241a2833f15de1bdc58a87150de6146c32b86670c42324c65580090022004c42d8a2710610d461a2801d0812123c38b853b06a205a40668dda86a30d1c037832706a10fc619f8efe8793006c1e4893c87c308846d643c980360d1c4aa82bd00e2231c1a284a1120e1c5c38a853b0cae19ac59b89d3103220546de87370f02267c2d7881f0c0223a44e78325144a018a1d6c01114f90eae67a8d4886f73c243798c431949052e27f812080e31b2c36b89548037006c00e8071127e034c247814b1d4e26dc464834d055604145f987ab0f6613d44078b7b166e03d42a6817112f10a8e24082a314e901de2328076846f3d4c64f8cda8297052c11b424f9e0a1f420a2c14501e901d62fa8bfc80e30d1c00d807500de1b5c1a280710d2a1a4c12787230dc224dc0698bf2849f1a5438b824f0a7624dc0ba84fd158901c600d807500de1b5c038872306f224da038c01b00ea01bc36b834500e20de6155824f99520412038c071126d066671a8da903321dd211bc1451bb505de0698f13020901d603786d700ea0df41a287150cd6195c38b853b00360ddc17d8a83091e2cdc6ed881501a61e0449d88ef103e24e203ac34d069e01bc36b801b06ee0d140bb82fb0e2e14ec1278075011e2a0c11b8931112e24ac20c8938849f226411bc0d3166e2b044ff4177868a1c5c29d8a1b10e105961a38956812317ac7b781c31d62210203bc463155d01d638b87150aa23b0a00dc01b068e01ba038c17509fa3214439401b868a007400d8465136e1b5c0b28091134e05d403888dd019a290a038c091134e00744db86d71162107c20e841700ee01d403882bd064a371418881771a8e31641108d0e82ef05d42b8882b145613f4458846514861bac05f862b05d626ac0d081e11a1d024600e89b708ca118c250809111ba03342848b1281231b5c38a82bd064a018c45882bd064a3b746e283130622042413e861b011a05f462c80651abe1ddc3fc401b803a006c39181650dae29cc4e58be3134208dc00e801b0e46059453986d713962f8c4d080550db61b64754843911921a7c1bd837d057a12841928525069a0d3c30489d10bde0efc71d87f107fe093c0488177124a08841f08ce282ef070c567416586f61c8c1a2801d094205944e58be31342242402a8177046f23ac06685091712080651c875c82ef242415e83251b8a0c4c1888213040220d41108177124908060d684e90d5505de06f817705d627440d8862b164a08e43cd878a82cb0df439182bd068a1284100823706461c5c38a8379001e2d5c18c80fd02ca03342848a3b0241059638a816511c62f8c3358389991a236a1bcc2bd04c60c645ab81ad0d56139424f426389ce2a9a11bc2bd06260c4438b871509ce056413e861b022a003c11680b501762eb417586ab0cd62872100c2bd068a04641928edd1b8a0c4c084823704661c5c1008554847706845ab4237857a0c9425080628443037c7cb4201857a0d14188822718b2128418984e9091e00744a386ab108e1c5429d8b371bb6206405f8737175a0bac07c85a903b601542ec83b917c222aa0bbc0df03c20baa00dc01d068a05dc0ae816902ea006c11085b302e2058415e834d040208dc464898f124a23ac20c8c591b8a260441a80df175908de25082bd068a05dc0b4801b0b6600740ae817504420c4c274823718b21aac11d88e3117635346e28f97077108ee00e817702ba05a40ba801b04420d1415e85b3094208dc1898201069a251c0b881611cc6211c38a853b02b22cdc40c87c10476235c4458115083202d45d68980847716cc62c8dc5047618842d98be30cd61e341288dbd103508ee1c486e50dd61a5435e84ed0a0a2d9c4968a9e846f16cc15e8063119d08862d986d70db21b6c4e5892511d63aa4186852500d6237c09d80b501be20d200dc237046605dc1bc817502e205840b482bd05fa0d1400e84a1069a080400d888b11920c94031c6d71dba371438a8311093e2d5c0d686aa8037250c1c4875100f21cf43aa88230f2e1d1c3fe854d166e206440888150e6e1f043d089f30efe006c31787fb08f6354c6a483ad07562f8c07983f912dd006e4a186e50dd6) (ReplayFast.packedGroup 6 0x1c8c0c183850f9e1f445108a2b05260ebc43784db12710ebe3918175070a1f3c5108e2307d22b0c437892f075e24ea149c72302ea0e143e78a21003621bc49a418391f623d444788ef03060a4a253c8ed120e006c25381750e460e143e787d1144228ac47f84d700de0acc17844d789ae240c26dc62b0335135e28682bd064a1b5c7bf81d909363cfc085891306db0db41168316894f0d141a3806f0dae0c9415e88ff062229640d08aa085271c8c0ba889b0fa227945158a0313fe250c0dc81cb01861cac3988e2d0d7e1fec4f685011501060e1a7834d05261e8c51f8a030372280c0e58bf08073006c1bb803900de23fc48389010ec6133466f834705661b0417d8e43091a307c2fd82f1120a3eb4481403980360ddc36b88ff112224043b18521099a0bec19280e317c600e454884c30aa209e40c1817c893f0eec2de4481868a211c38a847b8a76195c42544698b22212a21fcf1313fd102670c8384878307446054305946a0194046428b89f613bc2538868843304f404e8138841319f42c242039b72207a100c3bf1b11027e466897d11d9026e066807189fe080200dc01d013e006c0388d03127d01c600e809f131e26dc00d809b139605d403889d708123acc4848925051e0e043e787d31442203c39f876d0405026e00e809f131e26dc464801b094215745f183eb1342242402a848f1b7a27542fa8fa113a20efc2f782191b1223ac06280d107e2026c4eb8b391d9a03e40a4892500de07a439b833b057a17842c78ec482fb02345908e74813f08240be809f02d2006c2508a9b09a633ac1f18403078230aa0bec17d0412027c00d830509fe033400d83050403080465e417d8412027c145843f019a006c0be8071120e32f43db808882fb05f44e4443f938e01c44e9424f849e0e12210ca5d0eb90cb60668e5c8517007420480cd0b5e2ef43ae832d00dd082600e82090812027c2508be30516108421f86410bf627c4327443f8036340c4978219127110862508421177a01ba210c3430fc5082604f817d04110cb64f9832717010a2e323875882fb123c6fe40f3938a26646288900813f006c681809f01e623441bd817d126e00742048f8715720cb4493828b0a362fd415bc6671ac23a1c38a428b856600740ba840900362bc46948637194a108433582f11706288414582930f9e0adc1c244218e2614ec6e142b789aa0acc4958897126224ec2c8848f05e2370c75b87b90ac2150c36389f319e612a20bec0f3013e23442938af111320dec31b8ca50a9e383c337867902fa1622079c0f3056e330400e809f0812006c25088cd08420c9c6888c1511a5108646686f30dea3c1c5648d250a66233c26f843f13621c4a20fc6371e49107631b8c92856f027c00e840900360ada1b8c15306e10ade19f837b162a1bcc28d863719f600246498011002632ac21f885b076a33aa079c09f003a0fc407988cc813f027c15b893d0036340a1fdc6c10ba10e262a98716856f027c15b83c900360e221e4c3eb19d50ade00d8377056e0e2426882fb0d650e2603883059a0624da15bc01b1a0624bc49d82079b7a23ba101c2f113be0bd463c8fb4813f0adc04f88e9041227240ba898b1366231400d830512aa0acc1c486011706370c1788295051e0a3448c853d0a861efc49187350f8a2b4c5bd87ef067603e45d48a8d0406081c05f80c51c6a314c7328599139e0f142dd4389939205d42508c65133e015400d89d303e23b32182c2b7013e23a410489c902ea231c00e801b09422c7419283050c020f241b68b21090e0e246758ae707c60f0614383b190d61f3c1c04389891e05d400d89d307da07c40448ecd0f721efc510804713e61fbc3e7840f166e0e141dd856109510c1604f82b7041212844cf8c650a950ade04f89068413241c1f58be319d6152c4cf4165908216fa04fc165013e01c447180f387d62f8c6758388813f059415b801d003612840388149117601bc36b832501e62a6c2fa866b19d6285c26984030e261c54346855516422b6404f84df1ddd03ce19282bd0dae22ec00d8c6907da271c30081f101121ee43de87bf144227cc39c878116f61fbc3e78b370a761c4c38b86571642207c24389c507620a3c1c080f301ee27bc10440f3891e011c0798a4f081d0ade0b283eb17c633ac15b40398dae0af401c42b78aba006c00e830500361b5c15e82b71156267404487bf0fde2cdc29d80398e261c5c3378b2102fa00e215bc325057a1b5c00d84a11b7a015412888c3130e26bc119828f00c60db4590817d011e00e429d8dc3166e0adc40c87d70e6e1f041c080f705ea058406880ee8763247445d8a2486a332041fd416582ca2332182c06f02931b0424782b305e2370c75b87b90f7e11941d887c513e61fbc18083031ea605220cdcd9105e1059600d807112020fac5f1816519d623e418289050566143a038c72300e1059600e801b09420fac5f18ceb11f22414722881910221f5c39b87c113e62b4c17882f505520adc15982b503ea01bc0b280630466251a0b2c6d717c623e444888fb111e23d4247801b06da2c840be808f091200e4388816502c206dc4c48e35078105961c080f5050e02fc346868b05d617ec31081b11d46240a0a5ca330dc900e601c85151451052626d81490c1a066c2a688211c6a3432038c01b02ea28bc1c28695165d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c018807112ca10544ae850712ce17ec2e3859d0cc725a46de88f28c9f04145608e448a0f141c32789288a0f0b24011803100e2259420a895d0a0e221c4b1441589a21052283c0bf0a0d105630084148cbb2b8c169464f80e22594072896317c6257431ec0bf0c630efc2478d8900aa23ca038c0bf0c62039406f896300e22352318c9290aba18c40708a6a8c6324a405f863114c627fa318c0bf197a2352313c2fb1505186e09888f28c1b3d5c40687b51f1918262fd8be48843108427b4607857e2c022ecc2bd06461814110841b10c117462d08a48833313f435d8541091e0f445628b3706be0d740b9881910221cd43e089f3172a03440cc45c182d627f22decd73128116de10a80e501ba12e455488608b6723cc5f18a9b12ba16be6de89688b5b06c45f383da8b371af431186e28ae3121c34645538a82132a2a6c1bf0a970aac0f88c27059906be15987c70f820bbc18081e9035d152636a8b468a1f0ab452944ff844e0a6412c44fb86522cec1118f00871705bc1c544f7819a32f221ec01d05cb006c4e142dd87ca3b1a10ac8f3042a24a40d880bf05aa1ecc5bd8e2318e22572144c6f90dea1b3c61f40b7816a02dc3f34215805e06c417282dd01ba0b8c43081d903aa068410a890e847305ac144421592ce0374430819311e6038c46a80bf113e257c4ac876312ca05ac10a8239128213a44b582898a06017a11cc96511e608e4274896a847323540b5862b0a0608e436d831701fa04843b78771107621ec0a887db12d225b424c89b884732354281862b02d63ebc35c86d70dd225b443d871d08790856430819311e602fc45084ed096e08544a081111f5e1ae4368896b0c561ba443b883b02a22fdc4b4421589da23544b2816b11e6227c4af895909ee017c705896a80bf18ac36086e910fa1dcc3d0805f14320854144823889ef2a7427ac6370b8113be21484350ca913a637c86f50d9e34b2259c9431c5912062f78d8c8837036c20d446981ba2f9a1b6c6d71b8a042c1b644098c562d921edc967121e070c47943af868e213a0f0c1e1075d0f1e2f7828f038618ac32e43af83b20eda14bce471286247a08bc49b0932045a140c61f189e169c26c425f838e08420e5c46710ae198a039c0730396389a04fc01b007200d404f88fe83bf145c67d409f8d961bec3248af113d6342c2948cfb0cce35847438f36812b12cc75e4035920e00d403783af00720ddc159834705e228843e78a4b12021d8c04a82fb013e233204ac907006a01bc1a382b305e21b043dc87c506060c043df8b7b111e23ec01c823302d208bc07f825f0f52025407c409f81c608cc2668bc7078e2a52023c52b135900d636b8907075e00e41bb809f11de0bec3b1890102ea1c8c204843f068a02fc06588cd061a0ca420d883100ce00d448181c50d62211c38a88f90bce17d429d865708d2241201ac72302ea077c1ed8035008e2f74143864504b9027e36b8891075e00e41bb83cd013e2334711890307d223e40b4888f11ea00e41198ceb120a367c1f28d7d0b22120414081f503e60a5a04fc32304660464071887f013e106a1e6c2bd0646077409783cd0a1a03747a28a6d14bd0f3615e83cd025d13963e987eb07f9129e660843e88370ca41628b688833146476043bd817e10fa1c2c63d1f950d461a382b302ea1c8c5f54341868a0d1c03786d706460af45f38c591e890a5e0b4886b0eb61f3c07a80f90702030402887a5052d0a061e1804b06a107f6391834717de28b444e414d87ae0d0208dcae9147e28da01cc039119a0e1408d890682831b2c19382bd1bd21bd420d851706de155420c871282371b2c0b4801b11fe388c47c83e919d624141f284e90eb61f3c41480f501f202fc06480c100a20504266890103fa129c4818d9f0b2235f424081f503e60e044c482870a86212c265865710321a340a68471023615aa0fec01b11fe133448081691c4623e41f284e90eb603d406588ef01f2014406080c90d96179c2fd86ad1afa240c0fe81f503e616440378989090234dc07f85430e9e1efa0a0ce2311f21b2c3578a910502179c4818bb31afa16442ae81f503e626240a085430aaa338442543858072233447681690df6006c47f8e2311f20fa4675890507ca13a43ad87cf105220dc43880f501f201441c284cd12021c8c44e84e514ad0e1606080bf003623fc71188f902d2223c47a86af1522179c4818d7d0c5616440fa81f30ed616dc1dd83bd0e621cac4c484c310b20d3c27683850dd21af42a444e9901e21ac26584e58a76211a26dc4a70d5d135e06582ab17a632f2253cf0d0d961bec32082931a1634d223dc0cb087d0e161f284cb10962064331814d0d7a046c37442ff8e2a11ec38b42cf903220543e0878105e61a642eb419b870a1f3c3e88a211456066a157c52b0a323c920c1c7f50d7e38b2039c2af030500e608c801b00721b2c16784a71236224c488890b0a5a26a415586f100de18841a384d7123e21bc75687b90f7e02fc06780c313ca1f145698b7b140606f439587a709b624740ba8b831f3a03e404a829709aa01cc12f872905fd136e66f8b5b07762db226bc6df0c0d129e01c83af0a5a26a403783470526129c5008902894f006c36582cf11dd0ebe00d88fe859f33bc29688fe85271b2c66e4183859e030c2d6403991da00e4253890702ea) (ReplayFast.packedGroup 6 0xc0c59a80ff0202325a283c5f50cd619ca274c71d1cd62c6a26dc62b0ec9111656987751d561112239c7bd1f7e1efa222c497092a35dc7088af8884b0cdc56443eb8da63a0c38a43db8da619c21e4c4370026002400883b3076e12ea11fc62d047e11142df426f80aa1e3a0ecc01d017e032c0ec8e15041e09bc19b8321119e0a16212806e84df1b7c13786f30dea23f42d1860f0bc909be36f86a10d9a1f2447e8a8e841f0ce42968a8b0df207fe35086cf0d9a130445b800907bd076601188e5067214b454586f90d421b3c36688b71e7906560ff819483333c2c34886991739051e1dd83f8808f0f9423940318b2207c42d94023804623cc137892900c6257402a81d90062258c1f481991b7a25b44b485f51692307c4b28541028e250410785ad008d083e60f89650bea17645f388d51c3a05ac34f80f91d661cfc4b5882d0509011e47980551b7a25a45a4814712820af44b388a112be2564487828b11aa083c286832512d6387450f871d0d3e1a942d2803307a213041a28046851715042f7805502d6379c07c82910eb61d84510880f0e722774263820d06be1a5c24b876b01dd051e6b98b2d0e3a1efc4b58b7b041e05ac07c403183b2259c479806312ba01540a3896500620a2c1ed85f5042225a20a3c8f300c625740a385ae842316441df85ef12962d820a3c26f12520fac479806312ba07644b383bf0bde0154011889f12be25642fa83c9169225b42478631019a034406288d5041e25ac26d89410b5a0af419282eb1c3a163c2dd8ec5106e1cdc3c9880f01f208341088b37028e026407744db8d76123c159835b165a3adc6e187b90b2616542a389f313da141425441d991e6018c2fd86af03b225a47d084cd12ca0fa40cc85f9153225b44b5871d0b7909be16482fb04dd12e638e8e6688f3150c394442f80a205cc07c44258a1e0f164ad8b2c85bb032c65e42858e3a295a137c26f050a2572154c54301fe132c5388752850b32fc331426f997e25a4479860103b106664ae88f307d236f413740bd8bf6136a04bc63f012d018e4af89590c021abc0ec84cf09a225a44b18965091e0a1416e8031103227cc51587370f8213dc63c88d51c0a24a405e896b09fa2e5474a8c8b01a225b4154836d19d62504201832500c63b8c1a2862119320bc205ec20f169219942018b4a80e31c740cc40318942157401883ef09a636f47dc403192ba18040ec89690062259c5d38071125100c64ae860105ba27cc2478c7d11aa07644b4855d0942008c450889f12be256430d828512522064407803106761cdc3e0882901a203143038c7905520bac110886106da25044b0810b017a083c7e084ed02ba12a41e2842505e60bd46d483451a423cfc4b64425818a03440f580ef1c6a150c3ff84790ad50db61598d37085d0aa64af895905520af417882f312820d64077428b8aba128431e40b98bde2e9456989f3084a02e4062828a85bb07644b48811050b303c59b83e30a820c544b641d983b2141a107c8d5050a2c2427441d9841e12e449481f10d5e008c44f895f12b2133c268896312ca123c2db809b11aa184c4b58e9509fa25b430c87b90f7e1f044f98a2b0fde2e542548c8b166e03441dd853b0a7a1c4c42682dd12ce361c48785f30b2e1b044a082bd064a0bac7ad81d906d9165e51586e90eea18bc2cb45f38d2a0ad42f986e88c330bcc17a82a905660d144a08717064a3b7475f83128c272c2467745b78b9a16dc4b586cb1a621b3c69685fd88fa37ca2dbc6b90d3e123c74a896d0daa1b5c5798941176a0acc4b38fad05e5083e0f886af0b6e1b3436986d90c2618644b5896d12821a241ad8e69050e1ef43dd8739110a083c4ae84d116362592107c5ed041d16de25c89290d5e16dc31b86f30de20cfc28384cf09a239fa2dbc96b0d5e10d46de895d099e13444b189651d2a0adc4b645b38ef21f0417944b98972141e6de895c89731abc26784d114d50b7632b866b103e25a20becb2102fa1c5c0ac8312814b029403f84871cd903661ad89708047008c4ae86010d5e008c4ae84cf09a20364535892881b3008c4ae84cf12c6123c26889650c0202fc45082dd12ce12e44b485b30a8225b435888f305c60b840f88f8f0a0e25ac5ca84211006203440388d514421cdc43b80d905e603d45e486950ad230f22d9c48f166e376c408816b13e62e544b5828516bd12e616e8967004625742678963091e13444b28601017e2a1c2ce82e30b8e17f4200896b00ea2e544b688030a821c7435d8cd685bb008c4ae84cf12c6123c2688965017e257c4ac803110062034510880f10861cdc59b84c901ee15042a1896d11e608541f1826f99d625a210ac1f10112207c179826f1b0100c62478c7d172a27dc4b584ed050a13a2011c03112ca0b744b385b3042a008c05f8a91097216dc554892910c2036c797843e8c7b0fbc26986ae8b6700c416e896707de134c54840718bf601c216ec03112ca0fbc05f82dd12520fa4318896301c6235465e875b14f623cc01180dd10c200c44b28dbd12d217d454d83150b4a1ac425b896d0bba0b8427485410cae3a4c4b5450789da13f458a896a882b0f943d5880f0aa50b7605f88f305ba25a42fa8071859237c2018c07112c600c431e896680e313342d940318bf600c466f8962806323cc25083eb07de067c2d74023805e)) (q (ReplayFast.packedGroup 6 0xb847d785490a9e0822091c161057a017c4b4801d13aa1b5c35588c30b7e0c9428684c1062e0694085803281fb058415e805f12d200744ea86d70d56187407e89c70ec6133472184bd134a12ec5f180dd05c20f7c2148fae81fb27340e0862b00be25a40b082bd003a275436b86ab0c3a163c39186eb10fa21dc3eb87731076083c1a2831106320c9407e88e7131a05bc091838b017e08d424f84c0841f017c5258968838324840b0832300be25a400e89d50dae0af4355861d06220d141078a4b0382271c0b48250841f017c4b4801d13aa058436b82bd0d561874191831106de0d1446187cf0fa2288451582f10d2a2cac37487230c42271c2668e23167a12ec13c82588383058419185f300be25a400e89d50dae0af4355861d06220d145258381138e0a1c2668e23097a269425d82e3174505c60b082bd00be25a400e89d50dae1aac4e988c309da05c44e681c1138e133466f8e430a3a144404f85e711ce3c440b485a707d63d141a2820f12422f9c7118f7c841f070c315828f056228520e0c9d309da05c44e68161057a017c4b4801d13aa1b5c35588c30aba1c8c0e081a50a1a239c0b7820f017e027c65e873f0fa6022c52583411241083e02f8969003a27540b08be71242027c315828f1501070615e86d70d5616a421a86171d1105c60b082bd00be25a400e89d50dae1aac46183cd0b4224847a28171138e1c8c54884cf013e26740ba819d851e062e02a8bdc82e313342f2416192a606744e986c100be25a40c5801d13aa0d1c15988c3013e05844908171138e133417887b90f7e1f145bd83010426388c4ce805501f203dc0ae8169017e36cc33d88e71e2216b429086670c720a020b8c05f12d2254c0ce835113a5058602f8969003a275404f8953051e058465089c682c3017c4b4801d13aa027c1478953033a274c360818b068e0acc4d789871182337c5f185e7133a01541788b830f721ef43df8e4102c205c43e2873916f607ac0f787350606070407b80b10e4d06760c5805f12d200744ea8953033a248404f828f041e271c5fd822f11cd083e0ce892100be25a400e89d5013e0a3c6508952833b017c4b4801d13aa1b2c0c5833d0dea1bcc78485170c61062e02f85bd12d1017e17c805e82e7198442c853f0a8a11d43f985010ae605cc3aa408780fe021c0c5413b857a22ca01ec3e7007a1f840f78e3080bf017c18d89530666274c360832f12420cc4473813b138e2a0c4e6862b1d1a176209dc905135e261c460813b0c25064e38e8d728277140c0b586c1056618ac0e186e910e221f451081930e6e0bcc69b823918f236c410b405f8c26017c4e385d900be271c5f1899d043a248409d89d30c560efc24786b10bce24140e180551a82362414380cd0bb6239a09dc05f138e2f8c4ce86df0276239c0668b9b101a1cdc638890480bf017c4e9821d12421ac43598601120a070c4ce855d0b5626bc4c384d3033a275414588e701c6083a0cecb151e1209c4544405f843a248402f8345118618bc13389d506ce0da43588b0b12a6023c15985e70c5626bc4c388c31182301c482815d1676070c47385030dd20ac40ce875d1b61099e38e83d0843b17cc4df85b30c7a274c284805f0c5e08cc1a289af130e230c30c834913aa2dac247832d15aa200c403895314421f0c4078877056639a459b8a5b06021ba42a385950b26099c10e86290e6518f62f989bf0b6618f430cc619138d18f63ca8353169a1bcc28986318c7e3c421a9c6cf0d9a3c421a4c36914a20d2209dc9d300be06141a98527074e2d3437c82750d9e1b3436583751e22055c22d813a8be729fc2db8c830be60bb2317c6c10d76254c1b389d48c272a0c4e645b38b66239a02fc8c30c26017c4df83a111860e7c14e8b3b0c37239c30cc55d19ca298427b439d853a0e7a02fc3a1118629fc02f82ed05d23e542db86a9057e248401984bf0c32133c4ce815d0c361e445bd839c8c37273477889048c330a1c1cf439d920a267402a80f8842f0304077419d90e2064c3e18a2115661d3406087270e561cd41ab80ff0605064e2ca81eb042e067202fc90514fe017c4d789871186230405f80e501c6216c4738193057e2b3464182e7139a24840d0831112a60e744e982390c27184c4e3439d969a1bcc78382718a2e045631b8f1080bf0e84461839f00be239c0bd8b0680bf04641cf811512a6017c4e986cd0d9e3c440c886a305ce0ba4461861306b60acc4e3827114fe3a844df4271805e03a42948b9e80bf1a8c17382e9005e02fc4618905160e05740d889af130e23040bd817f11ce271c2818421137e29fc7ca85b710b62734490819300bd045635182e905ce1b6408a800f016a0c3c1cf824104e208b208ac6db0d460b9c174802f1186216c0d0830f022a049c0848b070739045632f81148c270e7c1d0829d14a117ce072885a8473070c11c45e59e6212f425f851107ad17663b189be8b7f038c2dec01b137d16de0ed81d510b516ce6378c831ade33fc42d436180ce0d822d7c32909f604ea2d6c6d50da63c42236c5ff08d910265158ad3038610222d1c16b14990ac65698a2b16e9065606182b080f3139c4f0401781a60aac401880d1442203c3da873710de0bcc60782d101ee03d40a2826b1c92005c049874300f20f943c381948b2f0ab43628a5a89b7136c7b7456b8d8a) (ReplayFast.packedGroup 6 0xfc006800300161804711847d10ca1a3c207828705420f3c44a88bf0136024442a837b118d06760068003001621840ce88ab1c46006c43241e183c2028e54d80a3009107ee022803f1ef1028e02280a3034b069445541e189a20706455819d833a06de02481a59b7a22420cec04519d5062e15e831b114d05f65a683330d9e1be4323843682e3195c38c416d8a3214ac21b414180aa317a096c0cf1b91049e62888be82431b5c38a871702422d5c188830f058a098a090c00f0586098c189411585363b22075c2830ce901260248904809b04fc07585ae80930454024893b009a271c5f1899d13fe01545324115809224ec06989bf009a271c266811515223c6a08ac0491276034c4df804d138e1d8c17d80491276034c4df80bf009a271c06588e70a42133425e848d030a161c29d82ab059a2b042634103866e358a075c0eb018e02d4084812d01da1eb401787990745031e09384fa81030e9c1d0829f15a9014e36883210de90136024893b018e24140e3805312a60ab402688e7059a017e3d98b7b05b90136026896900be274c19c814106a6045437a405f80be26fc024893b00a6254c15680c7120a071c4d786c109fa0b343d587b313d228845bd8a3d10ee1ba431486231566034c69b82cb0755017e02f8e231339017e0298953009224ec0638905038e0ab416680550f662dec3d58a21120a012449d89af130e040a029c0491276031c48281c7009a25a4029831f00be26746cf808102420e8c143805504be0dfc3c54121809a25a41a288c300a602045c289d5120a017c4ce80c7009224ec62889bf1352274c38e8fb28103241402f899d009224ec06381c702ba015407c837f0eb9016618f805903022cec56a839c80b30e8402c83a680bf01344b48053063e230c0908ad501020a7402f86d91dca19a411582c303f5017e02689691186014c0908ad5063e020414e83a3009224ec300805f055605b4347868908fa09f4788810f061d05b64e98053018e16ac0268969118605b432a8f11021e13ea0b6c04d12d20a74063804912763bdc325866f124212e44ea41418c8e3a6a040c04d12d2230c029812115aa0c7c0248b3b1146365c0a0822d001e001c0408e2301d90506026896900a6230c0908ad51676365c4908b8513aa228c024893b018e24140e3861508de388c4e989bf0e3a1aec3158ad68243230c03f82a50302121c5c286011cd901661528ad480a7239c02c80531339016671188e70092016449d405f8da2017c3ce41158de6146c08a40fd967613ec111812904b1031e024893b018e38144df40c7818e239c4e6804d12d2157407e87ab0f6628845bd8721009224ec4d78987133a241402a810382c60aac63c80f705e6033c06180ee81fb012449d85fb05560b340d8890514aa248432282a1066a29a477d407380e612ca07dc52d0c822e4a063c9cd00a62674024893b0556282439089be80a7014c48240598c1a26fa029c04912760aac02a816b019601245ea893a809b012449d801d13aa0164473816f01fa26fc711899d120a01344e680bd13a61c8c281805501963f5c07d404d81fa26fc4828e23133a0164473816f009224ec4d789871b3e071c50187b113d21ce43e9804d018e014c490828f04be082c1c0834f16fd014e024893b0aba007407e89bf120a071c02c88e71c46267450189e90fa6014c44e814113a5014e024893b038e280c4f488770fa626bc4c388c1069e0d341a389531ece274c3918e4709f221e40b68a9e809b012449d855d003a03f44df8905038e0164473816f1c46267450189e910ee1f4c6cf89af130e230402689210282274c3918503049e391c27c887902da373c1a68a9e809b071c50189e90fa61ec4505879f0e721ecc3b8816f051e08fc6b5825f04160e04029804d04d60d3c0778a9f09e6040c090414193aa1b2c3248af11a1614a40a0416180aa293207ec61b00b316f4024893b120a388c4ce805912a60ab41bb805501fa0b343138f1a81fb05d46f187b280b3157400e89d50b7a2414024893b1352274c3918377135e261c46080591242022c3e889e51456295458f86950965016636b88c304660c34194841b00b2216c070841901fa050615b8f1081fb038419486d70a56192c1ec813f11021174055817c80cf15742aa405f8a3614bc08a86f280b3248419488c300ce0194035805916422002024c05f12d216f402f8969003a27540b0814101fa062c4908171139a274c02f8969003a27544d78987118200d40e1828f00921c8c4e38cdf1c46179c4ce80551bce2c941e3837d0f120f0c7208a2103de15b40db404980be25a400e89d502e200d407e818b1242274c4e6848d130e230402489c719be179c5f18409133a1e2c778418b893612640b0805f12d200744ea86d7057a230c19185b70a1a2f9c7d782251e8901260ba889b17ba1f3c02a804f0092288440789df007a13220b8c161118603f424d81e10a1a239c02f8969003a275436b83cd1242274c0b8819d138e05bc1f68035004a0a3c0c5899c833b017c4b4801d13aa2e3c04f899d02d206720b8c7231526271a07ec9d302c2017c4b4801d13aa1b5c15e88c30d5605c407e83cd0b42276449084d9133a133404f89c7024705d402a828f17bd03f60b082bd00be25a400e89d50dae1aac30e80fd0246239c28189c70ec6133466f84bd01ba))) (q (q (ReplayFast.packedGroup 6 0xc27f442d800613ea019c00300650c160018304879b000c1e6435580060d52213c00309b110160018bc887e3000c21643bd80061c921dcc0031e890ede0018c12876b000c60343b3800639ba1a0c00306810ea60018b3a86d3000c5d04353800623da16dc0030f590b6600183b285a7000c21842c7800610ca14cc003076d044600181108497000c14c41d98006109a0cec003114505b60018ad88293000c590412d80062c2a093c0031709039e0018b3c8147000c583408d80062b7a041c00315a901ce001808c809307ec0d285c6808b0ce42968b0f1a5e1be2021c0030092006c4328863008a217c021801d106a1b2c1bb8427086210cc5fa82fb13521d8c25340458006007441a809f07720edc02488631bea1b2c00d8865086629e43f28045115e08bc1478eb31049012600d8865003a1b7c41a80350092133c041881a8093000c1db801b10ca0074039885f0dbe109c1d984311cf212fc05f8d6910aa14dc0b48aa30091020e00183b9076a36f403a40738006006c4328083099a00540ba807309da0ef439240738006006c4328083099a005439184cf10361b7c00e8835006a0ee43fc87cd07520ecc05189e5145601cc59586eb10923b2c16640a380aa05d43ae80f88107000c00d886505920edc21383b3086210cc25f83c9017e039c2768521002a1c8c0ba8f05088501ce72381951bf22cac37386eb059a04b435f81bd1dad01260018049106a109c2188433195a01ca03dc327107901ce0018a7c809301240018861003621941db80730036219407382d90ec5012600186a3106a01ec0248e7714a2020c07382d905b6301a041c003076e01ca03dc003076e1f9407680e700e7148426683548093157443280ed01d20b6416d818507e20e8443183450291011600186cb076e0ee40228b4d10c2006c43287251bea0b6c58a404580060edc1dc82c71be9010e0018433017e032c47e8724806f1aec039400d8cde0da438c400b8a12035400582d30f6627a451e887715ca1ba2005c6950d3629ba001c00b0006003403d80371c46206a01bc00d0016000c4188045024e00340058003003a218401b886300f620c4022804300aa36f42068049073a0be442f81d9054d00de005800d000601ec41880a3002a00dc04180450086067437d85410e3a15646de8d7306a601bc21b85c110aa05b47a5419d801600340018831008a049e41a8dbd053d021618d806e80f70034005800300f602140418ab7003621840518015024e0be4702885e824f0034001800b024e2edc40d4127801a002c001883101460fbc0938dbd09a61012051c085010601ec00680030016028c26684d1156e206c00d848f024e2184418819d00aa21241df8c511b12217c05f80cd10aa2eac198818503ca0ba42ed83a1057a092c4da41c19b7a0a02024c8bf03820122075c5cd01d502962e680a483b30764024444d8a0e0122215c5df0091106e2e68c6888331734646407580ea0122207ca99009110362fc8048848b0914024440996920122202cbf700910fb660f804887cf201402443d98b9a12b21e7cc4500910f1e70e804887573e84024419f833e01221ceccbf00910e2e2e68d9e870f3d0402443819dc601221bfcc0300910df63ab804886f72584024436f880a01221a9ce5f00910d465d38048869317346f9434195ce012218ac31500910c665828048858b2d1402442b79c2a0122158caef00910a7e6758048843f173410f429b95860122145cd8b00910a0e5c5804885032a6c024427198560122128cab50091093e3368048847f199402442398b4a012211ac5f7009108ae2f18048843b178402442178bba0122109c66b0091083e2e68a1c841317342d441fb8b3a01220f0c5cd07d906de2e68674834b17c402440638bea012201fca87009100de006800300160694448803703c2018c0db4037801a06940058003099a219400d88a1091e00fc455803708b6115c02a819d117e0efc62888991b1202fc0668855030a0cc409f4127801a002c00188650036228417c8891113206740934063834a00fc03188aa807f069401b844d08a6011401f84d10819069601b844d08a6011401f81a51156180420741c1808a010c79c41a580f602140418037001a000c0058015085610a402280430c8e192c44888c71b7a08b44618ceb0bea232c2f0801d0e3a0f446b9869f0d4e22841a28dd1162106761f780451b7a067c461417d86ce1b5c38a406395a2226402a8085010601ec0068003001636f44618ab5117e314455b82a7017e032c33d818510a900de2158045007e22944588037001a000c005819d0bce22440d288ab08fa07ec20784cf09a211441e78865002a22fc00d8063041204c4465889900e205f446341b790c2007446541a58bce011402185ed0bde230c6eb88be833b06740d281c1036e22aa0d2c07b010a020c0d28ab7033a232c00e88a1112210ac02280431c2a17d42f08cbf11561a7c35286a70b3a0be402a88bf1132083c347844b08920e1c260420f85f222644488085001a000c005828705420e4c1cb825f112a08b4188878b128a279428741a5833a232c00e88a111220114021803f034a230c2fa85e10b3a32fc45f82f91132314467688ab077611f420741a5833a17340d281c1885618042fe419d801a000c00581e1002a06740e0820991220114675804903e2) (ReplayFast.packedGroup 6 0x246c7118914822f2a4448f40d7856e0fa201cca911baa17ec2948517096a2d0c754402b9e0e1bd431f8f2680530d6c1224015849627140bd8039120200ac00a8063056e1ac449b899900aa0a9c17d80cb0542238c01483a9049e3a02014c03902f6018c15b83e90812005449b89991202015412589c5054e032c47182af005608cc35882fb1af20a8406b8d97027e04e4014827902ae045c26040d78496271448080bf002a24dc0e382d50f662dec06b41af86b606ba06bc0bf02f600e448082b701ad092e015817b00720df41f4802b02f6191414181d703f60694145417b82f600e4390837882f724044e2817b133200547dd89368433386c426417b9c4600e20bbc0e5198d048618e824b04a503ce18e808102f60ea416d8363073d03562c881c70bda281a01cc9bb002a00e449b815d02ed00e601c802b046603544dd801b12ca35e41508901002a018c49b83a304e6034c1a289c515ba21ba01cc02b046603544dd801b12ca35e415088e3120200e436f8015126e034c0798121129e086402c8c2f07460d140148c39181a1ee407589e50d1211d47aa4121802a24dc155890103e22bdc51b40d581aa0482079c6010bf603ca06ac0d5137509ce150864503f6094418c868f080e384a06ac0391f1a035428489f884d71b54195421980560cd407e842d0c9618e4795408d8432023409c402b8056048600a8936816f3bd405b8120848f0cc4405414584e638fa05bc3a9024d00ae48e802b016d00f606a850917e500ae01585fb0b560aac4d388b9120206fc60b87ab0f661ec45108b7b147a1ce401e89bb01a6091c1f7848f087605146478cc3009e09ac0f5877a848f034c60b87b316f6035e6388998807b2404390899900aa2d840fd83e918b60872015c2ab0072271452987b10e72282c4808f6f00c600ac15b89990bde120402a83e90b1e174c0f4821c80572714155803914a61ec450589011ede1ecc5bd87ab101e288416489bb0056034c155897f117205142478c0f087e10ec06b8093007909060d281fb085502de43782ab123a1ee44f28a551201021e10987148053238c0418065061a060418f813f0866353457d8984802b00544e283e11376006c6ec8964802b0f844dd801b12ca2404256803904821aec26982f909b22474641845d002a2d4c17382ed051200a46c782a1010e385a00ac3e11376006c4b282f9120212b401c82410d76134c26c891d03b60a241748c83002a02d422e86fb1b1e0a84043839f02a601cc0558375016e03ac618868b1e4a091c36d831688bb0be4641811918de3d6422e44d987c226ec00d8965120212b401c82410d760be47b788371442136428488e300b23e6403744d989b600e2269c4d300710906256890107c226ec00d89650072272c258824109a70cc419788e3123a142426d424180720f844dd801b12ca272c2588901095a0be409d806f04820d14259c2b3091e2de2120c039073e07c414380910542247209dc2f91e3e0d9c09d86d7048112c617c86b90d8201bc18d8f1f06ce04ec120c39f0e2a06841208b56895b0f844dd801b12ca129e17c839c883714246c243e187c22404711841a87c30f84140441f847229b421b43e1899e018c1f4839d05f2259400e831513950de620d890085130afc1608014807327241448965003a272c01c801b017a26ea01cc28912ca00744e48191007224dc759891d138a006c4dd8379064e01bc1448965003a00e449b89c9067e330448083e110ce12c4256433f867e39c2144c039126e0be435982890c0200e453389368513134c1448039126e272419984f50c210a2601c893713920ccc144438984261c4a1bcc9c913962c543798f070a2e107a195c12d071201ca15cc2b90ad50b1619b8649193633643794285825a1c5a01cc0391376006c4e48039050a272c0c8837913750a164dd828512ca271445c89a71202123c0698ae1002e279c4fb806f09da014a144c6f90dea1b3c36686471e490a164b2828500de0c847c7428593760d6c6814039939200e400e8965058a1844144891d050a1c844cc8cdd0d3e1b3c79283d70c9a3a6c2e188e306560692142c01d12ca2714162861105122474029828485130cdc1448839170e1bd400a865310a10b1636684a7058a3782253c2b7096627142538900896718ec2cf8b28894f1b3400e89651c060d6c76c832100dd0b164cc801d12ca1b34081891d161e238c065832b1202015416289c50c7609440d284b506310b160e682d50f621ce42f7820d03d2018c162432b819624040df824900aa366201cc9c913960644195806f0072312447180cb1c4612cc4b284a7013d12ce19b81030c222c52253ccc10966266402a8bc48073272c4e4832b00de2474253896500720a3c711899904de12ce05e89c4895b0adc4cc44a792ea238c065849f055a02f44e28a530f56210c4808f370cae207c158449f868a25c2195c9cb13520cac24f83670642048224fc49f12c90cae1958f3b162a18fc308449f9396027c4d488e301963d9c71180bd123a26644e2828f049201542f787b10e72097a23ac96505f224dc570890088bb0be44718bab17760afc6a6405180a22f2a076c1f1191d001e003800f05f203b221bc00f044a0c347d7404d8a821702001c0030099031e00180c68103000c04040598006016207ec00301f910ce00185ae8863)) (q (ReplayFast.packedGroup 6 0x11143dc875d0f160bc407c825f01321442222cad318f61112277c2ab155a174a124c39d09de0d1401d8015138623fc1ad894d00b22384065824912360a8440b424983e20aac57b824889df23fc5db803b132e2a0c4de81c7093f13d461c403b807618044cb88ff126a0f8617c83cf9b7a0e72177c1f10566050455582ee802b0f3c00a803b94ce24d200ac3cf11fe127c1b3812d129a0a9400a86570426092c4de8a83071a0f845af899709de121c01d891a802b127c09682a5079e1a34243801519fa1aba24fc8ff079e127c36b86d50da61b2c4a687830a4e3bdc15084ef1235149e24f86d30daa1e0c34f88ff0cae084c12583e1137a2ed44cb449f855623fc00a8e77010e1c5432b824b137a135c24f88e10f720ea44f28d97182e246a277c2ad13821b0400a8b730f561ec44f48a21101e282c43b849f137a18ac7b786e90dca11342b089da893f0bcc0f481f104810f866de88fe879f18044cb88ff071f36f403140758daa019a00ac38f0daa1b4c3c1837900ea127c1f0891b05420f3c34581870e161c3400a86ad0749127e03a838f0daa1b4c3c1837911fe1abc3438273193a084a03ac38f11fe1b5436987830dae253434f862107ae190c48d89bd07c21ac435782f9047e0acc49a8a0d00e90e3e73b852f071e0df41eb891b07c2149a1c7ce770a5e1c5c38984ef025a19e41c7818707b6127c470452f8a621c5c1c4812d054a105c297868e8a630f2c0518073082e1a2c34782130a5f180464e88fe8a4f39dc1198621071e13bc1e580a300e6105c34686570426199c3c18643137a289c47f44ef8e2e3584389812d0f0619e40c3845709090e3e1c784ef06fa2a441c488ff09e709cc64e438f8d960e3c21286470c6e246c3c183e108ce0df472686b087c30f844e086cb071e19dc32386370e260df43c143e18bf626f4300899711fe018c7b7883710863e4a1c7c6cb0de62bc419584670f06199c6b0871507c20e3c345449f890a119c4e084ed0c420a846ca8935019611d44a6831d093e0e8a23ac6c114810f6e0c2847509090f3e09683db00e60f2c27983cf1cc20f5a279c12d07b601cc1e58ee906f239843c143cf825a0f6c03983cb05420f3c1d2868f0d5a00521edc2a10cde00341be83d70d160de41ed878287af192c31c8782879f0a840bf80730cde00341be83fd18521a2c3258782865309ec03942a9863a02041cf8187010508fe13983e8811b0c3419482bd1ad202343c2822110c9023636d810f011900160fd823f175e2d0c31a86d90c3e0dec00281a1006509be0c3817f0551087e0df821f13860f3c06989a10c021abc3a28272843f06fc25080391c4627444d08055043e0a3c137895710a638a4475421f9c46268402a8191037e25b410f8b0f0512168c47543cf832201541f789c318a227446cd83ce843f366c14041a5866231ba036c06d11b204f20bcc6cb1699024e04981788307064400e80231bb2064400e802303060cdc7c7418387ae1b3436784eb09e61904365869f043e00fc0d285c308a2112437c83970d1d01de03b8182857301dc15c417380ee05ca01bc077006d01c603b8070802f01dc00b444580ee111210ac07704290db603b836c817301dc05c441180ee1042292c07713d9111e03b84468a4701dc48b452180ee360228fc0771265147603b8e1081df01dc077451580ee35da289c0770f950d5e03b835682f301dc0bc451180ee3482283c077153d13fe03b87d889f701dc39a41e380ee279a007c0770e590016002800f03c513e6159835b03e232ca27acaab02810f5e36786cd0b56324c1eb84f50d9e1b3434f85c90b8a1be42ff84511ed513d634f86ef152d13ce0c8801d00450f5e36686cf0b56324c1eb869f1bb913ae0098f228007000c6cb80650105136600d802289a7006c487424587f2061c00a422984e62f620c4c2891521044e36a849908ca120c21384bd048a13ac00782bf01c60b840a78113031201cc11488b2894f0de41ba8480848b120c055848080ef091403b417b87da1a3a03bc17b00ee26dc11ac06307d20c5203bc07712620074253895e82f7134c4af82350d5e133c0bd44d380ee24c411a8a66855301cc051824f0d1905ce38e817282bf057c15441418bda05020a6c429029900e605e8038816f0d9c05b418f8aba063a268c55d0a6d13362ae8532896b157429840f18aba03c20c6c55d031912b62ae85568913157429a40158b160052242c5890029120e2c380148903161400a447f8b1a00520c3c187002905fe0bf801488eb145400a44678a260052232c5110029118e2c0801488c315ec00a445d8af2005221dc57f002910ae2c18014882f122400a43fd8afa00521fcc48500290fb6241801487c315dc00a43cb8aa200521bec54f00290de623f801486eb147400a43638a4a0052195c52300290b56290801485a3149c00a42cf8aea0052157c51f00290a262668014830b061400a4127824e3bd41d4427987da005203bc8fb00ee264c02a82ab12e6105c456846508c611842658819102a1cdc3e0877f01ee0bcc1fc83fd01a6030c06781eb0bde1f7c1e5407791f609142328463056e268c0698077155e005440c8b8f0f6a2b844d5407781a60aac47d80770ac6206416887370f823922139c4d10029092e5228cd5103d091647d81f108ca119c23182cf099505ee00d89a282af) (ReplayFast.packedGroup 6 0x50c0c88cef127e255c1568309140505263ce81438a363d7a09ac3ed1811006615786f0802b00544e08191003100564e18015129a1b5c00cc005126a270c1258cf11c0500564e186c1000a24d41568591038e22d44bd801512c6394c50286210c52188c50787ab0f6227a43e1884314161f4c43b8019050e0a5414681350e462ba40a184f10a0d04d62f58591000a24d445a8135132e3aac64381ed0a2904d6300817a8033001449a85eb0b22071c50287b1141616ec39c86c1141e394c3118629116a082c12f81ed00321452087c51b19dd029611f8273033d02061a383af144632d2002c0a5026a258c08789c3000a020448d897b013e17ec35784f3051e07c40ba8867129a0d0c4e0872301162f743e78a21101e0bcc17a89df069a1482087c2c9021d04ee0418310826b0b2401d412f878603ba02bc31b016d00160018963003a020448d88ff014a26f4097899700aa015c3c58ad31ede27040c885eb051e2dc44a68327000a1bca097c00312c623fc4de80a50bd6020448d828f038625ec30086af04e62d8c0ba87891bca2884407884313be0852052c00312c600744e188ff0102246c0318281062a0f8c11f80a5068a0d1c04386d7129902960ba828f0761023619883b6810302343108081129a000c4b1801d138602ec4e088ff05660d1c052835100c60a04109829f137a1a1c1f1823f080611c44cb8a4b0bde015427240a591fe000c4b18b6f14421f3c52584f3025e1aba046c2c9014a0232079c17f030e0b6c096839e814b03cc052801d138602ec4e0872311fe04bc357823f09e60c52097c601193a018a079c2c901e6270c087c01d011903ce164808d010225341a382b3014a02ec4e086c111fe1b94438887d14421f5c5b7838300c6084c13040bb867a2a2204ec25d04aa02740a98328814b029432489c0814b19141eb8081129a23fc15989bd0006258c00e834713861b54052837d07121c4c5b78657040502960018963068e1b043918175029502061648081011b00ec4b14081821e1b5c04083230e2e052404680a5137a02d62fd8a68814b0c8c15e808d05d6306c470813b12c623fc04086d70e2e0d143898657116a25ec1c48ac9103e270442687d70a3e22744cb84f3162d02360ee89bd03aa076c43280810dae1c5c0a487130cae0c8c09d896311fe0af445a897b07123584104881f0d56213428f849d132e1e0c30082a281030af419180a50fce023404086d701760df4591878318620522040c081025d023604080b501e604d4046818c826b020405280b5025e02ec07986d7164605b436f84df189612d205ac32305fa08cc4e080b509be0fd2079c0a5010203cc4b1853b057a0c8c391812f0dae02ec18b8b23044a0d140a4813511c222740b785030fa21f54515882f0dd615bc310847101ce1a2a09acd69186504be087896281e7258c15e832302b60c4c36b810e8103029415e8323031604bc07983130db604d42568155010104d60528323025e03cc1878223026a051e0bf818700e504d6191808185f20202097c9c1016a137c63540f3814a062c4e1815b05b60d1429d83230d760be404082a901e6057438e8e7311c102962738159014a12b4087896305b60be4154410f803a270a05ac32313821b4405a40bb8e220c8c36b82bd0626029619186d709ce0af421b8159014a0524388830b07ae039c34580a104b102d64e086f31e0e18fc3c140a586461b5c15e871706220c4c11380a5016a088479f8864816b1c5c13180b501760bac355820f010d0296136812f016a098a04cc19107e50016310864902a2246a001c03b11fe0aac00181f115ee092447f800300760aac00a80990d5a001416681b1037e071c48d89bd070a2f9432284070691001612480990d5a001400188ff0076005405281b1037e071c48d89bd05420e147098be50c8a2bfc3448449036e01fc07840a5940600ea04cc00311fe2c5c64e4005800623fc279800480530fb4013c40b08260294013400591fe00ec548809880070a0401d88ff0006001400a89c3055600a43d58273047e067c04cca45137900a61ad8740800b00544e180030d8a018c01d82ab11fe00144e0871d0132246c0df82cd1cce1eac4de81fb005102661e282ab059a29140d889bd0c8a0a0a002c063000a246c15084250c92326c36686cf0d1e112c3c14005802a270c001835b11fe00ec43787b913ca2dca001c03b129a026400189c110a6135c4704003850202644a6806300760b2400a89c30e3a000c4de800503f60134470831f026a2ed43c1810f07a20d1476e830f05860d4c0d383d506de170c3228b56826b000c4de81fb013200544e1871d0d7600ec03182ab11fe25ec4cb8055033e384c1f1891b037e0b343d787ab0f6627a4278850114f61fb443b86e51286188438083190abe051a001c099002a270c38e894d00760aac47f81c71cce1c1448d88e105420cd40018d9701fa10b408783d68007253401d82490556026400a89c30e3a399c48d837b11fe071c38288e1066a1aec03182c9116a25ec1a28083072a019415180030f0613b42718135017e2b843d587b313d2288453d882f10ee21b45ff87030b3607bc0b94099929a018c01d801513861abc03182ab11fe22d44bd8273047e265c0cf8055137a071c2f782a70196030c06788e110a6270435d84ef03d207ac10e87270b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ada012c001176d001e30480de80030bec4778001099e333c087400191de02e4003893901361ab44958897126a33f427e848f0842234409389270d820acc01881e103e20bcc3dc87bf0f8a27cc3ba8b7b0fde27dc645859918f2009406880010e5614f42a1876906ae041c18140318536084c120840108061a340a28048800f026c108892f099e24d424782c708421a7c35c86d70da61b544688927194a0acc23e803104260e04138837f08ae116c14e83970736001c0fc421187de36f40878cfc817b02f447741c18542037a05ec1c105b5026e49e86cb017a16ac04d8211126a0a247118019044e18dc7ae4211927a02f404d86cb003624a421280df038602e416d828100aa084205cc273047e24bc6de844c813724f405c892f05b6133c49a801b1252026c17e40bd8d9624e469485fb152202f45af8293126a006c494838d072e0ce438b8c570d1e0b3c22584cc817324f4365889711de01540ce8935003624a421280df038602e43f48c6107c611340e4883f147a2e6417ec8d106723e1a177c31d01bd0b961df85b481230a3c04842df8f9e1f445108a2b1f790a8e15180de85b72c5c49742c79256225c2478071084224fc4688e77024e249c36082b30062021c1c98340850b206439b87c118f20a1215ac5eb0a8207c41798089023e206439b879318f205446d48510850b07c41798089056a0d741af85110a4238f2122c245050900960128b3712690b0e02a85ef077e0fbc495889707d2123c10e8d8903d2034406282f50f7227cc56984a90a0a1042003c007027d0a7e14486b28533259c4de89cf008a2392124c6250c5a13fa11cc493092214920ffc667049235820d7c6c5035d029e14f829904c214b40118339161e08e437c82ab0d421b34367862103fe09bc26780a684df23e4506899a83ff0ce415b81ff01c2036c137881a853f0a64130829f00460ce417c8f86853f1acc267895d067209b2130c2610533000c4b1426184c20ce4011426187de008c130826d8a5a32e407181fe84c3008c1f7826103ff14b411c86f903fe2c3a130c0230a5a3bcc029806f04721be458786cd0d9e09b4130426f8a5a2c3c37c86cd0d9e09b6323801284c30ab406f80db01c221241e28a5284b31c4c38a836b00cd06360a3848308fe0f2c0c6424b8e26092638a815b82b6019a08bc6d7022d08ee0c283a68473060c37a417f87420e7c0bf80a2845b00340a3848482af1c2c1e580a30d15045e38a823b062103be2ff84cf08da0fc416f86b481bf03bc0ab890b022e037c49188930435055e07784d305f223b412586b081df23b448d80ef121e00744928157033b36f408740ef81de242c17c819d038a24520cec0ef07c2242a077c8ed1c4603bc48f8e2307d2245447680df1246045c6de810f04a22494207871d1ae62432077c3e9122a045c06f8923122201542f78dbd021e018c2048925003a1c74026890f119e13bc1538d7307a207a406780c300de0d7c115821d01de093c11c808f045a067210dc0171c41068e07181a5101633340d18033110104c60f88bce821f018c06b831481bf037c487801d124a043c11a88ed0492043e06f84d307de055a06fc8ed04c2245406f88cf0262242c19982f904b2247c08b839d021e1bcc37a86211f3a145c48d821b1731043e098890b06660be435186d103220b9c48681b106b60bba06fc13112160ccc17c8259123e06941308915021e02fc07180df1236209415f82e703620e740e4883f147a1b0c5cb410f8262242c19982f905d21a8c379810f1f3909860988bb91215097e06d80e103b104c612f88cf0672096448f811711da04c448d8b0f0a5a18ca12fc259123e045c06588ed00bf017c570425984b2242c1998f8e84b3096446784d7022d09660c183390de61bd428d863b084508f600b8538822f23b411e891f049a24541398116849b0fbc6de825105120eaa11ec23d049a242c17c839d04961adc6de827312290936125824d18a2246c12ac2890d5d0936125823d1126245413983ed049a0adc137891b08fe034c2478017095509362d58aed01da055a125c0630c0209266de8914847b134c48d88ed05121abc1c78156844f145c3678cc4844309cc1f3411d8d8216e441b884110761f0c3d08877060e08f408e86e8843f051c1d242158bd21fda105c1cd0cb908263158e8c84071b1428787ab0f6629ec5bd87030e1215a407c41ed8656119c00841df8d92125474841c98b2217a412641b7858e0b4c0ec84d10791069e26f80668333126c14c418d87f201ca084c1090271062e2148379090a056c2ad4187892e131a084c109014505ee0f489db045503d631b81de812703d404980f682e70a244eb8191055e0fbc2d5817319121aba03bc1990c4627945698a2b059a30d44fa807682e70a24157899508fe120424c8e0682db058c077416986220c5c1b28b54825704ac21641539212275c0a98333066e24fc10f892482a7275c0c889090dea13b40a989251c46270c5db82f9127e034c0df89fa82a7275c01589c31f8a275a015c19100561bca0a8c1c91975052e0ae8175087a05a447582d506760a24302836106aa126c41a4149851210f20a1c143029225b20a1c1430c6e064419c86f28293052429682e48293050c31b81910de1050e0a18c75124a05240a1819119de24fc6ea89d1039a052c586896c8297) (ReplayFast.packedGroup 6 0xa7c21e436f86de007421e890905121abc1bf838f13410dfe1b7837b9c4610f21b7c2f90045096e0ea803284670a24129823305aa038c18a86a90936130c01982ea84670b5407182890979089635084bb084e0f2436e845308aa09b4112825a844f114c22b84ba81bf089c06f4097812e037a092c12501bd031e06380de836706cc06f4187830e037a083c10701bd026e04d80de822f08cc08b426184660982053c233014d03ce07980de80db08cc03640bb8176037a0a5c14b01bd026604c80de85530aa406f402b8056037a05ac0b501bd015e1198056813b027406f40b7846602da0bbc17701bd0da620f80de86cb10dc06f42c5858a037a1b1c23309d50d8664180de8207040c06f4115822a037a07ec0fd01bd0d5621980de86a710c406f43518ba2037a1a4c233143d0a5e1198296868711a406f43418c0e037a19ec42501bd0cee59980de860b0c1406f43379ece037a19ac3cd01bd0cbe52480de86532b2406f43238ca2037a186c30d01bd0c8622f80de863b2eb406f4319987e037a18ac60501bd0c4e62c80de8623385c06f430f9c26037a185cd9701bd0c261b480de860f363c06f42fd8ebe037a179c83901bd0b7e64d80de85b730bc06f40e781ce037a169cb8701bd0b1e58180de80cb019406f42c38c7e037a15dc2330ca9089611280de83cb08cc0f242a1946a037a12dc25b01bd095e12b80de80d701ac06f429b8ca6037a12ec25d01bd0a4e4f180de84e3192c06f426d8646037a0eac1d501bd076e0ed80de84cf0cd406f42538676037a122c32f01bd06f63d58a21179d01a6070806912ed04063608509095e203440387b510ee06f460240c18d9e3b6a059c2bb0202030424b80b310321322120c35702be003a11cc0cb12e106f60de85b1157d06f64038877100606f40e886c1055a2afc52d86230c5208e211fc25301bd089e1b080e30c0a35d41de4097867a02ec37a8467012d088e0028934801b051c73b800d07fa055a092c653066e0a840928c9a84231df4262420b867a037a103c2ad041507e661880de83bb077406f41d98aca04fa0ebc48b01bd06de347813b8c8a037a095c503113a1c8c16f412989ae236a090c05308de1b7c26b863711f9042e2948af0818f0c340958181075210b40638223021604a4090803311021304350813a83670a8418e83a2814b0294128419f9c4626820c9c9d1003a259a0c3c34506b60e7c18e806e82f70f14502416d86b613a20a2c17517b904e60eb80de826f1b5c56541338daa0df41224111920e00744b58027804e273c00e896b0a8204441e74027933e133c37d89071316231439082b7139e07840f881c30bd616443008bd9004e0be41f68071056a047e277871f0f7104462f780551316231417c8071054e05ec27780cf018631e40b6407d8512061416a848308fe130c56384490ab601f40ac8139026e0cd477c4109932e13f44cf410786462f9c0bb8469096e06dc112811109a2115c22c825a81af11b406e8404818b031424d80d19c463a12062c1d905a6134205eca7f0086218204dc2f91b2a02f404d848908c61aca04dc32f190606140d2813305da076c04d40bd9b2a0be41978c83094229fc15080bd030a0fdc66683b700de076c7678193106902f617c80bd096e1aca05ec2f9065e29fc64182ed03b6076416984d1053d026e0ec82d3096901c605e81071272035c1df8025127e0074494814511de01542f78063112e123c6c480d1018a0334468809b166e151c03886c505660d6c0848eb70386163c6a782c31f0e24f2038c07101ad042624786c505660d6c5968eb70f72148c4f98ad3088212a204dc025127e026c06bc0bd004a24fc00e8929028a23bc02a80630502041c49c8897126a0a2406b84090a82047c119817b01ee03e405f815d02d623440538f47127a1c741e88d73068a01bc18f8109074505ee0e185ef0eb61d743b0880f15a61ce40c384c703661a5c24a8d6b0a3a16ea08fc025127e051403182810512150405e88ef00aa037c0cf80f90eb628844078a7b165a01bc08f8f6705e624f40bd86571d25067e06f814505020a24012893f003a24a405e83ef02ba05ac4688d4f1b2e09b41a282671279051610380bc820f009449f88ef1522041c05e83ef1b7a0fa467e840d081e24f40c98926820f02f412688ee8137206408387c1165a249a038c06f017a1284012893f07de0074494848f07d201c408384c71c8a14ec0cf88ef127201541df8d89019a234404d893d05a2014a04dc025127e007449484a1017a0fbc1f4819f11de01542478939077e362406688d1030a031406885ef1256225c04d880900c61dfc20483ff08e212141ed83631949041e012893f003a24a403880bd1256225c40c88110e6e27cc083893d065a23440c288ef00aa093407b893901a203142f7809a820f009449f801d125202f4237805308ce0b4466588d1127203345cd4071804a24fc00e89291256225c2a08071166e24f440c83210e6e13dc63640bd817a24f416d892f099e24d42478273004a24fc2a0801d12522cdc40889f318fa0bf205ec2db125e133c49a8273004a24fc495889700e102e61f2880f10863674235409b877e123c25484ed0a0a104441b883f101e1fb426383ff0a7611c424240758e3201d438a404986d61c640aa83a4804b02f44778025125e00041e74031891e)) (q (ReplayFast.packedGroup 6 0x1fe47a888f06ce01bc360812d00ce0d1415588f907ca01e4437886b023225c43dc87bf0f56033c06187c50fde280c1808303099630040cb847880e70f94155886f1d6e35f44b887bf092e07cc0fa80cf0fde3d844c44067889a0e1c1f4405d87520c2a019c1c10592017436b812706ce04dc17782db010e0554189825d02ba01cc03381a70362396c0f3803300fe02ac273802f0d1e229c2f386011102000c27e80b901da23e202ec1c100ba0a84133809b9c0a026c001816b1c460264087409b9c0a000c21f8e23021e032c04cc097119901fe23d88e480f308e4466405d886a0172035c23104ad017636981fe8083071c1538a05019e030c3d587b314422dec63c836c807f004c089402b808200ac01f82f902190106011802b034900b604e89bc805700ac0168245004500b602e802d0082026a02ec05d00d600b417c8a7f04b60bb2035c88102b6130202ec02b00ba2b44011405d8056008c26780dd01ca0be41b082011061010617c820b06520b7c35986a3096e0ba201acd7300dd00b6011802b803a00b401589d7006a09b4129806f11d607f401f4035807e0074016802b13ae1c8c484898f02960ddc01a84cf07d2268465880551b7a01bc07c8177081e1d6c3ae8761032628844078ad30e7217bc4ef8041008602f405783430d5a06c41e38de7041a163c14a812f0b75010600e802d0056275c01a8909099e26846de814b007e1c8c658806f00aa03e43ae8a2b057a0c541b488eb0d722fb201ac02d003a242401f802b13ae052c01a805d00820c54475806b03fa01ba035c6db06d20c4c1a2812a808300fc00e802d029600ac4eb8041006a0174213851909c21aac1dc8da105d60c747be83d3018900d639182bd00690176016801d005600fc02e806f02ee01ac2868343020e20d41b286d9044901ae0bb8041007e00ac0ee81d50086109c06e833b0189017600e802d0056275c01f8723029632c2020c02d003a00fc01589d70e46052c354849900fe00d6658806e8057082c00e802b005b00d415f82c1008600b410580bb162a3c2428b82c3001100b601a82bf05821aa402181db01ca0af435180410d5e1acc25f82d7005a07b4188867f12a2039a020c035057e0b0402182bd0d46043c01f84cf0082034428c852b03fe0022020c4cf006a0afc160804303b6039415e86a3021e0ddc01f8881005a01040f6805d01be0c841b880790e2d010601a82bd021e00fc12980f2806b00d404c8041021e01ac03f80a91c46034602e803e8153094c071815a80ff1a84136817706ca066202ec05d00dd01ae01f8041006a01ac12986ab0dae03cc087406b806a1aac36b86d301fe0264020810f06ee00fc068834105d6076c021801101e614ac035813f027a053c0c7807f01520c12068c6d700de043c01f80e301a103fe01a8099007e09c407f415b868209d417540ff81fe1b4c7a181138022002402140ff875a183c12540998daa29b2020c20b0d9602ec58a8f090a2e0b0c1d64035821e007401a80410176026416383d88083043c01f804104a609b4079c06f01a3388c02ec09f00ba0344391834a81a3090c04b405d8f9e28841d74041806a1a9434f810f007e0c74175820f086a0fac30b815b0e2500d634f83b900820b8402e809f035a038c06e810f007e388c04b8035108e04ac1a540358a76098c18b803500dd017605d8b150a2e0c62020c69f077206b40ea80e3017e043c01f83610d661ac40eb826d099e01bc020853b006b0174360803511e2025a02ec99f068e369401a40418d3e00fc7708713068a19fc33b825700ba027c04b80410695025e20c88da808305bc2818a31113900fe0798289050200fc0798041012e082c011809f022600fc0798041012e094c136806f00460a2407f40b9891e16441df80b91f61025e020803f0df603440c883dd012e069600d800481a30934068803f047e001404f82890502044e711834a81a300fc0d2823f000a0a2408981cb00de0af40bb86d7066a0d941dc819901a1044e1be8112839708fc00282890502093401f823f000a0a2411980fe82e31dd410888450a7605c42e740ff8d82027c1598347075e1ee43de87c50f020c041818a910df62c5c6de88a911b6266c07f822f103e0a54146860b039509d60ed8198849b0104011423f808213620f6c1ed0e2a09dc13e823e83db09ec13a823e834b0a7c079c04109b2001204ec01b12cd010601f82f9048a03cc184403f86de1acc144827306de0934020803f06de09341398041013a09141b0899f0206069440d82f308ce0cac00441a5849a040c144836f034a07b414d4041848a0d8417682e903b60b040208201879e206a04ec36f049a0704154806f0566091411d809d073a164410086bb05120014139848f007e296c46d8803065908061b78229040109361b7837f004502761b7837f00460dbc114809d120609344cd409d86de077417e86a7065d00fe1b7837f004600141b7824d013a20cc466890305a600fc4838e451bd60cb204ec0bf01390b4e081836f10660a6c233832b19f5040e36681028537091417982d3169a03a414d82c310a102761b7839d000a2e6c4048a0b048a2b6c0e4862103620704183809d02fd09366de836f073908061b7837f12da24244d0829f048a270c1c080bf00aa123c126820113a10e061b082e905da0b040ed883486ff) (ReplayFast.packedGroup 6 0x4ea006c715068a0dac051800b004a30e43dc89e50019004661c87b913ca2a0c006ca450065002e38a836b01461c4c00482f91bb202341ce8bb7006623e40d38b4d0015002600686d500121c4c008837c8013002401282f90d6219dc00f40118022002401282f9001a1b5473b826b054a02346ec8033073a2b441f78cfd0016145c0bc40118012009417c839d1bb2003436a8e7704d60a940198591011a023c26a802b00ae01bc35885e711ea223c46683e5002206ec15982ff01660d140af82f703ea262427d80c90786073c0258061049200840b240118012009417c800d0daa39dc13582a5011a376401986b10bce0fbc14f8147000602bc1da400d8012009417c86b10bce0e746ec83ef008e004414f800d00060ed41988dbd015e240a008c009004a00ac02b806f00261b2c02486d30d721a8c17c86b10bce2b441ce8dd907de33f41238dbd120623d44478cfb119a1644315801107ca06ec15984390a061dac37481df016621dc292872b0fd6196c028824080930024012890705f20e741f7834a808f002401282f915a2004c35886850d0619dc0158dd90d961b4c15d8c4b008e0e7401985910092023431086a300ae01bc2f383ef00ea0d14096808f00b60e44008800b05ce241c46681b107ca057c0dd82b30ed6047405982691311016e004802505f21ac433b868500922b44341802b1bb21b2c36982bb1896011c03a812d08a6116c35083ef015a016c2508cfc80b7000c26080e500b5011e116870f08c20e92009c009004a00ac17c86b10bce0e745688dd907de39dc02386770d0a1c4c019808d04b20a7c0a382cf00060ed45a68012808f007c38a836b025a028c3458259082d007e004802505f21ac432b867f0012009417c808d1bb200cc5a7802b0d62179c1ce83ef00220a7c0068003076a004e0578c21010e1062008c009004a00ac17c86b10bce0e741f7800b120e23341f284b10c56140c2b388710dd1002e015834b012e12c428184da80130fbc0238069006617ec00f80bb0bda00243218ef70d1e195c22485c30b96163c0d882ab04322842004c04700d200cc2fd82c900ba199c005869f0daa3d0c036800900220b6409d85c280170174333804700d200cc2fd82c900160eb4004801100261a9c16c85c30b8e0d8c09d400b8cde199c1f7807300d2011c01980bb003e17ec135800b0d1e02ac20b80a100f21c5c29d809505b607c4037807f140a06c41a8806a80f302ec1c68f8f00f1002e00f83ef00d2011c01980bb15221884320813b0cf206fc04a87170696003c14483db0006002c04b4095837e14ec50181f100ff1eac4078843129101761f78069008e00cc05d801f0bf62a44164868d0d12190431a813b037e017422e806d0e2a01e6007834a80db1a7c36a8f43001200441b182d90b8d017638c8345093d007e1f780bb00e6011c03480330bf6007c096838d1f1e241c02e868f001e105a02ec05d1ac20d143218cfb0daa1c4c33c8079001e0f6a02ec5fb15221c44346800f08b9007e0238069006617ec548806d003e04ec08a868f08ba017404d406d989a1c5c77086d519f6190c34784490b85007e29d83e5099620643da801f020a000a00fc8f5111e011c034803315220a241f2809b0996049c40c806f0f6a1cdc3e0819513fe280c217886f003e06e4395835680d301cc02383ef07360e4c15280a303820e5c14e8c4d04d602dc03780bb00fe3e3c54885fb017a241c67d864301860f2c0ac8cfd013601a404a814d0a5601b42d0825e8187190c2fd8c4d0e323b8434085c5029a170c0d880030776114450280d3045a1ecc51e8eec817b0a1c0df85ed0a9501fe4818c1900fd02ee1f4844c80e7011c541839d120617b403940b98cfe1ac2039ca830066240c0e082870a9a0e72023c3ef07d2011c7dd844c808f0fbc1f4844d07de0e2c2c883e5008e0d141b3812d10de21ac03787bd0f7e1eac3c087ef0a1e173c26586570a7607e46b08db70e25011e44780b500060aac1f7838b0b220f9462682ff0d421ae436b86d502e201bc67d8497008e0a242538379044e055a023c3ef07160aac02381f503e616441f288f5111e11dc039835906ae26241e080cf0786197205ac48f047902c60e380ec815f0ccc015890711f22334043c4b1083500ce4818033004a0be4057839c8067240c0588033139e1b2c158833d183207c403f899b1c46323c001407f810e0aac61181408067240c019807f000602c462680b91e7a02ec0f880b50c0211f46048ef70d1e195c337862104e2114c0c68c19081613f472a8dcd07c6211434b85d6816b240c0588c4d006601fc00180b91e7a325405d407f9c4632541404033920601fc0588c4d000602e479e80bb0006240c05882ab016a00cc30086ad13360e9402a815d17d100ce13881150d1e0de422780328177084c0318ef68173398445e821b06f902d648181f11832323a058c903025a019c1b3806f05660d145b787b913ca02bc17c8025010e28da057cbb7192902a64ff8a45010f09fc03fc10f1b7a388c4cd400f85560d141b3812d00de023c03386c100fe380c61c81f10f7227943e28c1713fe280c1808303016206c404380a9130622f44cd8473036a0f942f685430baa09a400740a9825a2a0c1c680b4813b33f4548827e810f04b47118601090e06dc13f407f911e01fc711821b0005))) (q (q (ReplayFast.packedGroup 6 0x2cda017c013005e2a0c4e7402f80260e74010802f0d6e2f642fd8c94805f004c010800d0046011425084cf00660b7c01d8641083a34944cd86cf169a00ba01dc0230df21bc4199818300e20a64012899a8067133c0098021001a008c25085290a2e1074541829913363cf4366833d0de60ccc017c071004b06fc6e940219506240a009c00f001a008c0098021000600940e2800d0046000c1ce88f907ca00b62a988190e6e00b429486471d36351446682dd00e100b601686cd1a8500b658788cd05ba01c41998b4d01ea1bca012c013120d00860098907001a008c009802100e20ccc25085ab001e351427680250e0e03342a08cf6804b0ccc01586a30d9a1b3c376899105ce33ec1a4802f1d3603a2010c00d0046008419b833d02061b3c0928cfa8043034c1ce8591001a008c0e68bb70d62179c47c83bf0392081c41f806f147a01645cc88cc802b1b141ad84b280272edc1ce801300e20f3c00a4019866e0cf408186cf024a129200ac5ab0035004e1e785ab001e0034011802b073a005408c86b10c0222a44b7801300de17ac0e181f1056a0d6c27c82b30f721ef414887c50e72054415c4015801a008c1ce82c9079e16ac00780150076006402c806f06b60acc75040199116235c15a85411b810056015800f001a128408880a7038a236a009c31b057a2d4c781834b069200bc03d86d103ca06840b4400f801a008c00086b102a600044d0838f12110036000801d1212000400e843d038a0f3c4d0400982720d42002c33700dd000600086fb000a004c00c88ff0012005401640098002008c00480050032088c47f8175001a003c02a8021178616ac04e4021800200240028019044623fc00681c7009200b2009c009000a00340104005821e0094009806f000a00340048001004600ac087809f06961c8c04040138026001400680090002008c087809f0696009401582bd0a1a0c9404581170f9e0d1459340258002008c006809f004a0bec541801f9b7a006e4cd81f1037a2912009c005001a0024000802302ea043c04f809706961c8c00d802b004a032c009844280371c8c281808b0f9e1f445108a2b16560e62002c0010046007c037801b000a1bec01c800d007e342c3108033064e009419b800902ea043c60c809f012e0584155826e807f0004011801f00de006c002804b008e191c01f404b8d9607fc00440338002008c00f806f003600143658b150de63c2428b8637007d006e00d8852800b00cc000804b005a008c006800f0bd2007c037833700ae0bec00282e5013d015e000804b005a00cc011800d001e007c03783370012014401281cd013e0354470817502c1014613281ab069236ea025c00d0012012667e8a90808f1bec685810b007d007e006800100461bec00f8039008e00940878347013e380c64a40478df6007c00680090002008c0158235067e027c04b816f10cd007e0008023034a00cc0008023068e009404f82fb1c06007a019c00d0012008667e8280803f2a0c016401980021362006c0010c021ac400682fa8027032c7b8400d8002008c71181a480130044000800905f60032007c01b132d0036359829f0002008c1ce801b09e6027a004c0090002008c0d280010046067404f40098056000401188f9051e006c002810f05122a444cd81f103862f6c0488621133e1b2c00c40018012000435186b90d961b5c037800d00560be46ec8bb9073a266c47c899f0b223dbc50584db001e0a7c1598003091e1a72007c99f0212140c12388da801b0094006800f002309cc58b400f80021b54369800911f2129400780a90f562884008813100c50046004800111f21b5c03786d30daa129400780a911520954001848f01a6078a007c37900021a7c2fd86430b86055c228822c801b009400086d700de1b5436986cb0d3e002400688f9094a267c21c800f0006043c0f88bcf0f72279405485fb0299003e27e896f1152034c0828dcd18aa11d43d984910f721d743108a3d156634dc1658eed0a0e0eec3118ddd133500360128e2300173814001400180162ee40128e2300060004152812d01461c5c70283ca8017002c00081c10426002447c81f1001e0be41cb800d004a02dc3dc81bf00de2794502400f801602e4000c009000223e471180031772009473b8e050c0209cc0c68133026900060008e230006002c1098bb705f2009405880331522381413940018016084c32b8e77001225bc0008a83076600cc047838b03e2207c42687c10f260bd47878151179e0d141b68025010a0e7a000c00b042600240f882f9004a000432b8e770df600343dc87bd0f7e27943c08b7b103e0b7401980971522049c1d48cfd00de00e44cf800f16e60c2a000c0091152002c109865703e200445418a911bb217ec00082890556000c00680d30f7a323c68f80170f0206c41028e9d1421004600582131cee07c432b80330b22207c42687c1001a087c1a28367002201ba006c2f9179e0092005ce77001205f438a806f068a0dac09680a3001a002c15984170d1a1a2c2fd80630c4200cc47c859100220be45b780251e2e1ee2008c00911f2051c1598011053e0ed40128003066600c4258899e80171c54096836b0146003400488f90e2a04b41b580a30016019a006c6010ae1002e0be800b004a1c541b580a3068a01bc61c87b913ca00342fd868916e6) (ReplayFast.packedGroup 6 0x340078003002a0fa400888f90002242417c8071005a0f94031840909ae1b7c1bb88cd11fa098416f400f801a0be403889030022005447c82ab01a6005c48380190f661ec43da8a3d14162e5c39d8e9f09da2334349869705be0ce460c86f90c42003a00dc2a5030231041d14019801a0be40828070802f003417c80710022000458c8908802b388c0054013868a01bc13380c70745002e00682f900e2002c008c011002e17ec12a8013005601c400a80170bf600cc01f803b038204ec344868f0002000c18780d30b1e167c54880eb085606cc037848f07f5005e009802b00e2005400d800301a608dc00b8903016a23e200bc001002600ac03880150036000c0698237008a123c1bb801718a2071c00c8a13055600a43d587b3191e00f45108b7b03de0bc41af8092802f0004009802b00e2005400d800301a608dc022848f07d2266c1558dbd002e015468f806313ee03dc0f484ed0e6e087416f858f00521aec3bc401b84f2006c1c58c951205006e00a827900260b1401d802b00e20a24000801b1212240c44788f90d76164415583e51afa07cc0fa8e91091a125424b801f08ca0dd416a8cfb119a180c0658239087e147432e835f02ce07444c4401f805e12ea00dc279002600ac038801b1b7a09e200ac013005601c40008023003a10f4010890913a20a2413c8e230bd6071c2c889a100aa05cc1f28e2919a223ac1dd82d5098612ec07080db091a010c7bd830d00dd004e0008031002a004c0118193003a10f40b9819e8027011c00f860103c2004a00fc0470062003417c807118320ddc00a80010076012400f890311f22f3400180a7055e233402980cb01b201ba00fc00d008e00c417c801f00e101264848dbd1341011e00682f900e200c400082790006034c1108047046e0112023c22107d209e4001800d05f201c40188c1916b21ecc51e87ab144208840698063002a123c11b89f709da00a4029806f0b2e163c10e81e91cd100a64cf80b5139d005600a802900e200c460c8279000210f4011800316b227a443b87ab101e08847a98045008e266c0fb8902808f2bac26e8d02808b274405a89a08053003400082f905020524011401580620034000801500e20be40118193003a24240f88090802b00c460c8001002a1804022801f11f2242447a888f07ca00a450140158592003400a82fa808b30645ac87b11416007c47c81c9120500c600685fb0042008c01981e1002600fc17c803b006201c201fc5fb0042008c006818316be190466e83970d1e10ec548403b8696241a019c255014900c601080230bf6005600081e1002a23d4447801311f224241f2864f000600a44ff80bf019601f446640298f5627a4407886b10ee1324265835d092a1bfc2238943167e142c065843f02ce311a010c001031210f200acc1703e206f2009c00104e600a2007c4a30ef1003601d8015001e003401180130e3a00841ce8591006201c410a803f05de01bc01985030196046a019c00f002a00ec0098021073a0034011803100e200cc01f85910e3a0854177806f119a071c20a8a04807f00cc0068023073a0054007803b00421644009871d006201c410a81c10bd21aec1d3839f02ba0d1401f8055038e30ec44588d70a822c6c55888830a0201da01fc00d00460e7400a800f007600842c880130e3a00c4038821503820e9c0ae8033119a140c01f4033801a008c007803b00261c740194031801a008c0188003008a13b402383310345011e0078013008a140c1ce801507de0262022c00f004200ac315800d00460e7400a803b00261c7435d86e310ee20ec75181b116a605b40374031873a003c010803b00261c7435d801509fa00c4038802b0c561962018c4fd0e3a034c5cb880710ee2cfa010c39d0062008201fc3e514ee204c2a940319b7a0052009c00d0046004c018402f934a0f7c2148379094e381c23f40138d6200542fd80630026018c2f38015001e003401183bf007e314406988f5111e01140e0802f05522334080806e808b034c2c883bf039a18ac32e869b1d1d00fe00a8063001e01c4015862b19d100ee0008015073a36f44844015976e00044d0800f002a1c740068023009a236c019c05900690056542800d004600542478030802b0034011801500630a7c0014015873a164400a802f001a008c02c806f0002003c4d086bb006200cc0384031801a008c00a805900de003c00089a10d760cc40bf8345056600c2019c0d3055a3804745402f801a008c0e082670475005646d8001001e268435d800d00460e7400a828900062a14007832d1006123c2c88a5b04120034011802b03820aa41b98070802b0034011839d001e00044d086b711f2179c2fd899b002a00ac0e081871c0601c200ac5910d7618ac6c68a27106e364c51086fd0111003e00680230002003c1148033133e00ec46d86b30066003c1148119133e0e7400089a1005e00340118289000616ac47c80b100e200ac028801500dd00ee0c2833905a203040bf8eeb03161292019c6b3005e003c00680230512000c019839d019a2e6c6f58e4480670034011800f0512000c019802f177e0e72019c00d0046003c1448003005e241c44788cd05a202d46a28070805f2a0c007822913360e74009cdbd1205003e0098a831206004c0178a83001a008c001800f130622f41ce8541050a)) (q (ReplayFast.packedGroup 5 0xc0118001003a10f40a189d70e4600140c980090056038c484828f01de268402a81448013000c17d800c800b00440018023000200740a1800d004600744eb872302ea0014038802b12120a3c3158b5d028a2a040cd86bf0d7a013c280834d069e3552002c2c905f5000e008800d00020ddc17c80710006002c00480051192263c4e88e23134229142f780550f561ecc277804114422dec0f7886f02c631e42894005800a002c00780130a5a0b7a009c0150006003417c8071000a04641bb800b0942002414c81c7001e099c00983e9133e0d2c2f7805500c6102415384ef11fa02fc0f4822b043a093c35283a903b10056008871d000a003c133801100160f446b9834500de031c0d9400f801a004417c807100120aac00181bf001e1aec38e84b9059a260c3d787ab13d2150428084f1144229ec43b8131052e1c02007c005001612841bb80a70012000c01380108013002c006872107d217ec17c80710556000c000800f009207ec145821d001207a40df81bd0599003e005872107d2001407d85fb000600442a0800f069607ec00c828b043a085c1e3806f0352195c362835b035e2224384400f8016003439083e90bf6001400182f900e2004435d871d1ae601bc00c8dbd026225bc45487b90f7627945158885006e04ec00740058016000c0088001000a1c841f4801511d6025c206825111d2103c38e8034802b003400182f900e2004400b80050016003439083e90bf6000c17c8071002207ec1458009004a04a2002c00b002a388c002401785ba1edc0984005801a000c17c80710022000400b89d11336032c0268055004a324400289ce802f003417c807100060044065805e802b002c006800305f201c40088001055623ac44588e510ea004c04b88db07d2018c02a85ef09de07a40f5822b043a195c2c7869f002a23a419e812100de0d6c10140158a821aec22288831d25004e00682f900e2002c0018601099e0adc2c881f1026207842f5811e801f070418f80fd0d1230740d94003801a0be403880110002242400785fb0006241c3208b5f08de0ce403788cd06b605ac0e9400380022424008804d0022003400089090e3a0be403880131662000a009c011001a0004484871d001e005447c888f11ea0be4038801307d235cc03780170aa60f9400cc40f04a1005e38e881910221ed451580368027003446680110002242400785fb002a0be403881c10276099c347801300de006c0bd80f103620c8a009c2670382031c0d9808300ca0a8c149835306aa146467d400f801a0be403882ab000224240088903001e000c00b89070e3a013425c83d11ae623340e08012802f) (q (ReplayFast.packedGroup 2 0x4ec0038283077617b4669400d800600041bd8022801700040018023003a0014475800900e2004421e8025033d002600080030046007400288eb002205d421e800d00560a3c00489d70072388c0c989a10386379a004c01d0056140c391808b0fa228ac37586210c56064c09189a101de0b8c06b40058022) (ReplayFast.packedGroup 1 0x10006008c00e89090002000c011801d000a23ac0088175001201c4005800d13422e4402a81610ec206c40e3877f0326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h12 h27 h28 h30 h43 h44 h58 h76 h84 h120 h122 h123 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3696,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z976,Z1846,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),(R u120 Z2053 120),(R u120 Z2895 120)⟩,⟨⟨Z605,(R Z3992 u84 84),Z605,Z605⟩,(R Z1469 u30 30),Z2343,(R Z3232 u59 59)⟩,⟨⟨Z798,Z4090,Z798,Z798⟩,(R (R Z1627 u28 28) u30 30),Z2474,Z3483⟩⟩,⟨⟨⟨Z61,Z3752,Z61,Z61⟩,(R Z1049 u5 5),(R u37 Z1885 37),Z2753⟩,⟨⟨(R u71 Z364 71),Z3910,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1223 120),Z2117,(R u121 Z2940 121)⟩,⟨⟨(R Z675 u30 30),Z4012,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1530,Z2368,Z3274⟩,⟨⟨(R u65 Z843 65),Z4113,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1655 u128 128),(R u121 Z2523 121),Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3783,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1103,(R u37 Z1910 37),(R u120 Z2790 120)⟩,⟨⟨(R u12 Z441 12),Z3929,(R u12 Z441 12),(R u12 Z441 12)⟩,(R u121 Z1271 121),(R Z2168 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z705,Z4050,Z705,Z705⟩,Z1546,(R u43 Z2388 43),Z3341⟩,⟨⟨Z876,Z4138,Z876,Z876⟩,Z1727,Z2583,Z3579⟩⟩,⟨⟨⟨Z264,Z3837,Z264,Z264⟩,(R u7 Z1135 7),(R u37 (R u7 Z1962 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z484,Z3971,Z484,Z484⟩,Z1326,(R u101 Z2310 101),Z3161⟩,⟨⟨(R u12 Z764 12),Z4069,(R u12 Z764 12),(R u12 Z764 12)⟩,Z1577,Z2438,Z3436⟩,⟨Z910,Z1762,(R Z2644 u123 123),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z991 u28 28),Z1861,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z331 71),Z3886,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1183,(R u120 Z2057 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z628,(R Z3998 u84 84),Z628,Z628⟩,Z1473,Z2348,(R Z3237 u59 59)⟩,⟨⟨(R Z805 u76 76),Z4094,(R Z805 u76 76),(R Z805 u76 76)⟩,(R Z1631 u28 28),(R Z2485 u128 128),Z3508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1060,(R u101 Z1891 101),Z2770⟩,⟨⟨(R u71 Z368 71),Z3915,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,(R (R Z2138 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z680,Z4019,Z680,Z680⟩,Z1534,Z2372,Z3321⟩,⟨⟨(R u65 Z851 65),Z4119,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1659,Z2537,Z3550⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3789,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1111,(R u101 Z1932 101),(R u120 Z2794 120)⟩,⟨⟨(R u12 Z451 12),Z3937,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1288,(R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z720 7),Z4054,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1556,(R u43 Z2395 43),Z3380⟩,⟨⟨Z880,Z4151,Z880,Z880⟩,Z1735,(R Z2592 u122 122),Z3608⟩⟩,⟨⟨⟨Z291,Z3854,Z291,Z291⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),(R u120 Z2836 120)⟩,⟨⟨(R Z488 u76 76),Z3978,(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z1337 u122 122),(R u101 Z2320 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u12 Z770 12),Z4074,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1588,Z2445,Z3446⟩,⟨Z917,(R Z1813 u107 107),Z2650,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z996 u28 28),Z1868,(R u101 Z2732 101)⟩,⟨⟨(R u7 Z338 7),(R Z3900 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1194,(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z644,Z4003,Z644,Z644⟩,Z1495,Z2356,Z3257⟩,⟨⟨(R Z810 u76 76),Z4102,(R Z810 u76 76),(R Z810 u76 76)⟩,Z1635,(R u57 Z2490 57),Z3514⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1075 u69 69),(R u101 Z1898 101),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z392 1),Z3919,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1245 57),Z2144,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z690,Z4023,Z690,Z690⟩,Z1538,Z2376,Z3327⟩,⟨⟨Z864,Z4123,Z864,Z864⟩,(R u37 (R u1 Z1678 1) 37),Z2548,Z3568⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3820,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1121,(R u101 Z1936 101),Z2798⟩,⟨⟨(R u12 Z455 12),Z3962,(R u12 Z455 12),(R u12 Z455 12)⟩,(R (R Z1312 u28 28) u58 58),(R u124 Z2266 124),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z736 71),Z4059,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u27 Z1560 27),Z2418,Z3386⟩,⟨⟨Z884,Z4157,Z884,Z884⟩,Z1752,(R Z2616 u59 59),Z3615⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3873,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1158 71),Z2011,Z2847⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z3983 u84 84),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2332,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u12 Z775 12),Z4080,(R u12 Z775 12),(R u12 Z775 12)⟩,(R Z1600 u91 91),(R Z2460 u44 44),Z3456⟩,⟨(R u27 Z926 27),Z1822,(R u120 Z2674 120),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u37 Z1874 37),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z342 7),Z3904,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1210,(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z652,Z4007,Z652,Z652⟩,Z1499,Z2362,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u1 Z827 1),Z4107,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1644,(R u57 Z2503 57),Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1098 u30 30),Z1905,(R u120 Z2783 120)⟩,⟨⟨(R u65 Z430 65),Z3925,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1253 57),Z2158,Z3105⟩,⟨⟨Z701,Z4028,Z701,Z701⟩,Z1542,Z2381,Z3335⟩,⟨⟨Z869,Z4131,Z869,Z869⟩,(R u101 (R u65 Z1704 65) 101),(R Z2563 u58 58),Z3574⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3825,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1126,(R u101 Z1940 101),Z2817⟩,⟨⟨Z472,Z3967,Z472,Z472⟩,Z1317,(R u37 Z2287 37),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z746 71),Z4065,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u27 Z1565 27),(R Z2433 u107 107),Z3410⟩,⟨Z899,Z1756,Z2621,Z3620⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3877,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),(R Z2034 u56 56),(R u120 Z2888 120)⟩,⟨⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),(R Z3987 u84 84),(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44)⟩,(R u124 Z1433 124),Z2339,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z782,Z4084,Z782,Z782⟩,Z1614,Z2466,Z3467⟩,⟨(R (R Z964 u84 84) u91 91),(R Z1840 u44 44),(R u124 Z2681 124),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,Z1849,Z2700⟩,⟨⟨(R u71 Z327 71),Z3882,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),(R u120 Z2054 120),(R u120 Z2897 120)⟩,⟨⟨Z606,(R Z3993 u84 84),Z606,Z606⟩,(R Z1470 u30 30),Z2345,(R Z3233 u59 59)⟩,⟨⟨Z799,Z4091,Z799,Z799⟩,(R (R Z1628 u28 28) u30 30),Z2479,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1051,(R u37 (R Z1888 u5 5) 37),Z2758⟩,⟨⟨(R u71 Z365 71),Z3912,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1224 120),Z2122,(R u121 Z2941 121)⟩,⟨⟨(R Z676 u30 30),Z4015,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1531,Z2369,Z3280⟩,⟨⟨(R u65 Z845 65),Z4114,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1656 u128 128),(R u121 Z2525 121),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1106,(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨⟨(R u12 Z443 12),Z3930,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u121 Z1279 121),(R Z2169 u122 122),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z707 7),Z4051,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1547,(R u43 Z2389 43),Z3351⟩,⟨⟨Z877,Z4139,Z877,Z877⟩,Z1728,(R Z2588 u122 122),Z3589⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3839,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1971 7) 37),(R Z2830 u56 56)⟩,⟨⟨Z485,Z3973,Z485,Z485⟩,Z1328,(R u101 Z2311 101),(R Z3179 u58 58)⟩,⟨⟨(R u12 Z765 12),Z4070,(R u12 Z765 12),(R u12 Z765 12)⟩,Z1581,Z2439,Z3437⟩,⟨(R Z911 u84 84),Z1765,(R Z2645 u123 123),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z992 u28 28),Z1865,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z332 71),Z3897,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1184,Z2059,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z631,Z3999,Z631,Z631⟩,Z1487,Z2349,Z3251⟩,⟨⟨(R Z806 u76 76),Z4099,(R Z806 u76 76),(R Z806 u76 76)⟩,(R (R Z1632 u28 28) u30 30),(R Z2486 u128 128),Z3509⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1064,(R u101 Z1892 101),Z2771⟩,⟨⟨(R u71 Z369 71),Z3916,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2140 u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z682,Z4020,Z682,Z682⟩,Z1535,Z2373,Z3322⟩,⟨⟨(R u65 Z854 65),Z4120,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2541,Z3563⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3791,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1114,(R u101 Z1933 101),(R u120 Z2795 120)⟩,⟨⟨(R u12 Z452 12),Z3938,(R u12 Z452 12),(R u12 Z452 12)⟩,(R (R Z1309 u28 28) u30 30),(R (R (R u43 (R Z2195 u11 11) 43) u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z725 7),Z4055,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1557,(R u43 Z2401 43),Z3382⟩,⟨⟨Z881,Z4152,Z881,Z881⟩,Z1737,(R Z2593 u122 122),Z3610⟩⟩,⟨⟨⟨Z293,Z3861,Z293,Z293⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),(R u120 Z2837 120)⟩,⟨⟨(R Z489 u76 76),Z3979,(R Z489 u76 76),(R Z489 u76 76)⟩,(R Z1339 u122 122),Z2325,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨(R u12 Z771 12),Z4077,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1589,(R Z2457 u44 44),Z3449⟩,⟨(R u27 Z919 27),Z1814,Z2651,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1023,Z1869,(R u101 Z2734 101)⟩,⟨⟨(R u7 Z339 7),Z3901,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1196,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨(R Z646 u69 69),Z4004,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1496,Z2358,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z811,Z4103,Z811,Z811⟩,Z1637,(R u57 Z2493 57),Z3515⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u101 Z1899 101),(R Z2777 u56 56)⟩,⟨⟨(R Z410 u11 11),Z3920,(R Z410 u11 11),(R Z410 u11 11)⟩,(R u57 (R u27 Z1248 27) 57),Z2145,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z691,Z4024,Z691,Z691⟩,Z1539,Z2377,Z3328⟩,⟨⟨Z865,Z4128,Z865,Z865⟩,(R u101 (R u65 Z1692 65) 101),Z2553,Z3569⟩⟩,⟨⟨⟨Z160,Z3821,Z160,Z160⟩,Z1123,(R u101 Z1937 101),Z2799⟩,⟨⟨(R u12 Z456 12),Z3964,(R u12 Z456 12),(R u12 Z456 12)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2271 u76 76) u107 107),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z739 71),Z4060,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1562,Z2424,Z3388⟩,⟨⟨Z887,Z4160,Z887,Z887⟩,Z1753,(R Z2618 u59 59),Z3616⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1161 71),Z2022,Z2850⟩,⟨⟨(R u12 Z557 12),(R Z3984 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2333,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 Z776 12),Z4081,(R u12 Z776 12),(R u12 Z776 12)⟩,(R Z1604 u91 91),(R Z2461 u44 44),Z3458⟩,⟨(R u27 Z932 27),Z1830,(R u124 Z2675 124),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1041,(R u37 Z1875 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z344 7),Z3907,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u120 Z1212 120),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨Z659,Z4008,Z659,Z659⟩,Z1527,Z2365,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z830 1),Z4108,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1649,Z2511,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1100 u30 30),(R u37 Z1906 37),Z2784⟩,⟨⟨(R u65 Z431 65),Z3926,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1254 57),(R Z2164 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z702,Z4029,Z702,Z702⟩,Z1543,Z2382,Z3337⟩,⟨⟨Z871,Z4133,Z871,Z871⟩,Z1712,(R Z2565 u58 58),Z3575⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3830,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1127,(R u101 Z1941 101),Z2819⟩,⟨⟨Z473,Z3968,Z473,Z473⟩,Z1320,(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z751 71),Z4066,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u27 Z1566 27),(R Z2434 u107 107),Z3432⟩,⟨Z907,Z1758,Z2633,Z3632⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3878,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),(R Z2035 u56 56),(R u120 Z2889 120)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z3988 u84 84),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,(R (R (R Z1441 u76 76) u84 84) u91 91),Z2340,Z3211⟩,⟨⟨Z787,Z4085,Z787,Z787⟩,Z1615,Z2468,Z3469⟩,⟨(R (R Z967 u84 84) u91 91),(R Z1842 u44 44),(R u124 (R u120 Z2684 120) 124),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,Z986,Z1852,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z328 71),Z3883,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,Z2055,(R u120 Z2898 120)⟩,⟨⟨Z609,(R Z3994 u84 84),Z609,Z609⟩,(R Z1471 u30 30),Z2346,(R Z3234 u59 59)⟩,⟨⟨Z800,Z4092,Z800,Z800⟩,(R (R Z1629 u28 28) u30 30),(R Z2482 u128 128),Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1054,(R u101 Z1889 101),Z2760⟩,⟨⟨(R u71 Z366 71),Z3913,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1228 120),Z2126,(R u121 Z2942 121)⟩,⟨⟨(R Z678 u30 30),Z4016,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1532,Z2370,Z3317⟩,⟨⟨(R u65 Z847 65),Z4115,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1657 u128 128),(R u121 Z2529 121),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1108,(R u37 Z1912 37),(R u120 Z2792 120)⟩,⟨⟨(R u12 Z444 12),Z3935,(R u12 Z444 12),(R u12 Z444 12)⟩,(R u121 Z1280 121),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z713 7),Z4052,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,Z2392,Z3359⟩,⟨⟨Z878,Z4147,Z878,Z878⟩,Z1729,(R Z2589 u122 122),Z3591⟩⟩,⟨⟨⟨Z287,Z3840,Z287,Z287⟩,(R u7 Z1139 7),(R u37 (R u7 Z1973 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z486,Z3974,Z486,Z486⟩,Z1331,(R u101 Z2313 101),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z768,Z4072,Z768,Z768⟩,Z1582,Z2443,Z3439⟩,⟨(R Z913 u84 84),(R u43 Z1773 43),(R Z2646 u123 123),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z994 u28 28),Z1866,(R u37 Z2719 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3898,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1187,Z2064,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z632,Z4001,Z632,Z632⟩,Z1489,Z2351,Z3252⟩,⟨⟨(R Z807 u76 76),Z4100,(R Z807 u76 76),(R Z807 u76 76)⟩,Z1633,(R Z2487 u128 128),Z3510⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),(R u101 Z1895 101),Z2772⟩,⟨⟨Z386,Z3917,Z386,Z386⟩,(R u57 Z1242 57),(R (R Z2141 u44 44) u58 58),(R u124 Z3098 124)⟩,⟨⟨Z683,Z4021,Z683,Z683⟩,Z1536,Z2374,Z3323⟩,⟨⟨(R u65 Z856 65),Z4121,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2542,Z3564⟩⟩,⟨⟨⟨Z157,Z3792,Z157,Z157⟩,Z1115,(R u101 Z1934 101),Z2796⟩,⟨⟨(R u12 Z453 12),(R Z3960 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u124 Z2261 124),(R u121 Z3136 121)⟩,⟨⟨(R Z728 u11 11),Z4056,(R Z728 u11 11),(R Z728 u11 11)⟩,(R u27 Z1558 27),Z2406,Z3384⟩,⟨⟨Z882,Z4153,Z882,Z882⟩,Z1749,Z2594,Z3613⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3866,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1999 71) 101),(R u120 Z2839 120)⟩,⟨⟨(R Z490 u76 76),(R Z3980 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,(R Z1340 u122 122),Z2329,Z3192⟩,⟨⟨Z772,Z4078,Z772,Z772⟩,Z1594,(R Z2458 u44 44),Z3452⟩,⟨Z921,(R Z1817 u107 107),Z2657,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3721,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1025,Z1870,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z340 7),Z3902,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1199,(R u57 (R u43 Z2076 43) 57),(R u57 Z2925 57)⟩,⟨⟨(R Z647 u69 69),Z4005,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1497,Z2359,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u1 Z814 1),Z4104,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1638,(R u57 Z2497 57),Z3519⟩⟩,⟨⟨⟨Z87,Z3769,Z87,Z87⟩,Z1088,(R u101 Z1901 101),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z418 65),Z3921,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u27 Z1250 27) 57),Z2154,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z699,Z4025,Z699,Z699⟩,Z1540,Z2378,Z3331⟩,⟨⟨Z866,Z4129,Z866,Z866⟩,(R u101 (R u65 Z1698 65) 101),Z2560,Z3570⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3823,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1124,(R u101 Z1938 101),Z2804⟩,⟨⟨Z459,Z3965,Z459,Z459⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2276,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z740 71),Z4063,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1563,(R Z2430 u107 107),Z3390⟩,⟨⟨Z895,Z4161,Z895,Z895⟩,Z1754,(R Z2619 u59 59),Z3618⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1163 71),Z2026,Z2858⟩,⟨⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R Z3985 u84 84),(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2335,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u12 Z777 12),Z4082,(R u12 Z777 12),(R u12 Z777 12)⟩,(R Z1605 u91 91),Z2462,Z3463⟩,⟨(R u27 Z935 27),Z1831,(R u124 (R u120 Z2678 120) 124),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1046 u5 5),(R u37 Z1879 37),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z362 71),Z3908,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z661,Z4010,Z661,Z661⟩,Z1528,Z2366,Z3267⟩,⟨⟨Z833,Z4109,Z833,Z833⟩,Z1653,(R u121 Z2516 121),Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1101 u30 30),(R u37 Z1907 37),Z2786⟩,⟨⟨Z436,Z3927,Z436,Z436⟩,(R u121 Z1268 121),(R Z2166 u122 122),(R u57 Z3110 57)⟩,⟨⟨Z703,Z4032,Z703,Z703⟩,Z1544,(R u43 Z2383 43),Z3338⟩,⟨⟨Z873,Z4134,Z873,Z873⟩,Z1724,(R Z2566 u58 58),Z3577⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,Z1128,Z1957,Z2821⟩,⟨⟨Z476,Z3969,Z476,Z476⟩,Z1322,Z2299,Z3155⟩,⟨⟨Z758,Z4067,Z758,Z758⟩,(R u27 Z1571 27),Z2435,Z3433⟩,⟨Z908,Z1760,(R Z2641 u123 123),Z3635⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R u120 Z2049 120),(R u120 Z2891 120)⟩,⟨⟨Z599,(R Z3989 u84 84),Z599,Z599⟩,Z1447,Z2341,Z3220⟩,⟨⟨Z788,Z4086,Z788,Z788⟩,Z1616,Z2470,Z3477⟩,⟨Z971,(R Z1843 u44 44),(R u120 Z2685 120),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,Z1855,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z330 71),Z3885,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R u120 Z2056 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z621 u5 5),(R Z3997 u84 84),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1472 u30 30),Z2347,(R Z3236 u59 59)⟩,⟨⟨Z804,Z4093,Z804,Z804⟩,(R Z1630 u30 30),(R Z2484 u128 128),Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1058,(R u101 Z1890 101),Z2762⟩,⟨⟨(R u71 Z367 71),Z3914,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1229 u84 84),Z2135,(R u121 Z2943 121)⟩,⟨⟨Z679,Z4018,Z679,Z679⟩,Z1533,Z2371,Z3319⟩,⟨⟨(R u65 Z849 65),Z4118,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1658 u128 128),(R u121 Z2532 121),Z3547⟩⟩,⟨⟨⟨Z141,Z3787,Z141,Z141⟩,Z1109,(R u37 Z1913 37),(R u120 Z2793 120)⟩,⟨⟨Z446,Z3936,Z446,Z446⟩,(R Z1282 u91 91),(R (R (R u43 (R Z2193 u11 11) 43) u44 44) u59 59),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z714 7),Z4053,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u27 Z1554 27),(R u43 Z2394 43),Z3372⟩,⟨⟨Z879,Z4148,Z879,Z879⟩,Z1732,(R Z2591 u122 122),Z3596⟩⟩,⟨⟨⟨Z290,Z3841,Z290,Z290⟩,(R u7 Z1141 7),(R u37 (R u7 Z1974 7) 37),(R u120 Z2834 120)⟩,⟨⟨(R Z487 u76 76),Z3975,(R Z487 u76 76),(R Z487 u76 76)⟩,(R Z1336 u122 122),(R u101 Z2317 101),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨(R u12 Z769 12),Z4073,(R u12 Z769 12),(R u12 Z769 12)⟩,Z1583,Z2444,Z3445⟩,⟨(R Z914 u84 84),Z1788,Z2647,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z995 u28 28),Z1867,(R u101 Z2729 101)⟩,⟨⟨Z334,(R Z3899 u84 84),Z334,Z334⟩,Z1193,(R u57 (R u43 Z2067 43) 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z635,Z4002,Z635,Z635⟩,Z1494,Z2353,Z3253⟩,⟨⟨(R Z809 u76 76),Z4101,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1634,Z2488,Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1073 u69 69),(R u101 Z1896 101),Z2773⟩,⟨⟨Z387,Z3918,Z387,Z387⟩,(R u57 Z1244 57),(R (R Z2143 u44 44) u58 58),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z685,Z4022,Z685,Z685⟩,Z1537,Z2375,Z3324⟩,⟨⟨Z859,Z4122,Z859,Z859⟩,(R u37 (R u1 Z1677 1) 37),Z2547,Z3566⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3816,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1117,(R u101 Z1935 101),Z2797⟩,⟨⟨(R u12 Z454 12),Z3961,(R u12 Z454 12),(R u12 Z454 12)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u124 Z2263 124),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z733 71),Z4058,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u27 Z1559 27),Z2411,Z3385⟩,⟨⟨Z883,Z4156,Z883,Z883⟩,Z1750,(R Z2615 u59 59),Z3614⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),(R u101 (R u71 Z2000 71) 101),(R u120 Z2841 120)⟩,⟨⟨(R Z492 u76 76),(R Z3981 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2330,Z3193⟩,⟨⟨Z774,Z4079,Z774,Z774⟩,Z1595,Z2459,Z3454⟩,⟨(R u27 Z922 27),Z1818,Z2663,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u37 Z1873 37),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z341 7),Z3903,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1205 u56 56),(R u57 (R u43 Z2080 43) 57),(R u57 Z2926 57)⟩,⟨⟨(R Z651 u69 69),Z4006,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1498,Z2361,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u1 Z817 1),Z4105,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1643,(R u57 Z2499 57),Z3524⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,(R Z1097 u30 30),(R u101 (R Z1904 u69 69) 101),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z421 65),Z3922,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2156,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z700,Z4027,Z700,Z700⟩,Z1541,Z2379,Z3333⟩,⟨⟨Z868,Z4130,Z868,Z868⟩,(R u101 (R u65 Z1703 65) 101),(R Z2562 u58 58),Z3572⟩⟩,⟨⟨⟨Z164,Z3824,Z164,Z164⟩,Z1125,(R u101 Z1939 101),Z2806⟩,⟨⟨Z460,Z3966,Z460,Z460⟩,Z1315,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z745 71),Z4064,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u27 Z1564 27),Z2432,Z3401⟩,⟨⟨Z897,Z4167,Z897,Z897⟩,Z1755,(R Z2620 u59 59),Z3619⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3876,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1165 71),Z2029,(R u120 Z2886 120)⟩,⟨⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),(R Z3986 u84 84),(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2336,(R Z3209 u122 122)⟩,⟨⟨Z778,Z4083,Z778,Z778⟩,Z1606,Z2463,Z3465⟩,⟨Z940,(R Z1839 u44 44),(R u120 Z2679 120),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3749,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1047 u5 5),(R u37 Z1880 37),Z2748⟩,⟨⟨(R u71 Z363 71),Z3909,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1222,(R Z2112 u107 107),(R u121 Z2939 121)⟩,⟨⟨Z667,Z4011,Z667,Z667⟩,Z1529,Z2367,Z3268⟩,⟨⟨(R u65 Z840 65),Z4112,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1654 u128 128),(R u121 Z2519 121),Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1102 u30 30),(R u37 Z1908 37),Z2788⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,(R u121 Z1270 121),(R Z2167 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z704,Z4033,Z704,Z704⟩,Z1545,Z2385,Z3339⟩,⟨⟨Z875,Z4135,Z875,Z875⟩,Z1726,(R Z2567 u58 58),Z3578⟩⟩,⟨⟨⟨Z261,Z3835,Z261,Z261⟩,(R u7 Z1132 7),Z1958,Z2824⟩,⟨⟨Z483,Z3970,Z483,Z483⟩,Z1325,(R u101 Z2304 101),Z3158⟩,⟨⟨Z762,Z4068,Z762,Z762⟩,(R u27 Z1572 27),Z2437,Z3434⟩,⟨Z909,Z1761,(R Z2642 u123 123),Z3641⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R u120 Z2051 120),(R u120 Z2892 120)⟩,⟨⟨Z602,(R Z3990 u84 84),Z602,Z602⟩,(R Z1468 u30 30),Z2342,Z3221⟩,⟨⟨Z794,Z4089,Z794,Z794⟩,Z1626,Z2472,Z3479⟩,⟨Z973,(R Z1844 u44 44),(R u124 Z2687 124),Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
