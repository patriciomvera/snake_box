import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2475756 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138550679928886) (lf 155653) (lf 155653)) (lf 24741763391523) (lf 44535120453641) (lf 68726792429645)) (node (lf 385041) (lf 32438613270563) (lf 14430134419) (lf 1859795)) (node (lf 47832446984211) (lf 97318390276241) (lf 16980287693) (lf 3326217)) (node (lf 2214846487) (lf 12953542839) (lf 468429893160960036) (lf 3318163))) (node (node (node (lf 10000343173) (lf 117661971955796) (lf 10000343173) (lf 10000343173)) (lf 774711505958748292) (lf 8560226109437932765320) (lf 16980484269)) (node (lf 10805715085) (lf 59926672416811) (lf 531476438915366982) (lf 7986798679)) (node (lf 963870386419859607) (lf 12282388643) (lf 52232909938719) (lf 3277079)) (node (lf 18144022470681) (lf 864793395251757214) (lf 131407143297191) (lf 102264782405656))) (node (node (lf 40134926016521) (lf 100616656707747) (lf 15906513101) (lf 17114718439)) (node (lf 5570224147) (lf 1433647) (lf 123709622509769) (lf 8255266875)) (node (lf 7969714099905612644488) (lf 12282290327) (lf 1843297) (lf 3326251)) (node (lf 87046200935750735069642768) (lf 55531042054213) (lf 7047258153) (lf 116559507521576))) (node (node (lf 900812294115631236) (lf 216195324652584968) (lf 15101206729) (lf 974931)) (node (lf 10182981046450943836164) (lf 26941189365801) (lf 1794259) (lf 69826908110942)) (node (lf 120409073885339) (lf 12550824091) (lf 7181492323) (lf 3227975)) (node (lf 123708011454609) (lf 1026937276964864197) (lf 7315742819) (lf 1523770)))) (node (node (node (node (lf 1335429) (lf 117660227125306) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 468418346611163144) (lf 13429720636300764741676)) (node (lf 1433745) (lf 102816082665643) (lf 46734814781461) (lf 16980549861)) (node (lf 10256777044239291965458) (lf 11879686289) (lf 1135030266031145164) (lf 3211535)) (node (lf 6375596055) (lf 12953510063) (lf 9003074085041039229092) (lf 3309933))) (node (node (node (lf 11074117765) (lf 125358687682646) (lf 11074117765) (lf 11074117765)) (lf 1026915284316102788) (lf 181426532859980) (lf 130307497500845)) (node (lf 11879456905) (lf 59927477755949) (lf 119311441748167) (lf 17114783959)) (node (lf 13745371906056) (lf 1499191) (lf 12913288357932669026334) (lf 3326235)) (node (lf 53330676293663) (lf 1581121) (lf 8781695141208057757862) (lf 94568469331996))) (node (node (lf 9740205152083120300036) (lf 127005875314855) (lf 1941709) (lf 1144045712696983726)) (node (lf 14161191059) (lf 7449468971) (lf 123709622493337) (lf 68727664902204)) (node (lf 7969822190145161560200) (lf 9076626847213796245654) (lf 6510329888) (lf 3309873)) (node (lf 106113677910169) (lf 55531042021381) (lf 128108608659657) (lf 138549740404776))) (node (node (lf 9887797121270329483268) (lf 468400752277356552) (lf 1008921229187940496) (lf 1007667)) (node (lf 86321931657349) (lf 26941055115281) (lf 15101288661) (lf 3162371)) (node (lf 981886983952629915) (lf 35738222026797) (lf 15772459235) (lf 3244363)) (node (lf 2886000675) (lf 1630279) (lf 7449960491) (lf 1753174)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 88255274378863047984037892) (lf 114912455614601) (lf 15906726061)) (node (lf 2214731785) (lf 129205167038635) (lf 5704810516) (lf 2023543)) (node (lf 100615985504407) (lf 12953460881) (lf 1135030265628426396) (lf 3326223)) (node (lf 14966595743) (lf 17114341535) (lf 9003074085041038983332) (lf 3285391))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 15705260236) (lf 69826438324327)) (node (lf 14027202705) (lf 95119232770189) (lf 8191327264458147414166) (lf 16577650871)) (node (lf 84122774184073) (lf 64874877435926) (lf 140202833862871) (lf 3326241)) (node (lf 35736342732817) (lf 35738154827808) (lf 1908841) (lf 109961632350236))) (node (node (lf 110511187370117) (lf 819750800968704162) (lf 53331750395921) (lf 130857723298000)) (node (lf 15944596496403) (lf 1450159) (lf 1008925627905638552) (lf 16980549869)) (node (lf 50031738724379) (lf 106115288604825) (lf 15101321425) (lf 3277117)) (node (lf 106113677893785) (lf 125907840344261) (lf 128108608430249) (lf 105564659515436))) (node (node (lf 112710479126669) (lf 6789194545579406164104) (lf 5704933395) (lf 549504032302579762)) (node (lf 954848892909928580) (lf 11215908654132681342992) (lf 14698586269) (lf 3252619)) (node (lf 144131132739452940) (lf 68723570860077) (lf 15772442787) (lf 3178833)) (node (lf 11476967587) (lf 179227241136199) (lf 15906726059) (lf 2064508)))) (node (node (node (node (lf 4630683653) (lf 116561655005256) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 119310502109321) (lf 16980484325)) (node (lf 5436088337) (lf 1053937981860438178) (lf 14295802005) (lf 974903)) (node (lf 118208171532435) (lf 3691405331) (lf 69825498701911) (lf 3277077)) (node (lf 1302679) (lf 17114292399) (lf 4353927054535982596134) (lf 3187075))) (node (node (lf 40133852209157) (lf 30239724199971) (lf 7315497029) (lf 1648386740300103726)) (node (lf 3422724115) (lf 8707655931444491223180) (lf 9076798001593970114710) (lf 8389615675)) (node (lf 119309428007061) (lf 101717107957927) (lf 122610245099679) (lf 3326245)) (node (lf 53328528744465) (lf 106115221553312) (lf 7047274569) (lf 1376296))) (node (node (lf 110512261177481) (lf 26940786663461) (lf 14027432137) (lf 130857454665904)) (node (lf 46731190542357) (lf 1433767) (lf 6376087635) (lf 572024230805094494)) (node (lf 87421711769747) (lf 1531963) (lf 1859683) (lf 3178821)) (node (lf 123708011454621) (lf 125907571875973) (lf 15638012073) (lf 125355869110316))) (node (node (lf 918820095555379332) (lf 8560118009301034123400) (lf 14430150867) (lf 2007219)) (node (lf 30238650343447) (lf 106114751783081) (lf 15101239453) (lf 3326211)) (node (lf 10537312397) (lf 68723839311901) (lf 59930162520101) (lf 3277139)) (node (lf 15235080355) (lf 15436792007) (lf 1941613) (lf 109963377180726))))) (node (node (node (node (node (lf 286739) (lf 105565599039546) (lf 286739) (lf 286739)) (lf 55528088969251) (lf 44535120437257) (lf 68726792429613)) (node (lf 385055) (lf 58827831877675) (lf 14698569875) (lf 1859763)) (node (lf 47832447049751) (lf 11879686313) (lf 14295867549) (lf 3178765)) (node (lf 6375612447) (lf 12953542831) (lf 486445941139210276) (lf 3342687))) (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (lf 1026915284316102818) (lf 8560262138234951729288) (lf 15906480301)) (node (lf 11879456909) (lf 33538124898341) (lf 531476438915366934) (lf 7986798647)) (node (lf 963870386419851410) (lf 12282388627) (lf 69825364451359) (lf 3326231)) (node (lf 35736342749213) (lf 1144019870952046750) (lf 135805189808295) (lf 116558433779736))) (node (node (lf 40134926082057) (lf 127004935774371) (lf 1679557) (lf 16040911023)) (node (lf 3025491222364862709779) (lf 3288719403) (lf 123709622509721) (lf 8255135803)) (node (lf 7969822190145161576596) (lf 16577388711) (lf 53332689952801) (lf 3178801)) (node (lf 88521357631641) (lf 46734143692805) (lf 57731139051561) (lf 117659019165736))) (node (node (lf 24740957888517) (lf 468400752277372964) (lf 123709085524113) (lf 974899)) (node (lf 86321931657363) (lf 35737416622125) (lf 1794203) (lf 572024230805094494)) (node (lf 102815008776339) (lf 12550758555) (lf 6913024035) (lf 3342663)) (node (lf 8265006124671624773776) (lf 954875284611965060) (lf 7315742763) (lf 1572928)))) (node (node (node (node (lf 1335443) (lf 125356808634426) (lf 1335443) (lf 1335443)) (lf 55528088969221) (lf 468418346611146760) (lf 13429788191944845393964)) (node (lf 1433759) (lf 129204361732267) (lf 5704925252) (lf 16980549845)) (node (lf 87421443301523) (lf 106114751733905) (lf 1008926177527169180) (lf 3244303)) (node (lf 423355959239458838) (lf 12953510047) (lf 8707908163813707907236) (lf 3162479))) (node (node (node (lf 13221601413) (lf 126458199326806) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 1794253) (lf 139104127393965)) (node (lf 14026940553) (lf 59927477723173) (lf 122610110881991) (lf 17114783927)) (node (lf 17593863946248) (lf 30239992635415) (lf 12913288357382577635358) (lf 3178785)) (node (lf 18143888220177) (lf 35738221944865) (lf 9076843046387410583718) (lf 1277980))) (node (node (lf 84122371432581) (lf 100617059360931) (lf 1679501) (lf 16040960233)) (node (lf 10403111059) (lf 7449468967) (lf 119311307448473) (lf 8389607484)) (node (lf 1269787) (lf 106115288719529) (lf 53332622835744) (lf 3178813)) (node (lf 123705863954585) (lf 11953868503918762827780) (lf 128108608659625) (lf 1409068))) (node (node (lf 86321394720901) (lf 92919941079177) (lf 1728595) (lf 811091)) (node (lf 117108525703317) (lf 35737416605713) (lf 16980386011) (lf 3187075)) (node (lf 981886983952621714) (lf 35738222026781) (lf 15369789603) (lf 3260747)) (node (lf 3422871587) (lf 56630687899719) (lf 4501501009324950700074) (lf 1835104)))) (node (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (lf 95119098552483) (lf 128107668906183) (lf 139104127639781)) (node (lf 3288473609) (lf 129205167055019) (lf 14564368595) (lf 1040503)) (node (lf 118208171548823) (lf 1466419) (lf 1826911) (lf 3178773)) (node (lf 10671579287) (lf 12550856879) (lf 1892455) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 138553766936676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 1679437) (lf 69826438324271)) (node (lf 7674638256168252833928) (lf 130303739076749) (lf 9076798002144061571222) (lf 8523849851)) (node (lf 101715094462613) (lf 531454995955236886) (lf 123710025162911) (lf 3178789)) (node (lf 53328528777233) (lf 4362469408) (lf 7047274597) (lf 117658213859356))) (node (node (lf 110512261111941) (lf 1035923583082487970) (lf 53331750363153) (lf 130857723297968)) (node (lf 46730922074131) (lf 11745452199) (lf 977398781112287384) (lf 16980541676)) (node (lf 10404368998033204142098) (lf 105565532897448) (lf 15101272273) (lf 3309885)) (node (lf 123705863938201) (lf 112713432342661) (lf 15638241481) (lf 109962706092076))) (node (node (lf 95118293049477) (lf 8560118009301034123428) (lf 6107619411) (lf 2023669)) (node (lf 1237015) (lf 97318524526761) (lf 16980336797) (lf 3260675)) (node (lf 270233571774644244) (lf 68723570860061) (lf 1053968771944571042) (lf 3211601)) (node (lf 15235063971) (lf 127008023060679) (lf 16040943787) (lf 2080894)))) (node (node (node (node (lf 4630814725) (lf 125357748158536) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 128107668971721) (lf 15906676941)) (node (lf 5436219409) (lf 1053944579064430763) (lf 9002984002601856041108) (lf 8523800679)) (node (lf 118209782145171) (lf 3959840803) (lf 53332690001951) (lf 3326229)) (node (lf 14966579351) (lf 17114292383) (lf 4353900032388126785574) (lf 3219847))) (node (node (lf 40134925950981) (lf 56628540137507) (lf 486432745389064204) (lf 16040943847)) (node (lf 5570207763) (lf 1062946280693907596) (lf 123709622509781) (lf 8523833451)) (node (lf 119309428072601) (lf 12416639143) (lf 1008928926708973726) (lf 3211559)) (node (lf 53330676293657) (lf 1613893) (lf 7047274537) (lf 100066832859176))) (node (node (lf 110512261243017) (lf 22542605918217) (lf 15101206733) (lf 129757943038128)) (node (lf 46730922074117) (lf 16040452263) (lf 8255168603) (lf 69827176611950)) (node (lf 102815008792731) (lf 549472143847866410) (lf 6913040483) (lf 3227973)) (node (lf 106113677861009) (lf 125908377247941) (lf 1049465172316979368) (lf 126455380754476))) (node (node (lf 918828891648401540) (lf 8560118009301034107016) (lf 14698586323) (lf 2023651)) (node (lf 47830836387863) (lf 11879702697) (lf 16980385997) (lf 3350935)) (node (lf 720662262378037388) (lf 68723570745373) (lf 59930162274341) (lf 3162463)) (node (lf 15235113123) (lf 1646665) (lf 68726792478821) (lf 116560447045686))))) (node (node (node (node (node (lf 141839281831940) (lf 109963645616186) (lf 141839281831940) (lf 141839281831940)) (lf 55528357404707) (lf 468418346611163204) (lf 59930162339885)) (node (lf 148437157003280) (lf 10994736874783114616866) (lf 981902380739747986) (lf 1728691)) (node (lf 10256632915856673923090) (lf 106114751766673) (lf 16980287645) (lf 3195149)) (node (lf 2080595991) (lf 12953542815) (lf 125909316706469) (lf 3195235))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 1026913085091496068) (lf 8560262142083443769480) (lf 139104127590605)) (node (lf 14026940557) (lf 33538393350181) (lf 531472590289027094) (lf 7986667575)) (node (lf 1253401) (lf 12550824099) (lf 69825364418591) (lf 3195163)) (node (lf 35736342749209) (lf 1144019870683611294) (lf 9076870068535266394310) (lf 138548666662936))) (node (node (lf 9740061028098951421956) (lf 100617059377319) (lf 15906480325) (lf 17114718383)) (node (lf 10134659219) (lf 3288719399) (lf 119311441666201) (lf 2072701)) (node (lf 7969822186296669536392) (lf 16577388695) (lf 6510329936) (lf 3211569)) (node (lf 106113677910173) (lf 55530236715013) (lf 7047028777) (lf 125355600674856))) (node (node (lf 42334217805837) (lf 468396903785332744) (lf 14027399313) (lf 1007715)) (node (lf 117108257235091) (lf 35737416622121) (lf 14967070931) (lf 17114718431)) (node (lf 120409073868947) (lf 102816351084699) (lf 13060772241828668530722) (lf 3162443)) (node (lf 1335331) (lf 1026932878649892996) (lf 7449960547) (lf 1638472)))) (node (node (node (node (lf 10872832132) (lf 126456320278586) (lf 10872832132) (lf 10872832132)) (lf 55528357404677) (lf 110514274869385) (lf 15906726117)) (node (lf 11678236816) (lf 102815948431523) (lf 5704925204) (lf 16443547861)) (node (lf 100615582834835) (lf 12953460905) (lf 1135030266031145116) (lf 3260687)) (node (lf 10805829783) (lf 17114341559) (lf 9003056068993060733092) (lf 3211631))) (node (node (node (lf 11074183301) (lf 138552827412566) (lf 11074183301) (lf 11074183301)) (lf 25841275035683) (lf 1925325) (lf 9298226494919463764140)) (node (lf 11879587985) (lf 59927477723149) (lf 122609976533143) (lf 16577781975)) (node (lf 17593863929864) (lf 30239925518358) (lf 123710025195735) (lf 3277089)) (node (lf 35736342732825) (lf 4362567728) (lf 9076870068535266164902) (lf 100066027552796))) (node (node (lf 92918464454789) (lf 127005875298467) (lf 1712209) (lf 16040960209)) (node (lf 7748434236364146507923) (lf 11879702699) (lf 123709622395033) (lf 68727664902204)) (node (lf 32437673631771) (lf 106115288719513) (lf 6510215200) (lf 3195197)) (node (lf 123708011454623) (lf 11953940561512800755716) (lf 15638257865) (lf 100067101294636))) (node (node (lf 95117487743109) (lf 101716168335497) (lf 5839167571) (lf 811059)) (node (lf 117108257235077) (lf 35737416572945) (lf 15101288605) (lf 3195139)) (node (lf 1286173) (lf 68723839311931) (lf 15772475619) (lf 3293515)) (node (lf 3615787041520735256611) (lf 179226167279687) (lf 16040960235) (lf 1867876)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 125905424130211) (lf 119310502125705) (lf 130307900350637)) (node (lf 5435957257) (lf 129205167022243) (lf 117112149942421) (lf 974951)) (node (lf 118209782161559) (lf 3959873587) (lf 53332690034775) (lf 3195157)) (node (lf 1302683) (lf 12550856863) (lf 61029808136231) (lf 3342703))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 5436448837) (lf 69826438291503)) (node (lf 1204243) (lf 792728653582860428) (lf 9076770979996205891734) (lf 8389615723)) (node (lf 119307280507029) (lf 64874877337622) (lf 140202833862815) (lf 3260709)) (node (lf 53330676293661) (lf 35738154827808) (lf 57731273498697) (lf 125354795368476))) (node (node (lf 92919001391241) (lf 1035927981531652258) (lf 1513254010118275088) (lf 1071986469257216176)) (node (lf 46731190509587) (lf 1433771) (lf 1008925627771322520) (lf 2089087)) (node (lf 10404369013426501156891) (lf 105565532897432) (lf 15101206689) (lf 3326269)) (node (lf 106113677893777) (lf 125908377215173) (lf 15638241449) (lf 116559775957036))) (node (node (lf 112710479093893) (lf 8560081976655523119240) (lf 5839151123) (lf 2007267)) (node (lf 30238247673875) (lf 106114751783085) (lf 15101239501) (lf 3285391)) (node (lf 10537361557) (lf 35738221912093) (lf 1876069) (lf 3342673)) (node (lf 11476983971) (lf 14362935495) (lf 15772442795) (lf 102266795671606)))) (node (node (node (node (lf 2508919334607006007301) (lf 126457259802696) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 125905424130181) (lf 8560262142083443769540) (lf 15906676909)) (node (lf 2951695242168969035784) (lf 1053944579064422562) (lf 1761367) (lf 8523800663)) (node (lf 118209782210711) (lf 3959840787) (lf 69825498701855) (lf 3211543)) (node (lf 1826975) (lf 17114259631) (lf 4353927054535982366758) (lf 1245208))) (node (node (lf 22541666230281) (lf 56628540203047) (lf 14027432133) (lf 17114718443)) (node (lf 1812127763) (lf 1062944631225090188) (lf 119311441764553) (lf 8523833435)) (node (lf 119309428007049) (lf 12416639127) (lf 1144037465621479582) (lf 3227943)) (node (lf 53330676293649) (lf 46734412161093) (lf 57731273269289) (lf 105564391079976))) (node (node (lf 756688309946753156) (lf 57727112241161) (lf 123709085556881) (lf 1007735)) (node (lf 46731190509573) (lf 1958063) (lf 6376087579) (lf 69827176611934)) (node (lf 102814874558611) (lf 549472143847866394) (lf 7181475939) (lf 3342661)) (node (lf 123705863905425) (lf 125907840311429) (lf 1925227) (lf 138550008840236))) (node (node (lf 918828892453707908) (lf 1400875) (lf 14295916691) (lf 2023635)) (node (lf 47832447000599) (lf 12953460911) (lf 15101173917) (lf 3211529)) (node (lf 1302559) (lf 11658630518499585654812) (lf 486445941139456068) (lf 3211615)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 59930565189677) (lf 117659958689846))))) (node (node (node (node (node (lf 1204357) (lf 116560715481146) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 468414498119122952) (lf 68726792233005)) (node (lf 1302673) (lf 96218878664867) (lf 1744981) (lf 1108019663920054450)) (node (lf 10256777031044749778962) (lf 12953460909) (lf 16980222109) (lf 3162383)) (node (lf 6375596059) (lf 17114341563) (lf 9003074085041039229124) (lf 3178861))) (node (node (node (lf 10000375941) (lf 138552693194836) (lf 10000375941) (lf 10000375941)) (lf 1026915284114751620) (lf 8560262142083443753096) (lf 139104127590573)) (node (lf 10805715081) (lf 59926672416805) (lf 531476438915268630) (lf 17114783975)) (node (lf 17593863946260) (lf 12550824083) (lf 12913153249393756520478) (lf 3277083)) (node (lf 53328528793625) (lf 1144016572148727966) (lf 9076870068535266394278) (lf 92369446043676))) (node (node (lf 9740205143287027277828) (lf 127005338443943) (lf 13758931085) (lf 140203773485287)) (node (lf 10403094675) (lf 7449485359) (lf 123709622493385) (lf 8389607532)) (node (lf 7969822190145161576584) (lf 135801968320663) (lf 53332622835744) (lf 3260721)) (node (lf 123705863954589) (lf 55531042086981) (lf 15638257893) (lf 126455112319016))) (node (node (lf 9887797112474236461060) (lf 468400752277372936) (lf 15101206673) (lf 1007699)) (node (lf 117108525670547) (lf 35737416605737) (lf 14967070875) (lf 140204243271902)) (node (lf 981871590655615122) (lf 102816283967642) (lf 15504023779) (lf 3195211)) (node (lf 2617548835) (lf 1026937276964839556) (lf 8255299691) (lf 1736788)))) (node (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (lf 10773096719422698307588) (lf 128107132035271) (lf 16980484331)) (node (lf 1187857) (lf 129204227498147) (lf 46734747664404) (lf 138554908639444)) (node (lf 118207768879251) (lf 11879653521) (lf 1135030266031079580) (lf 3293455)) (node (lf 1319071) (lf 17114341551) (lf 9003074083391570215076) (lf 3244399))) (node (node (node (lf 13221666949) (lf 139652339056726) (lf 13221666949) (lf 13221666949)) (lf 30239321546787) (lf 1925339) (lf 1957999)) (node (lf 14027071633) (lf 3984766962290204688396) (lf 9076798002144061571270) (lf 16577781943)) (node (lf 88520954929301) (lf 64874877435942) (lf 140202833862875) (lf 3293473)) (node (lf 53328528777241) (lf 4362567712) (lf 9076870067985174806694) (lf 102265050841116))) (node (node (lf 92919001325701) (lf 127005875364007) (lf 53331750395977) (lf 16040960177)) (node (lf 1220629) (lf 11879702695) (lf 1008925627905638600) (lf 8389492796)) (node (lf 32437539397651) (lf 101717107875993) (lf 15101321433) (lf 3244349)) (node (lf 88521223381137) (lf 117111747322053) (lf 15638257833) (lf 102266124582956))) (node (node (lf 95118293082253) (lf 128105521160357) (lf 6107603027) (lf 679987)) (node (lf 117108525670533) (lf 11215841098488869093392) (lf 16980336853) (lf 3227907)) (node (lf 33537319477269) (lf 33539064438813) (lf 15504007331) (lf 3342667)) (node (lf 11208532131) (lf 179227241021511) (lf 15906726115) (lf 1884262)))) (node (node (node (node (lf 2483200005) (lf 139650862661696) (lf 2483200005) (lf 2483200005)) (lf 125905692565667) (lf 128106595147913) (lf 139104127639725)) (node (lf 3288604689) (lf 837765199746654370) (lf 16443449557) (lf 974935)) (node (lf 100615985488019) (lf 3691405347) (lf 69825498701915) (lf 3227925)) (node (lf 14966579355) (lf 17114292407) (lf 4353927054535982596166) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 139653412798566) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 7315529805) (lf 1648378493627318318)) (node (lf 1543675923) (lf 1062946280693907620) (lf 9076798002144061472918) (lf 8389615707)) (node (lf 119307817394327) (lf 531454995955236886) (lf 140202699612375) (lf 3309861)) (node (lf 35736342700049) (lf 12953526449) (lf 57731273498665) (lf 126454307012636))) (node (node (lf 110511187435657) (lf 1384489) (lf 1513262256791060496) (lf 130857723101360)) (node (lf 15944596496389) (lf 16040452267) (lf 1794139) (lf 69827243663455)) (node (lf 10404369013426501148690) (lf 101717040758936) (lf 1013431976446263456) (lf 3350935)) (node (lf 123705863938193) (lf 117111478853765) (lf 128108474212521) (lf 117659287601196))) (node (node (lf 112711552966797) (lf 8560118005452542083208) (lf 12470404365078758055954) (lf 2007251)) (node (lf 47830433718291) (lf 11879702701) (lf 16980386005) (lf 3293443)) (node (lf 10537361549) (lf 68723839311917) (lf 59930162520133) (lf 3227987)) (node (lf 12013854883) (lf 15436677319) (lf 1071986469458690218) (lf 105565330604086)))) (node (node (node (node (lf 9463472261) (lf 138551887888456) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 7969930299079227113608) (lf 16980484301)) (node (lf 9731940489) (lf 1417261) (lf 52232641372183) (lf 8523800631)) (node (lf 819742003801809042) (lf 12550856883) (lf 69825364451415) (lf 3227927)) (node (lf 1318945) (lf 17114259615) (lf 127008828350631) (lf 100065759117336))) (node (node (lf 40133852274697) (lf 10846928735012546469922) (lf 1712333) (lf 16040943791)) (node (lf 3422740499) (lf 1062946280693858444) (lf 119311441764505) (lf 8523833403)) (node (lf 6789122479188201341064) (lf 12282388647) (lf 1144036915530088606) (lf 3309863)) (node (lf 87045020344130017658339344) (lf 55530505183301) (lf 7047258185) (lf 109962437656616))) (node (node (lf 900803498022609028) (lf 26940786647049) (lf 14027432081) (lf 974947)) (node (lf 10182728842672787832836) (lf 1450033) (lf 1827035) (lf 69827176546398)) (node (lf 120407060603027) (lf 549471593488007194) (lf 6778806307) (lf 3211591)) (node (lf 123708011454617) (lf 125908377182341) (lf 7449976939) (lf 1490998))) (node (node (lf 253969) (lf 32438747504683) (lf 14698602707) (lf 2023603)) (node (lf 30238650327059) (lf 106114751766697) (lf 16980385949) (lf 3227913)) (node (lf 2214846491) (lf 11658900734477227884572) (lf 486445941139456036) (lf 3277151)) (node (lf 1351717) (lf 40136939708425) (lf 68726792478765) (lf 125356540198966))))))
set_option maxRecDepth 524288 in
private def p2475756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d616b8980818f05d406349f58ab616624f9c95f0d9527c635683f30b4927be23680fd0945258e1f9896293db1c84386c70d010923e600288f90e3927ae2388670910b10a4442877c8ddb1bb400249e9809a09c24f3c23704c9279604a826893c70a3c15b49e18c5e1662453c3c10b0502b605688a693bf15ac0fe49dd8cda15fa4edc30905ee0232434c05710d1276614781fc93af144c36e4767885218dc3b3879b0f191d1e3a387910e59275602a89910292112c013807c93a7112422582ba93a3045425849cf887e112432b49cd8c3a16420fbc1f70d0d272e1ab83b89393149428f8886938f122424549c58a2615124e1c6410ca51cae3958084938308bc0f649bf8c5e16ba4dec085037e1cae38387990e5526ee30e821b0b2112de3178652896312c433e84b693731ab41f984b6936f03cc0a149b58dd61d62386c7910e19127e24f859a93671a5c34c87fc90d3119443449b180de05ea4d7c5cd0c8219624d6c351077126ae01a8424935311b424549a783320332244c66b091216022c5c21b0ace162a4d2c1150965268e31786589343196432d899f889217b4218499d8c5e1b6a4cdc4e109be12ba4ccc0f3094521be1c5838901191f1e43785c50b721f1a437c86f0f7d0be618582f8932f0e741cf808c932b04540a3499388da0fac252499180aa02ca4c7c6730dcd2636365898b8cce122a2c8c5910cea162a4c4c46d0949261e21785088a23174c2c3450d8a2210ac286491780a6245a4c2c6b30d95260e0798513096526062f9829892ff0a340fe497d8ce619d412386430b4d25ee187805904f125e62398515094125de35986dc8dd31e64374800492eb19ac250475b8f2e1d6a4b9c05b04f125c61dd848a92df03cc252412981ea04a237fc7970dfd25b60bd84e1089614224b5c4b5096e11fc29e476f8ede10a24b4c5f90d9d259e2298408914b0d2416c88a4882b19cc33b84b3082a12e24b2c3c1091d258e02d842292c315842b1884e92bf199c246495d81f203d437849438782250a4adc0fd0d4a0cc24acc3eb0b350bd618282f50119255e0d7854c8e131c2404249558ab6165a4a9c10f019925460da83b4929f11b4246494d8b8e16224a5c0d9127125261f485a4928f046c1a447698ed210a24a2c1ad075d250e2ad857c9283045425a493f8376049a491c0cb124524f62c0866b091d24ee1e08490927306bc49a49378776124249ac043025924ce2e5858892630c3432d492f8bb2196a496c3db0b1d1dae1b483ac8deb10a437a876a925708ac2cd492984660cba493c2370b35249616981f50539248e0c9816a9243244410e82770b121634222802507c521c60e58870923f04541a4491d8ace1ab41f985c90b55218e351886290cb0ee41c88864892b12541f1491b8afe199436449198b6e08dc1314229846e16f413242238446002411440c7818e138c0b34917843a09da48ac191015a0232489c56707aa17242c649118d1a08741ef858c921f044c259490d8c7a242e3078650921318ec2b685a485f70bec04649078d661b1a482c60d120715a42c3490181da126a47fc05107ae108a17ec31105fa02323b2c46501191bae3758765085123f608a83f3096923ee2ad857e91f31e6c37648f787f217441fa48f58d661b22479c3f3116e1a042d548f1812602441d9425b84b6079c11f48ef8bbe17942be48ed832e139c29e48eb88da128a370c407012a101236fc6e10cba1b7a474c6bf06b5239e33186690db9239634f833091c719a436548e187260e5404648df85b209e246ec3d50b0d236e1f984b891b3188415b48d78ece10a2407c369101d23561cc839b0119234e146836691530e0c45448d18a321b72461c18f1185233e179808c919b1ac43f448cb871e0e4404648c984f207bc13d48c7848a0232462c303043609ea461c2d50119230610a8276917f159c2c348bd8c32162245dc3030c42196a45cc24904ed22de1f986ad096922d635988b38c061b22458c6b90d9522be0c783b8915b1a341ea858c91570904190834891530e1404648a785a222960c7808c85f30be404648a38c421b4a450c425084610f41f348938d1a1a042b5889309351c963cd8724913f0c0c18687d0913b086c2eb82749137132c072814491330d443f1489788c2109244ac55b0b661602449c0e500192246236848e911f11f4066488d861a194a445c5d30fd922261868658910f02142148709110b1e6c3b3488388f212d2440c1b50a9121fe28c854890fb06b41da487b88f212ca43cc2370b3121de30e8309057e029432d487589fa13b4218487388f212ba438c1dd011921be2dd881c909b0e34426486d806a04aa435c06f057d1c463b186fb810a1bec388486980de02ca433c1f504a921960ea808c90c708dc197484d86a20e44186808d00aa2132420c6a31081218630e858890bf0afc15d81f1053921760dd83ae90b706d41d7448389061a1a42cc55b10af08242bf46f1800a0214376879b0e111bbe00286f10ddd215623f84b890a713bc280843090a30f1c427c00508521bbc3cb8768909b09e413d81ef04a91be600286fb0df1212e35c836d0d911d0e04282ef0e0e1e643a1484986c60aea0ebc1d7038e0232423c5cf049209e2422c8051016201c421c3c10915210611b8599107f19b4197483d8206146c41dc4a30cde0cc241cc5150a91) (q (ReplayFast.packedGroup 6 0x1d925acc50708612bc61f98af096af14c437348dd8d1a23725aac6410d4e06743734b538606194a5a8c6b50bfe1b225a7c1b902551bc6119822f0de12d3635180fd07d60ccc5a5c66f09492d262fd8203109d2d1e35180fd13252d1606980db0dd92d0e35b86ca96830bb40de83b4967f146c28a8886967b144c56f4b3b966615f2077c021005a09da073c0e701de003259cc1af0a912cde05b8104966b12cc1a482d9033a0e8a599c6650d8d2cc61bb83ac965f031408f4b2d88860f9a58cc4b1033a25aa381cb190b0d019e383870300cd2c9e35d8b26965711b42504b2991ce0cba593c6bd110d2c963a6837e964719ac2cb4b218ada1a1a58fc0ed093600940a24b1d87ae240258dc3bb0c321642330c66f0cc2281258cc03107c52c5e1f58596962b06ec1d94b138da6214e3078852924f0fac4934b118c321b4a587c4430b212b7e56f86e6961b159c2d54b0b81e6144c42648bd8baa22f2584c4cb09352c1e0d483ae960b0db43f04b03828e05140e780f096031d7c1f64aff85a607d414c42fb861e0bea57ec3ed15f71d843b447118b32165c11a87109307049c4c185488e231c441f64af988c2109a57bc03701ae04b257ac6690db52b262fe8ac895e711cc23a884e95e31ac408a888295df0a540fe4aed86420c8c00645218ed2148437b4aeb862e0c643764ae981fa0cd2493c5bd124e19b443149278d46249a573c68d07aa1634572c6750d02126a571c5190a892b8611b826695bf18bc2cb4add8d3a146436c4a338d3a128451986d895b70ba44ae4ad98c06215a56bc2db04a12b562be866b0915178e1ae80bd06b60d742f181530e521dba569c0d9035a24d22f2c5e50ce12b4630d860d08612b3e1b88984959b033c4484acb8c5e1b62564c55d10ad2b1e31f8656958b06040c4854882ff05fc1d7478b86361e2a561c31d13d52b0616582c704c52afe35c83730d9505fe0bf835c957b0b1c3b34abb8aba15f255cc5610ce124a618a8928956f0c5407c8330956b19ac2cd4ab38c7a1b9a2afc7690abe1bba558c5cd155f1abc2b7824d0b4d2a2e1e4820b12791d2618a835e85e31c2404286ed0e920bc45454aad821204aa555c31510c52aa63a482f0954f18243c4c4290f112a9628b8976954711bc2454aa18c661b6a54fc2ed036e0ed254ec1a701f204aa54dc18506b92a660218408952f24d40968491006e0f32537c55f14dd24de2fc89370b1d2a562b385c90b112a4e01f812c91b71ab446d4a05865e28141984a918ad6163a547c5d307c52a360398032951709a40f3826695130b9c3ee4a87835e049a542c2cb04cd2a0e31785f695030ba41344a7f807a06ac0964a7d8c821fba53dc6890fd929e630c87ec94ef1a5c4754a758b821fb2539c76b0f9529c634c87de94df080c2bf4a6d807a06dc0964a6b83661532534c36b10b5299e131801304cd2996021826494c7158c2cd4a61886a124252fc0050ea5297621c849094b700dc00d826894b328e4386877f129e149a52bc4350a9928464318a1094ab06941d74a5385ca0eb2528c77d0a4d293e17681b7076529360d28189024d23e647c810894971afc0c486dc9493060c36e4a47923a1fba520c31b1481291635f8a438a3a1b72520c2030abe12243384a3f877600ca51ec62f0b4d26fe11589be947709642c04a3988de1232288c3d10a2128de1e885c90b0d28d61dc838b05e928ce1f4862f0b4928c622a86eb0ee128be3128613086128b606c848c94570b641294a298d7e2342513c3c10b012896229844f1439234634e88d094471a8c510c2370b6e287e2ad859a943b145c28e8886943700f40dc812c94330a042b181ec942f00dc13240c388e203d40614a158c3e10c2509c471091918ae31586170861284635f86db06be0b242f48a0f810a1e4c31b4a0d896611fc2184a0b87d212c2504c3f30b4a281e34084ae8ed70b9c3b54a05846608bc4ae4a0387861242500c22f040209924ffc71107e127f6104826893f71a7c19741938326032c09149f980de0ad24fbc6fb0f0527be323856d0bed233e18088ce93030c7c1468213048207f433d834902220e4c0468055060209c24a9c0e5021a042c09f839311af0154046484d896212cc35683f68f371a342b486868e670c9c399479980ae1194059479781ca254a3c8c04d01651e2e2af867082c71a342c7410b864e11f4085816301991e1619283668b5b052409f84bf024516a62d4867b0b591e0614884308e670c9400642118dd21bbc39987690c0208423bdc61108611de61c7884c8eaf1a944f74495805e12523aac7570ea91d063ab87408e731d5c39c47318eae1cc2394c7570e511c8e3ab87228e371d5c38d47018eae1c02214c781085102163c08084800b1e04002472f8f021cba379c7910de51cd63c8873488ef1e5c23b473d8f2e1cf238fc7970e3d1c5e3cb87168ec31e5c3b045658f3615923bbc79b11ad1bb63cd86ec8e9b1e6c3a647158f361c52382c79b0e091c1e3cc87068edb1e643c5470f8f321dea2b2c7850ac911de3bb84768e171de423b44298eda10a2042c70f01091c1e38380848def1c2c04240058dee0012379c6f3000920f6352883c90b316dc42c48f38d5a23ca4bdc5d912f5162e2e5858a91ff132c47f48fb8b6623ea472c31511c923162ea88c492fb173c4be49138d1a244a433c2d310cd) (ReplayFast.packedGroup 6 0x1b840224b1f822a12fc58f800c993b11e425985130a91326e074804b039e050264cc3bb0caa113420249018d1a240264bc86911c1325600483e299270d3c12480ef15da0d22480c3df120126be23289ae99230c4432d4c8f87be087c0b14c8d83b607240464b538b9e2d4a546c0e91519235e0a181490226235a645c1cf0119322632e86ca908f0bec42348698612073c4344c878ca232160588652990703a40064c81849a16aa460c2411181078e04481e298ff012c0a44bab80ae2eaa63ec05701192eae0e7814881df013c1a7824906922eac07780ad027d31ee0278b8b028a02b4016827098f3177c55e482f905e1a6c34e882a91ef16bc47b85a698ef173c32085a88b1f184c2c74bab84922eac5764c758bf215f2639cc6b0b1931c62e285c1103531be21c86c698db11542a24c6b87b610c2634c1af0259319e2b586868c530f6c314859098cb17343284c6381e604aa630c31f0d0d20de30f84590ca120be41b86a1105d317e0f7825098bb19042d347838f0614aa430c21b0ace218262dc5670c3a237262cc17b09c605aa5e2c8ed0965245e2e58567170a245c5e24c57815602c413c4c55814e0172629c56d17cd31462408c3c989f0c7c1a44737800a1cdc1074c4d87d61282625c6f30e320382030c16f0a91007e0bd801f00c131260b7848c988f14644404c4583ea0942621c37b130931060868348987f19ec0fe4a07940e16ba61ec15d067a033261dc1bd0df530e61e0898c986f08dc1964bf984322fe261ac4bf10e530ce33986d2986303cc25c4c2f81e60cb2616c6b906e21b22615c2eb110d30a63bb82e3184f0bac3844c258daa0e92611c31901ea0cca4fdc31513f530862798430983f2edc60ec3930119306e3f685c10f71234e4ed82ba866b19a4197432d866a198c19647858012234c146878518261fb260cc39513b60a3400488d30f0a300260bc69d0fd1197e336865f065d3056121897e856b0aec15a85f903fe15fa609c21718120af2608c325051a0d9c0ca87850012234c607c9db180124b610b86291259303635988d09817302c1d94c098c2a3022605c1bb0f391e16146800911a60c9403b806f086222a446a85710f0a065447083a517020b7415985f6981318a42184c0788921b4a4b3c04112cd261e216898691a7058439988d2980b036c5454a1381a6284a601cafd0b2d279604d89e48883196422086529803188c15d4bff8a2625da5fec63d0cad2de61e08b7897f7056c0bd4bf980e60afa5fbc0850f252a3e2c7858908862a3a5fac60d0b112fce137865297e30a2415a4bef8da6141c2798bed8c1e10c25f5c0b702112b662db8ad897d318043674047808e1c043b1472b8e56070251ec8e710c525fe192856f042625fa4fec5c313f91dee1158a3c8c47188c3bd4be78522184431d85f697cb1a34572858697c70d4402a813e969f00f45a74bb9807e259a4c0c303130123f635888fc8187034c0614aef8ae22bba5adc69d177120ee352883a95d31a945744953869e254a591c6a1164526062e38b5a92430d3c4c04917922e248247ec4c511f92f861b887e0923b172448e4a1986362862061c319018527a618089e8928716d44a14ba38bae2e8a5cec5d717392d5e3548b5692831ac44a0494d8ace253245ec68911792bbe1928aee946f159c51b45118c3614423cbc4810f2d251e3588946977f1ac45df4b638b9a2d8a5b3c61916cd042e072810a97bf19ec5eec2d505ba17da5edc1bd0ded2be62668af897b307d41294a278ab616d45134bd7814e01825eac29106cd2f4e1ea849a950f03f45434b4d846e2d32091c123028d2f4627484f508612f3e0ce84e50a7913761c1836703e20a620b2c165064e002c21784dd06cd2c8e59184a4979b19ec3398588961b09243578b0c97970c2c5c849e9843227a2209c4b9082612ca57ec5190a2e2bf248bc5d7122d2f262eb85869207175c4814b0d8b962c325e3c6130da52f165c3805f04ed2f0e185804d04f52f0606c893a943f16d450f4bbf8902046c25c4bbd88a606f42a649598b6a156c4ac4bbb877e0f144274bb98a32234433384a0976f06641a44bb58d661b62141c2830bd52d761dc838f16b92ece2428686976301ac0bd4baf8a0613c42184bad8936110c1f24bab84e6008c13c4ba9860201345d3c21904f52ad655a84a4974b11942104ba380a60f642104ba18fe20dc43e54b9f8d3618d436d4b9d80a62e6e10e827a97330ddc45a4b97888a0f9a26ec2d50531055e26e8156972b1a7c52187089727016c13d4b9180b209ea5c7c56d0c7616ba5c6c321049a0d225c5c1430042051a012c02507cd2e26003800b04492e1e13980a904ed032e21785f306ce032c0b349478646251a5c2c21d042a00325c1c6930db92e0616a82d903f92dfe1b7835c93c718444f14b7d92be1b1a5bdc6b50bf61b225bcc48f0cd615f25bbc5170a91157e2ae855e96eb0c2c4374b73822a1ac425f888296e305bc2a64b6f8a2e151245cc34f11712db6076800c96d70d3c0888146831b05240c6814496d30b1c162859896cf171c5b2c5670d12161a14ec2bf056a184414e4b5d83aa2d725b1c63b0ada27c25b0c63b0ada169a5afc4f316b12c4e3458b1296bb0714046491d8ace247456b89f096b7159c30e821b0b16162415f802b0d1a111c1f14b118d122c423b2c9af16aa))) (q (q (ReplayFast.packedGroup 6 0x1234245800f01be0ef405c8ab9110d04e609c87e2820b1c840824ccf838605ea09cc7eb0fe604e408a80f3003e1fbc3f48519094e29dc1f587e709961f9209cc1390fd5331e5298cc697b30244395413982721fca5c0c7e915df28a43f0413995de04e400f81251702132c3f487b78a322d6c2a481b50f6e0fac3d84b818fce1fa43f7851914ee0ca442ac46d0a321b7c31a88550a912bbe2828aee90ab06a40de885495df04e400f8329024a1f9c4d8c7e90a3211b436f8a770a9206a40de88550c6a1fba42ac70d091a1c8459b462785d60ed21eeccad027d0ace31a888684a705744d8808c849f18642e985888273007c35884c507ee04e4342831f097207ce289813b96421b7209cc139003e13141fb86b106920b64129813b194a1ee4005862682771ee435881390692007c16c825303f22f6426287c707ee04ec12783a3033a12e433b82b282771ac409b8349045630441ca8367018e04fc01a826705ce1f2a09cc01f098a0fdc3588139027607cc342832306420c7c25c824f194a23b4469817a83e71ee409c801f098a0fdc54d83dd03e63294313c6b1072a307c146862706cd07ce1ee813b0272007c26283f7097e1ac442a824f03e619d433b84b90a262d7c368828f0bee211631786de85671a1c23f862b0da507ce54d86b106762e340f982b30746067425c8b5f0d022762159c2d505a22e0415b85ef16bd07ce10b81f303e20acc343846b16be21142fb86bf13392156608833b07c21a241118aee87c30cec5778223178e2d7a1eec139003e13141fb8a9b027a1f1c25f83dd001a0f8465246e994d21f82313c8ed10aa059a1f0c3950726307c046806d0dd200cc313844307c1189e3138ccd93b60afa374cc1f03fe087c3f386e90fc9307e60f8ca78f960dd43d543dd8272007c26283f7153604f409d84bf0d62329c1ee83950cee12e4279853c994f04ec09c8b8d049e234e039800c87bb0fdc54d83950726234c006808d194e01ac0bd803302c20f745e3843091a70034014817b02c20d8c2838431178e088c30b88d291ef0b7447b4ccb8a3229da60fc3ad075e0b9c0da87a893330db4365401f803e1faa4bfc34f04921abc1ba836b0f961f844bf831f189e307c08689e90019007e00f834f04921abc3f98999069e09243578115128e1c4c00685cf01dd26663f48519145223443f086671332313a664c51914ee28a40798c4f0fc1007e3f1801f0fd5331e1d78493834606c437b401f8b260ca4092801f07f6131426587f30fd21f9c28c8cc514ee0fbc3b1872309261522662c5191655330e28c88d116b626a42a286bb0d7a0fbc21a8afa892711b40d48b370919007e00f849319831fcc657c7f119571eac654c3791309124e00f8493194b1f8453487aa98b31ecc51487ae8927007c357831f0f72124c3d5495186ea0b9c4a84493987a124c3f34c3d8fca17140da87f3090e2ef42a4851d17ce30f43f68689150930f649d8cbd01aa037410186ee97cf1bdc17283b2950b2d9c2218cb294e70b9c13144938d1613bc2808493195d100628c8bbd0a8a152422783ab035223445ad86df164e1004542401f94e6007c3f987f10fce12fc544cc0d0fd129ce00f89878a0a1f9a3eac7d509e6141c254cc530861093e3dc8a730fc1007e3f98487099e04545448987196e2a243578487099e04542548679194a007c09e824e951312a454486890d5e121c26781150cee164c3f287e118361fb435f83c10dba1b6c289851711de12e41f48405089e150c55e83b2971b31640ca817a95131abc24384cf022a19e465289870d122a24608822319512a2608a8a3f027e32ac4704a3f8cee19e461e800d0d1219d424388e1194e088c279850717ce10c2254c487099e045425489878272038c074800d0e271abc5c644a98e2604ec09e84a9196e093e1278c1112da26141d68a890f9125b63f883770f95093e12786af090e25b43dc84870fca00343f885c506ee23843e5806b02f6261c2718431088600cc0ff821f0dd332f43f644a9890e133c3578a3f0dd215bc190824d0d0e12a42d7862f0db62c8635f87e08dd3121c26781150d5e1ba41918481164203340af8b58997f1f841b487ca8dd328fc09286e898a3141c6594a3f8e26121c26786af063e314451f856f182232a434382230952171c6404a3f947e003265ec3c1138e24ea51fc31f09e6141c218856d147e00c45b38be70445314618f8c5099770f0c2454cb983521522389c713003e0c7c65bc24f196b2c143f8424f930a1fc200fc487099e04543578137069204fc127824d003e0e8c243839512da0234658c04b00191c4e24384cf022a0494658832306420c7c374c7b90fca121c0b685c50a0e32cc3f086bf001a1fb400783c1091624ec23880df14821ba43894cb396ce18641f18031129932c63578137069204fc127824d19620e8c00fc087032a007a658c395011a32ae025809f1956003209bc1371945121618f86af18222384656806f039e05ec279850702ba1214657cb21086132b60718c8292db0c7c086815d019a32944b64cab82ba05ea51fc6af0d0e2384235804b00d628fc2454ca9849a2bbe5778b5e994f012c03580330a0e0f82652c13b1947073c4524a9b8902046c06688ed177d178e54d85e2978b0c8c240811b178a0332640c56f1901305e60b87f2994305740664c9f880e) (ReplayFast.packedGroup 6 0x32743f341919102144c25989b908d61f9424583bb07822d9c3f641338f5604cc4a08519003e14140c887e711d61f2c07982e711c20eb40e7814100ae1f942e28400832301dc28287ef0a32007c0c880f314ee261a0c8c29f072a1f542b08c19093a121447081cf0282015c51f41338f560c7c03b801f0fde1fa43578115178a064409987f1130a0e4c4b68c19001a01cc64d808d0497056c6674133872a1ac408a8bc5072602340e78141013e012c0bd800d11da3044259867707c101de3f587e3082a092c03b801f026603b45068b8086d70dac3f04a0d8d62045423c8aed166904ce20a8cb7082a092c2c9801f0d1604cc5c04415849610540758caf082a092c07580ed01ca01dc0fc8ba490b7216c3d541f9863e1ac408a8479189e00340fc87b691b3156c56c441580ee105400f831f032226c220ac077063e007c0c8824b0a0a2e92125c24b11b201dc5c0801f022a1ac458c859307ee0fa408a86b1194a03a4071800d15da0d243f087b905b208ac0fc81ef0ed616ec1d187cb0b36070c2ad814711161fb4206841484971f9c00f859300ee092c19481250fd2146442a88ea84971ac408a8b191456313c1fb800b0012092c1ca808d18fa2c0a4d8c7e9128330343f848d980ee007c46c8593003e1f8451488830fd123663f3831f03221fa428c88eb110203cc3d5814303861582441c115128206440a2805115d915860a281430726029c04641918d6204540a28143014e229203bc0770fc504ce08a819080ef01dc09985610fce03ac6524561826601dc2c9801f0fce1f8451487e90d62045423c819109661a2c207c5130ac10646358888308f20fdc259849b09be103429e8191028104ce03b801f0fce103c09980eb01da03943d5800d199606d446c834292d718843e548d98d160c7c35884790d0e12cc0fd88ed06cd103e20780f3022a1fa428c84a30cce2342207c0770fce007c20787f111b233b43f448d98d6211e45ff84b2881f01dc3f3831f0b26007c46c8505081d236634586b1178a220c23c868707ee12cc24d84df0a020f5c006857108611ede3458686882f1a345e9440f8726007c3f485190b260e543db8c7d0a92067c0a040778fc601dc09980cf0b26007c1948125081e26c2208c7f112da2612207c6b10677257c36e8513096611ac246407780ee1f8a0f9c9d7096501de03b851914ee0ca4092885480ef1fa400f86b1022a1ee42dd80770f5606d44408b770a9a144c25984b108d60fa4246848b01aa037421a89610b36165c1188631109d01de00f81150f721ac45e285931282103c0e18141006a01440068411001a07cc358833b072a06743f084b30ed61a043e581fd051e283403b8b8c882316ec0ff826504d208d417682e7072a1f2c3f082170d7e1fb436d86dd112a18c41e38a1c881f007c2c98941022a1ac44b5840f0822073c46c808c8823050420b8c7d08220b4467b440f803e04543dc85bb0d6225ac2c9894103fe33e40a0819f039e103c60e87e10d7e1dac36d83b3075e1f2c31782df196a188467dc655179f11342a6440f87d21ee42dd840f1116174c2ad85970c5e2f3a67cc035082e31f4208826905be33de16e865883e71ac4342831f03e612ca46cc19f015a0b541c983af197e236465a4bcf83fe088c47d89db0bf2195a2c6c55b0b66166a20ac5910b1a302429c8414928304541fb8941179e12c200fc01f0fe533d63c6863899e711d405b84a499e3079c2cd4cef8426233c1384ced8a3225da0f1c18f03c60e8a675c36b0f5533a6027813705e60864673c24504e1007e00f87ea99cb0bec5ce4ce38dda1cec11f401f803e1f8a66fc4a119af199c36e4137809e03a4669813f0386023200fc13719be04dc00f8cd719c3336c3f74cdf89961f9a66ec4bf0fd1336e3f287e919b30fac5ad4cd7897e1f9a669c055039e04fa666c1c31915332e65487f08ac325dc3f84137826e03cc2b084c519961fa262ccccb105504de2b084c5026e2e961a18891836a1eaa1a1c87f0fd104e604d83b2826f04e42b0805b069e04dc09f80e301d20d0c2ec800d1192090416f8277042632fc1d6434382720d3c2b0805b026e04fc07480e307260e54669897b011904de09b81390ac2016c1a781cf03860d0c60e85d9112104de2b084c50272007c09b831f174a1fa428c888118b12e9619083230272016c1a78ba5190604fa5d2c13900b60d3c0e185d9063e0cfc448c3a305a209e209bc4c507f2016c1a7834904820b6409b87e90a32333409f80cf110231641ca808d11220eec2ec8ba4999b14641eec19f0a9104de09b83dc8ac3121c00f8561019e133c08a86b107ee1234235866713ae12e22b0c01f0272121c26781150d620fdc1a785610d0a0c8c19084b90a26333266ac6db173e18c450e4a9b8cca1b5c2cc456182720d3c24384cf022a1ac41a482410456007c1fb8a9b001a013c09f819f114a023c3f787e50b7215242a685130a2e147422784b908d6122c1fe859b0b3a15841594cd384820032406c80d19a31afc36e4ccd8a92067c09f804f0019330630e8ccc945728ac627413982721f8a55cc099137904e609c87ea95130eb41d782ed0e5504e609c8cc10272007c3f987f115121fbc3f886b3173e05b409286b1022a12fc26287e707ee1f944c28b0512da2ef460889770a26145c28e84b9177e1c24235800d0e2a)) (q (ReplayFast.packedGroup 6 0x1b7c4df832e940f1ab41968331045619a447386db0a2618bc5034a3d94e628f43f3812511db1f9463888ec947b049424e85850d12007c51e824f0fdd032602880c8947b1f942838689093a17146598560849f0fcc35685c90ace07bc127478991f622541e3860b8f12182a3d9c0e303f115be3f587e3003e28f425f84cb0ade1ecc62387e88f671eb43d387b30f6214644938a77907a239c53b832e947b28f43f54ad985da06c41d94a8d85ce0dd41d64a3d951a1f8a3eac6dd147a239c36f85450d761af4197844f0fa92a3654687b8959b06a461d4a8d8ade32bc2b78a8c9573262c36d4a8d803e0494546849d099e0fec47b87e6951b29cc09287e9098a1f9c3f287ab187a17142b04a73803e1f7a2b7c7eb0ade29cc4a0c94119b929de1198831037a1522539c5050add28fe01583e48adf1fac2b787b89457152455c854483f30c9c08781f88b1b1acc5c1456f8fc615bc2c687e7098a25261fd859319861fa22c6c7e70b1a20962e287e48b1b15bc26786ad024a163433a88250d1e23ae2ba84110fca1fc414f86b30d8e25dc36d85170c5e177c553844f077a171c4a48404904b05b434488ed0fc916362b7858d02da049420887e50fe20a7c35986c712ee1b6c41285f90a2e177c3f68aa70b8e253421988eb117d283619381f88b1b1f940b681250b1a23b63f68825878232f449d848b0406082c23887198de61c6406f458d98a215be00f812511da0fec262856f11ee16344124987886a122a47bc58d198515be2b7882a91db1f1c00f87df099e1274092856091d7087c1f145618ac21fba406cbbd158a1c2437b880d0e3e000408348cd85ce2cc2428c6df0db6147c33486650d760cc42c08101079221420f7c5ab0b4a07bc56b489b81321caa24fc2370b7628f461b865f093d121611b8863147a30dc42083170632062431a81070e3a1c8424286ec91072894202485589161da400b84710e2e037a422c32f0662040437848438c5e08ac2d4483197061b7c35d8a0e903b0f242c0480d8dda2bac2388331016e12323eac2330ecd163628c88d111ce199c43184a310aa1fea2b7c1250ade13143fe87c30b0b16ec2b0456f8ff21efc3e38561846e218c61b88410632239c31a851d020e1c743908aeb090b1c341768a66868b08dc53941f989023282099cbad0062126a00fc01f0fe503c638a871c81930f6403bc21f1519007e3f587e300ee007c09980c9195e03240788077003e12140fc834500b633821a2c0eb069e0d140a241f9819203c403b81f900aa23845c041f9819203c43f4851903f203cc53b87e683f303240788077069e007c0fc8b80890b03240788077003e0d3c3f485190fde1fc420a89850fca2c144b6805b072630442428cad02222eac0464485869e22ac656814481e301dc00f86b101e232ba09dc89b16d903263f1813b019110062e58b85117104ee00f8077026704cc3f4851908020c7c09d440184921abc1a78349176e0434200804f00aa0034046856f11ed10061a786af04922edc423413384921abc1a78115128e22ac63d800c8193032434486730cf201dc1a7801f090a1fb45d2811502660d241f4822b08011216064867300ee007c07887e90a320fe4345834f1452121402d856101e6044453b88070726078c04645618ce619e46518146890b28a453d85190d160d3c2428825101a207462c83c101e60e545668560890b0d3c345858519be03cc1f58805072a0e4c04681370ac201540718b0281e30d3c44180e31085032607880c90d620fe403b801f0b1a14643d58ce1036a016c242458d919a03221a3c05b07aa175c21140f1819203c43588b8100ee016c1a7858d072a0d1c2ec82fb04f103c635880f08b1b01dc1a7801f03f1161653b84a707d620620fcc395028e0e4c64540c980ee007c418805b03f203241fc87e90f5614640da84858a9611342ec842483c717640c840c980ee0d3c0fc8115003e20c402d814703c608ac064813307d210062c687ee83c7313c0f141f980ee20c402d834f003e1f544218505069e016c3ea87e90fce14646648a77048209140798137001903c63f787e5090a1fa2064c077003e100441880c907f21fb402d834f0bae2304212842307b20034576810d028e02bc45240c9869e007c44187ed069e016c08a814703c602b40648b9d113607e2064c5d7069e016c08a8147063e229405680af173a09ec21380f10b0a03243434831803e0fdc0998ce0880301dc00f840110621fb2421c34f022a220c4558c8290630d3c02d87d50bae230400680e9031a33923eac10d01c60512200c01f07ee04cc20088291062206c242c519082b0fac66f4401803e01dc1fb8133170217541a78393072a023417d8055039e232413d8147043a0434006419188ca1092099c115163101de3f587e3026601dc0c88cb687c303ac3d5419199961eac07480e3001a30442084077832204cc03b80eb174901de0c8813300ee2e943f380e901c61fbc3f485190d5e33141f4800d0ade093442285ae832304cc03b86b1032203b4072847915da00343db833b8ade1fba0c8c7e7022a1ac409980cf003e0cea099c7b902661ba409987ab170204cc65b85050fce04cc65281150d6201dc00f87ef0fc21afc36e8513096626e433b846b0fca314442187ec826701dc09981b5003e332c43f81b50fde1fa435781150322) (ReplayFast.packedGroup 6 0xea436b480d81b62032508c21f1981277630e865a8daf1b5c00f89dc940f010c2e2826893db0ddc42e49dd8fe21acc4ee86c68a9730642a549dd8f3a06ec3f8841112ee1acc2a6843718061b6c6058cd518f1273e4e9844b139e0b5c42f49878cce123a4b8caeb1409255633389870d7e1aec35e837f0eaa1dba476c23116891b5e3f588ed12aa06ec36b87ab01b2240e248812d002a1c0236bc7eb11da25543dc81bb13ba1f943f583b305be1ee436285490a9a146422687e912061fb436b87ef16c62d7a481c5d90d12186432a850709e618bc21886db1206199c4b849dd8fd606ec1d982df0fd630642a68ba5177a113422787ed14f217545f886550f9618bc1718a0692ab23b43f58955136306ec06c8a2d15a629fc6238881024e12445098c190a9a11ac3f28be70fd2144c07984350eb61d8438f88db152e0fb40848a210fdd25563f588ed142624fe0dd85490a3215342268c1916ee1b141d78b1518060b7c17382e517ce1f2c38687090e3e1884393875102a60dfc35f86db0c5e195449f8109062a284249fc5b1037624fc0958b45008629044a0c88b0fc923b600f879c8eeb1bec50e877518d922f631786548e0312442a6812d012a2984201845500921c043ba480d806e04b22c7c61705220ada2b0c5690b11152e47686da88231af4207c5170db90f5e5838c290759007e00f87f286d32c1c5a88c2b07590cd6076889284230104378401f803e1faa0fcc213048609d203bc5690b1d007e3f183351362007c03b83351282103c3f887df130a1fc465487ab01d61acc23c825706ee2c144b681f918220034007804f043201cc48080330fda0eec1eb87e50b7e2e0c28b89dd0db619b418b8319101a23bc108857c866b007c207807706d20cd442d43698a0a1eac1b583750f9613bc28084310c2e0a4418182bb056e084c10c800d00f2042c5c643358a0a01de3f38335081e007c3f18ccb0fbe01dc2a587e880ef1f7c2088257024a1fc43d5898506d22c1433783190f663044245800d0ac20eec02780770fd90cd63f383350fc51f4e31885ea8e3316cc4aa43698a963064601871916161f4a19aca73081e04942a587e906d20a7c12b8c19066a1fb43e9866906321b6c2b081b511d91f4e6018c19065e1c640da83b317a6153219acc19053e095c5f887ab036a0ecc476854d0db62f4c19a454b8a32152c5944369893a1f2c4758b0b024a306438c83190ac20da43f64719865e2ae419845618cde0c5c246848b07921c621b4c561093a1f4c3e5840f024a175c58d89ed06d22f1445e4b1b91ca0cc45e2866f1636122a60cc51d197123b61d9854d058e23b25e9c2c511d927b61d68b0710630bac17189ed020d152e28c854b17a620f466286df037a0fac1658830980706f41d9809b0a992fc610d88bd89e6141c45e843097a714646618cc50dbe239c2ca832e975715f415582a7075920363f287ed0b7e20322b0c5610fa71f2c58587aa8ac31274092816d0ac22b143e98ab9065e19bc18b83190916123400c8baa8fa706f45de83b305d61f4a55ccab9091a199c4fa86db0e420b2c3864ab9816e041c38e87210e2a1c3406f82cb00322ae22b0c49d065a0cc4334831711ce1b6c28e82cb024a15843f24bc5843a08543f087b300192eae3798721158a041a45ec56911792e962df8cbc9703086c5e64b6d85e62fc2585c1b506ea0eba207c40f0fd512162dd849f090929de0728b6c941f2c2c36e440f881e1f8a0b3c16706cd16160da856f86f20eba207c40f0f71152e28c8b830cd2199c35d86bd065e20f425086df0a960b2c2ca84518c6e1d9c3ca84510df512ce198832f15b2040c1198a0e881f29cc20781250b0a1fa428c8a76881f1ee45c0840f0ade007c25949dd86622c2c4bb44b38fbe332c25947dd84b220323e7c7dd06da1f3a259c1250b0a11e43d587f10fde1ab44ee8c1b130a25b458289770f663044289851d001a1e1425784b3001e1f941f480f312ce0cb419883190de127763f886b308f224044ee8985160a1ecc608800c97032e043dc4b8d81120e925c0c01f081e04943ef85850a0a1fbc6528c1f09de14042544b3589de31aa58cc5050f552c0e21b860a8b0b127c2c24a1587b21642503cb270db527d62368471020d059e0ca816693bb25b436549bf864e120a4dcc60f14291eee193815d17aa10c23c4c23713e9103e3f1801f081e06d43c487bb07660ebc440854d06ea14744768949858a0b1c47bcaf5065d23b604d87428f13103c665856f081e29cc09287e71102144c28c87e90b0a1fbc3c28c3c881f103c3d546d78ab616cc28b889507820f1c36b86db19aa18c43c488eb837a0bac1d946d78d761b5c60148a187d2166a415c8a10062108a40ec20b10392036334866d062e0c644ee86db0b02177c5dd478587e626e40798a068ac32ef4406870906622bac3378cba881f1ee43f38a73081e1e142b047d585960cba3c2c01f024a0fec4a488f70b0a20aa2b0c7e90fca14643ea440f8f7226fc539801f0ac21f9c092849d0b0a15bc47687ef07e6281c079840f13711586092849d0b0a1f9c2b0857508221fc43f78985123a1e1465a4561893a04942b086ad0ace1f942e288ea8ac31f1c2b049bf937e1ee251ec71d020d093e344824e937f29cc24e856f024a161451e87ef0d5a0fcc50380f3137222dc289868111ce)))) (q (q (ReplayFast.packedGroup 6 0x1af435f8331065e2074117837f03121d3c3a586ef0e1e040429342598d261e8c3ce8081000a15043ef80ff090a097c36282590cd21aec35f832f046618dc592878c84b31a4c36e85130c5e1e8c2a080050f3a02043ef86c504b21a4c2e0825f01fe12cc24283c1193a23bc16344b3846624a41728ac1065e299c1bf82030632297a163c6370f1e1e343ca87610e9a0fc41bf86e111ca292c37d40ff8b821a4c10482e704c60ecc134823312c62f62002c7a30f3a020434985c10a822b643ef8485000a1b6c36f86690cca1af4198832f103a0624119870d0efe1e142934005858e1a4c2e08ad90cd2199435d8331065e2074119822f0c6e1e543c986fb01fe0012163c62f0d26148c36e851304b31f9426684610aae067c27583b305be324a040c2590fbe1fc42a086930b82097c24288cd058e1f9435986db12ee2e3456984cd0a2615043d487db0d3a1f5c27684fd0102177421842c78d261acc36d8b8d12ee0f044778aa30d261b6c16380818a3e149437a8abd0ece1cb404083b2890b1a4c242425f8d26294c1d78963151109663498ca91002121412f8523103e133423086930b8232a441a8523103e173437986690cce1aec198832f189203cc115822f076623cc12c882d09662142379c6930b8232a441a8523103e173456c86db0dba18bc28989b1105a11b42928c4917ce0ecc3b082df05ca0fbc32a8085131217e43c9810114de18dc37783c911dd148e34985c115b20f040b782e50a4619a43328a3b065d148e34985c10db61b7447786370f2a1bec0c4852306621f74196425f8d2632a44008485106a2b642a08a53075e097c0d1881f010a1c2426687930de6144c36e86df0d7618da379c69d105a253c06e8aeb0f09097e34983ad19522004242825e858f29440418766844f1fb43ce8c830f462a344f087b9069e0b1c3f284cd08c2176402d86f311762dac57c8c450062089a163c7b9078205bc16f82c7075e0dac1ba897f0f961fbc27d84eb144e31fc21842c787821ee41a786930a82067c0d881a3193a1fa424984c3022a1d0c0a182c7019e261c36d4493834606c41e085bf114e0b8c24989ff0dfe101464f877101ba29824f0c9e1151b13fc3d549e184ae05b454687cb13c2326c1b584fb063e0e5427589db08620a442c78b8902cd278654687cb0a821a4c3f283c102de27843f7825f06d613ec6298b2884bf0b941e08ad90b820ebc66381a30ec232741f88405080e1dc412f84370d5d32761e089a893c3095c2c985db13c105be1d683b302de124264dc461099a0eb41d782df033e155c27585130dbe18bc649c9b90cad278616f855b0b82250c51385f904b227843294c8b8bb21962453c943054e289a3a3c2c7114d070636d83ad075e0b1c04b8a4905de1d1c0e04c838f3a1e8c3f8898515a625b23d1c6930daa0ea400f854b0f4529463bb8a510db932061978331047a08ec4ae4c7f83fe163a573c8e306610f3e1e7843080430f54211841d01560174011802115cd31e62f8836698db0c544ad4c5b8c0e17fc3b74c5982560ecc07d82e505da1dc6383877108ad314630d8586969703f45a546d78d3e1b5a507c6bf141e23925a5cb4b12b52fd62bd840695eb0f14203484381fa2bd4421832c947f176445d44458ad22fd21f2ca3f07ca111415c433587aa175c456833515cd311e2eb88c0988b176417d88c896d7072c5b54bf185da2fc245cc5670b8e25342c38c2910e300c400646f3899a016c44b834f117221c41fc41058de60412108c03b042130f60768c7e975b016c0278bac963f16e42d9881a8ae718042be41fb8bea07ec2b94af58d3e2bd44ad4ab998fa107a4b1c181149219a41984187830e06144738330914f0ebc1d680971571007606b801c8d5f16fc45340ef8d5e03ba3c4c6af0f1116de35185b6925b17444b148458d1a24b21b4c37706d11e1635288448d3b1a7c3c2401d878a007224fc69d093d2a6e23c8b1e8f13172c649465d8cba2a6a2dbc5b70f1130ee34e8cc492c713144b141178646045a49fc6a1127d2c762658b1c83c701640f149598d422562578c4bd15e121862e388609857171c62d4be383b62f8a496c56b125901de344807698531abc6404a3f888e28fa60fc2d3188930764bf87ee823b04740464bf183620ed25e9caeb06612f1635787ee80c7018c36e473b8eee1cea5c8c4fd08612e3630086c6923f1ac448f4483801a1ccc2414b458da6301c30b8b2989d610c258dc04b01652b4e1bc8b050f5630440e98cad09da13f45108431001a0a440398c0102f6056c4ed4ab983061caa54bc04304cd288627684fd0f75018e52983af03062a2200ec063041a00e400e41598bb20bec504824504e5045e08b8159019928262ec82fb172202324d8c6ad141121c62ec805b099a09dc13d82cf05f621c40898146810302040e049558bf223ea313c3750362189a44bc5d9112d24fe2368c4c8ef706c44e4454b8a961faa36bc9fb0ef61b6a2a5c6d50752007c36b8a210f3a24fc0dd83af12aa2a5c06c854a927f0ea436a801f0f3a06ec51087f10dae26c41d9825f025a034c49f4a97952e25560dd885d054a0eca2a5c54b12aa153254bc1bb12be152a510c6d50752007c359879d037627b4510854a94e700ac1f14a218d6606ec36e89070db62c54601854d0bbe0b9421b8a1c90ab215424846d78daa) (q (ReplayFast.packedGroup 6 0x36c501480d8b7a2a5a401c37b0d9d1f7635a85fb0d8d1f6e23286588fb30db44c247d792f6265a3e8c0d9150d1e461ad82c90db51dfe2e787458d4e31723a1c24119dd1cb62ea89dc817302e43384227844e20543e8837110050b0e5bd8b510fb10a8635c86c906b605fc1d682c305421d0a0c8c5d30321007e0ee8c8d003d1a7634b83eb0b72166a294cbf70c7106de25487e4834b06944b6872c834b1fc4320869d12da1f2c3ef89b30a821b541d781a5036e1fa407e87030e1a1dfc36586670d6e14a4251470385c62cc234ec5310d522acc5e846618c36196a320c07f0fcd18ae36984ef0c55027601f809c8ac318542b0445d8bb2086c1ea89cc860331ac62841d7849231da0d6c21504e501fe03f87f30e0606b422e836b0f5506b61cb845d03ae06b43d541d783ae11743d580d90fd6235404783011205075e38181d708ba329c5a284fb0c822d5c275869c88bb11740eb81bb09ff13fc3f5445d83ae117433984ff0a0e13cc3f584310a92144c559445d97de075a189cbed0da5075e0eb87f10e060de43d541d78e06075c65a42ef87e22fd20ebc1d70fd60bbc3dc8397037604943ef86991816293c406854d05ca19844b8848b0ee61c2421a845500862a72180c7df101a1f5a177c1d70fd6095c0dd870312da304414f83a9024a0e641cb88d506aa1f7c0478c0b1206033c06d82ef01e603f43f48a0d001a2ea44f485cf04a90bbe34c832d17a60b143a282ee83af1fc4381896d182213b4510800d001e075c3dc83970fbe1a645278a05062613b46088a21001a0e5c18087df0d3201cc0078367073623540478a050cd21b1c2fc89db10910c061488b9083af3044510800d00e608645b681d711aa0864039830110d61e444fc85f108ba10c23ebc66109191f3e23586868f9b2ccc2bf472b92761fb2026c04d043200ca381c07f0e061fca320c7e908da26cc33983a9024a0d543ef80fd0e5619043f7472b81fa256c1968c37168e0c5411587b90fca1f844bd88d48c83190439586e68f5329ec3f847a381b2253a3c9c465125d029e05680a704f1104e25c841307ed1c0e4a2872d0f5613fc38146a58d4a2d2a381c7030fe107b64b085990bd207b23abc05908411c0e3ab87028f0b32743f647718cca1b2a3abc3970e9722c43f047038e061cb642e87ea8e07150403f872d0fd20ebc1d68b43034a06dc38187de8e5b1cb43d547478c36174c328472d96ae18f443a472b8a26128a381c0fd0eae0cb429482c513ed1bce221862516c916ae2d587ee8d3b18f421846278412098a2d4c5b70fd9071e17d81c68a971a5c59544b3910a14a2249c6070d9d0c265a18b7b17d2221a03fc07f130a0c22242c6fb18b50c2618487f085030c6c14088e886131a4c2a58a8d00fe25120e3c0590165056e551855f0b022d242be407f8d26152c03f837501b20dac12c87cb0c42228c27d867509d610c44af8291133a17da03fc6930a96056c03f8693151a152a03fc07f0d26152c3dc896d0fe21eac359845718220c0c5fc848480ff1a4c2a5807f02b72a3465a407f8d26152c54687f112da056c34982570a961fb43d58c1100fe1f940e381ff044a01cc27684fd08620a446298c010fde0b7c184891911c21f7a0e3c6b3038e115e2fc86c6838f1a4c35986db0c5e30442a584570fde071c0678a21001a01cc15f82f713b6075c5fd445788c231920e3c6930d6625dc5cf862680ff1a4c359815b0fda2e3412b8c1b0a9615041e080431546102c34986b312ee1b6c47787770ee61df422b807f036e3164293415b8d26152c2438b11196a25b412c815b03821ee410d84b30f55056e3498b1112da32d42a5825f0d661eac608849309661f942d485c70fde2e7c4bb8627019e288400680731422056c0e3817a8c4f1a4c2a5854114da293452c45a98086171430e8693139a0eec2058407089a0fa436d862f0caa0b7c133822b0b2a148e2d487ee896730442e989cd07b21212249cb1112da32d43d58c110d26152c10f84859442003212fcb110fe1089e3e78377101d07063dc896d0baa187410d8303057e27340b7c44714e50206381858880c7001458887f11952018c0b78080836330443e640638d661a4c3d1854100c502063d185410d6632a4040416f8f461504359869319520eb41d782eb05c6292439540ff917a1b62040c693038100163f387ed0f46097c546825f044e00143d1808106ea0dac3dc87cb09f613ac21880ff0fca118451f40ff8b7e0f040b782df0916124463f84888103020411380050362097c11380050f3a1e8c2a080ff090a1f942ec849289531fbc1f987e88927118424940ff8a8212143df84cd08c203fc2d88493875a0b7c27589a081ff1a4c1d683af0c4e0b8c0cf81a30aae03fc4eb4485878205bc1d78c9d0925097e11380050f3a1e8c665825f0fe10b1e14f896c84bf097c16385b306ee1212163c25f06ee1acc34986db058e121665a87ab0f961fbc27684fd09510b1e3598693171a0ddc2ad8631058e1ee43f284cd0bb2016c44b8af907d20eec2cd8895045607fc13a837f86061f2a163c3c1144e2a8c42a425f8fe21504359869312ee1b6c3a383ac84b30de43f841b18d260eb41d781b1034625243a140ff8cca2c9c1e386050af9020611387de800b1e7434987a30a82170404086c5000a1f7c12f80ff04b21b6c36f86690cca) (ReplayFast.packedGroup 6 0x159c31d8445120a18342fb8a73172607c44384be78ace1a341ea84e90a22241421841ed83c207340f64bd98d1a1114639475787aa24145e343cf88f21ab41f987570b9a0f3a0b9c14f01a205ca51dc63b14752c963538b2496d71ab423c8b6a97a326d41e547cf87760f9c24586890f9d263e4c786d2978f13d45e1c4e908612ea603187e697371f9c3dc8063043632fa5c9c007001608820c2ca950492251c1fa4105830a04125c8c66d0656166a5c7c66d06561a72272c4e50d0d0f3e23084c70a5a0fcc52f83cf08392dd60ef814293430bf44d04b6d8b92159c46e4b6b87e61d5a5b3c6a90a622aca5b2c4610cb52d8e29886e683db023417e86430cb1000e00181ec85430db41504403835e100a5abc6a31901279e34f8a0e882b1a6c20a47918d7e1e422dec5bd13cd0c062158300830f1a7c0c3433589960cd2593c6a11899071e04381c6961f17645ab49bb898a2c9a41ac69f1069261e34f8cd08fd70d2c4c3474788b21d1a00fc089003d15062ea89ba899f150426744d58a821352268c54109a1143e2a0850e8a17150428545098a821422234c54108d114f62a0853c8a77150429d450d8a8214322abc5570fd507760ee87ea83c307843f541cb83961faa0e6c1cd0fd514b629687ea89db13b43f544eb89d61faa274c4e90fd5077e0ef87ea897712ec3f544c389861faa260c4c10fd5133626687ea8aab15543f545538aa61faa233c4670fd5118e23187ea88c311843f545518aa21faa299c5330fd514d629a87ea8a5f14bc3f545318a621faa22dc45b0fd513d627a87ea89fb13f43f544fb89f61faa27cc4f90fd5074e0e987ea8a9f153c3f544c989921faa27bc4f70fd507660ec87ea898f131c3f54a3788922c3a485c63b121518963448625146d277618689dc96c31ab41f985aa914f1a3410d88a69533171454c4b57861a25ca5aac44f0a990276229809c96a72254114c22907fe288a5a5c3e90b552d261b683ac968f0f0420549af8f2625544d74b458bb22e4a599c32318810af614886150579211e31785ae901f0c5440747658b9a0fd2387c38f149a0bf43b242cf859e317a2f1c6b3062a0dc438788e511ea2d0c24985e283af0d3c0eb884700b60fd21a3c249069625ec437433587aa1a3419a8347042a08741fc800d08f2039424d497386a225ca595c5c70ace1d12594c5670d0d2c9e1f9886a964b29f43734b0d897a22da57cc56d0c7617da579c5cf061a183c31d8652827704ec1fb8b7295e329f42e78ad98dce194c643819d11aa0b444cb83a095a7066408f4aaf955e2ac61c48c8c955f0d341dc831110dd2a863448bc6953b03f44724a9793f221540e482f494c70994152826682cf002c1468c1102cd22ee23c86ad0d0d1fd616782508f5b0fb453141b18fea06c43d64757897a12ba1a2c5bb0689008625e80208b271764232875683f7164c0fd47ef91761fba453c8a70fdd1dfe3bf87ee8e8b1d143f744138b26104a0ebc1d70fdd1bce37987ee8daf1b5c3f7490992121fba421c8430fdd22e645c87ee952b2c343f741f983f21fba542ca850fdd100620087ee83df07bc3f7424f849e1fba546caf10fdd1c4e38987ee935f26bc3f74a8996a61fba430c8610fdd211e42387ee905f164c41748bf917e1fba543cc290fdd24b649687ee81df03bc3f747898f121fba53dcc2b0fdd245e48b87ee94e7314c3f748db91b61fba536cc150fdd23f647e87ee94c32e3c3f7498193021fba3b2c7650fdd27c64f887ee923b24743f74a5f96c61fba52ccb610fdd25364a687ee949f2d9c3f74a4d96aa1fba519ca330fdd28de51b87ee94972a543f749c393861fba524cab10fdd28fe55787ee93df27bc3f7497d92fa1fba3e3c5930f8d162e2c587ee9227244c3f748b7916e1fba123c2470fdd16862d087ee8487090c3f7424d849a1fba1f9c3f30fdd190e32187ee8c8f191c3f7463b8c761fba124c2490fdd168e2d187ee8d4f1a9c3f746ad8d5a1fba3bcc5930ef1173e2e787ee8b97172c3f745d18ba21fba2edc5930bb517262e487ee8b9b17343f748678b26219a12ac59304a916be2d787ee8b4f169c3f745a58b4a1fba2cfc59f0fdd15b62b687ee8acf159c3f743f98b260fe2324c5930c910fde2c983f68b8f171c3f74a3b8c1a1942510c30d0baa196a049c263012609924f3c04313cd1c1e0218a0704521c1c1324a1591f6006c2be4a0d83721532501c6731145018e03f806293ff0244204434789960d1a13dc05b06a209ea4cac4c5132927e61dc8305115127de1dc89e1862222a24eec35110a9275e0278b9a835b09040d6413d884204f420e49b38ba623724d8c6b70d8d008e01180b28f2b18dc3ca85170a3a11442a681b90df526662fc8906834303e40d081268e1f0dcc4c24707858a27fa091c0870152048a201c69901b204b409384911472257c2a489570806025407c8015086a0f343ac870f0e0e1bac550852a930f2dd41dc497f8b82246a4b8c6b91331246e30182091235256e1f586a492670aa41558a0691e706e401e854d013609a245dc5cd0c76194a453c567126504ee02d84bf069e1ac408a88ab0276051244bcb5109262d0c3b448858bae2852223c02b088e0f9a43ac21d178521ae240810f096921561dc81db115121460ed83b8909311d42398af3177615ca41ac6bf0db5203e35c867081b7))) (q (q (ReplayFast.packedGroup 6 0x3cc24e834f0fca075c17d895907d608ac59184a70a36265c0478055156a09c42ef81ff11f504de088810d069e01545ce41058fce007c09280b1000a0d0408241178b2600c450441058fe6007c07780b10fda1a5c088849d069e1f5c0eb87e50b6a3272058c111021a03cc077849d069e041402d85d7080223041fc800d043a02c44638276820b1a5c24e83f50fca264c54a40a784321f2a00fc0a7048a090400f8105022e05b41b58ca7072e04ec003815e822f0d3c3d58ce1026e039c046800d08fa045a082c01f014e090412280ef093a0d3c08287ab199a32b40a1813f00b6133a082c34f024a05b41b58ca7072e04ec0278ce4803f029c124824101de0d3c00f899719c204143f3846d05aa122c0da8a57036a11b4246883901ba03544b042d5814e007c0828249045603bc3f3846d132e12741fc869d0fca122c1dd8592820b0d3c0538241003e265c6708055072e1f84124822b01de049419482d5001a003c076814509961f9466482f3029e04142b1869c85e71a74336866506b90b561a780a70482007c4cb8ce102da0e5c1cf833f01ca223c2718168803f03bc05382490d420cfc1228ccb0902007c0afc0ef014e09243508241048a0d3c00682f3009e03b41ca8c83027d029e07780a707260e7416a40a782be029c665834f0c2e00341918b330d221aac240801f81ca223c0ca808d0746007c4a9461781de0d3c45587130d221aac24087f305e60e540468055003e051c2658cd90fc90bce07782d595de1fca0afc0a701de12741a7812502be32fc653839707260e54666877f0fe60234006805519a6051c07584cf188e00120afc34f05e60e4c16a836b196a1eac417800d195a0c8c599867d019a141c0af84310c2e2f7a417c3211156084c61f42f3869e04ec1798cb50efe003419088ab042619ec4ec8b5e8eff0d3c599867d18c90bce0b6834f18220e54670808c827703bc24e834f024a33ac3d587e1183a0e5c4908395105e00340468055003e254c67240a7869e013c053813b069208641798137011a33ac1ca87e086930d3c65f8ca7072604da09dc08913d204dc65340a7869e03bc09d86ab132e0e7c1a4868318f61274053897b099d029e34b8c7b009e127426580ed0fca04fc05680a704e216c410e87ed19861dfc1f5855b15bd04ee1a78c7b009e03bc24e8c1709021fcc076813f031e007c046839319ba1f82077c7e9022a1ac44e884c502760fdc124834f1156251c00685cf01dd12063f380630fe504ee24087e9176e274425f87e702761eaa240c7e9022a1ac41a788ab001a1fa408a8ccf189e0d3c42d81371122120242dc7e9009e274425f8c4f069e0494122839d05a209c410e80050fe512066278ce70fd104ee62787e90276274425f8063022a1ac424084b918a21fca240c7e90d0a1204358834f022a22ac006891f048a04dc6678c4f0276216a4e8c7e913a2067c6278ce782760eba4e8c7e9022a0d3c0a38b8b00b60154576891f048a09244e8808c999f1fa43588115069e130c6738aed123e09141248ce9114a023466789d1833a0fdc4e84ce980aa07740a34ce78fd2130c3588115069e2e2c63d81dd067e229209dc13b189f332c3f1413b869e1ac408a88ab02760d646758cbf176e33a4006413b8fc20d3c3588115115604941cb8393189e0e54046824900aa04ec6708ce582da329c3f988c5000933863d58cad19a5337e22484309747119c0594b9d93d21d0c00640b1973a02c45d14bb786460d3c48f8481048a3192179c2f319cd2e9e0278ba6859b0d3c1908241042a277c0d682cd05f60c0c5db8673072a111414d4c7f871a1fca55acab518fe2c8a66eca29099133562ea87ec999f016c266814699972ac43f54cc987d616e4663c695156933162898bbe9987137c29d4c2b897611e43548c2a997710e421b8404997307740e5808c96c30774231855684a7038c46a83990736073c12942438676090c5b04cb78d161a240024cb38d761792657c5670a46169462f8bcc994b11843284ca394f21b4a5e9cbd30a91239e3f0879d0f7227743f144a180b6132c0a444518a321a6441d88d10dbe239c08186670d7a1aec19784a105961654228854497a702642a24ae1977a13da4aec2ed15c11eb622d83e28e2b03f407c86f712ba1d843d640e1816e042438e871501c12a2e5758bd3065e03d411786ec93830374545455f8dde157c10183171381285e1058a169943168432a45e18d6a1b242f085df162d327e30186ce993b0fac2ad83c1127e26244ac85970dc2062416588ef0a51326e2ec8461084d324e4ca8115003e2292641c01f011931de30285fd18ed32062df83c115a931fe16585288913122c248846f08e203742448c77840a213a639c77719e9319608680e319a6045c04644018f1204342004b178b722c5a62ec4670cb114be2978b2498b328c42a64c53811e2d5a628c513110214c2080c1010949312643781e10fd531160a78151109d24be181892e98830dcc5a14c2b8a6212ba050c2bf056e02844614c298d5a0fcc4cd494586f2251260ac9db0cad07360e681e101192b6e23084249403119c2ab42e1846e010c2de880d1402081c1708ada980302242344b4988ce21ba150cb49075e025c1504b658bb22d925fdc05904e92fe617d865897ef27e40f088a897eb13ac5f6c4fb08612e4e3448a8483e3) (ReplayFast.packedGroup 6 0x1e72033c5bf02d20b8c0338209046a098a033c6950dbe0f04033816905c60ecc0dd8083078a06a436b879d01de1f7c11e832d065e02fc5758a3c83531c0c0b4c169037a06a415283b2835306f41da8b07184d05a634a85bf0dbe156c0b4859707fa07ac39e854d03522f6a0f5c6950b7e156c36f83c1077e019c0b4859707fa0abc1ff83b10b320f140f5867105861ddc2fe85eb11f60a8c5a88504855f0abc3bb86bb0a9a15140d48acd0f050ec617389fc858713642a241eb83d62bac11f42af89b615120b4c6df077e05a41e08504837b06a40de870882d30a7c2ba860317320ddc4d882c318e5019e34a85bf12b2156c1f58597059625e436f83bf055e2b2434a85bf0ab61b7c1df83eb0b2e25e44ac82cb055e17f447d8205078a019c15283b10a360f5c3768475177a0cfc18c816887af0b2c38481bd07650ec659384750dda338c41e88eb0e110abe3bb878d16b618e2152c2a9054a23ea033c6950b7e25642ad83eb0b2e0b2c4bc86df078a0efc03382eb055e079c47d85fd0ede2cfc5668548855f1a541f58597059625e40b4883d07ae1c243768aeb08ea0cfa0b4c69507d6165c165816919c61cfc23a8085094a062462640678d2a16fc4ac855b07d6165c16589790dbe0f141df83b10bfa17a447d82af040a019c6718475067e1c5e05f84a480cf20f41da81bd00cd0ec63b78acd07611b7e2ad85bf17561602282c7ab0fce14143f846d78f921e9c28287c08d23122c238846f109d185e30285fd0b7e0f0424445f1949a1a9c53e865305fa2b622f3ca4d0d4e29f42e78af105f2194a2f2c4bb141d172623087ac8b6b205c22888108ae73214234414382862f5c0a24495867609345e28a49004d11de2fc84278fda21643dc441588a21f7a0e3c1c7088e164a200c7df08a21fa2138c24704e1072e35881ca87cb1afc36b43a3848e25ca179c1a705e50e760d78af707271a6451183ed15161d7a1b5c3d50b9222fa1a7c89f0bb2194a1a4c66b10910cfe2f385e486432b1419842f381f2061c28e818a85ab0f2c00c801502590b3603f8c03158a1bdc38b871f13ea122c2468019016e037a14dc07f000900e62df869908a2287428b86db0ed20b2c31a876118460cbc1f883170dde2eec01c8406850f1f7436386010edd09de2b583250d0d09164da83cc848719ac23882418ae6056a008c011002e099210cc6990b7621e2109c31913d507f622d843083af1714532413b88f212f409d41cb8642319a0b4c5970b360b2c11f41638c6a08d45cf865d0dbd057e2e88242827f1a24594413b87e622dc439819b0a7904d62368519146504c62648b74825f030407e84768223109c25e83f8820b11940e340ed8ada17da075c5d9020902c61818b4480fb1d1453e85cd004f0fd42d7401f869e007c075802700fa03b4674407d81d6009c00f81dd00aa01f405880ef0fce11b43f6834f099a1f94076813f019e2592076c055069e021c3a188cf03ba0434006806d1745009e00f80eb03ba0154043807d024a02c400287f30d5603bc3f3846d0fda12741a781d705f6119c1fc86a10166111c2c987e507d603b4013896f027d009e077834f026a009c4ac88ab001a08ac59940ed83ba0154059814902f22752075c07d024a02c400289970fe502c600f834f016203b407280eb001a04c409d8111025e1d0c0af846709920c3c4ea415f803e01f43f68131069e02c407680e5001a04ec08887430f9603ac653899702bd04ee09880b101da039400680eb003e132403e87ed069e33a40a3899703961fcc3a1813b0f9504c605880ed01ca00340f2807d0fda03bc24e834f0652095c01a805b00aa04c43f289970e26305c3f9855b0b6a0fac20a851f143e165c20386350c620efc39d823e8163007c264834f016201540b1808d0222072c0a141638162013c02d801f099201f41a7824509f2058c0b4800d08fa2ccc3398bac82d3022c46782450642084c14381fd07ca2b920b1c7cb073a1fcc03e87ed003e04ee653813a8163007c264807d0fda0d3c0a2818d029204340e981dd016200343a189970f96329c0afc7f3027722d409bc4f70fe102c61a7801f099206340a481dd011a074c03e87ed016208643e58ca7072613dc3f087f10d7222ca058c34f003e13240c6814903ba023412282fb04e101f603e804f000e15d400f834f19aa231409d811103962e2c1a484c9073e120203ec57500fa04340888cd5027501f603e80b101de12743c483f90aea007c1a7825719aa0b340068323020a04dc26480e5111e050c47081d3039613a40b441378fce018c58881c0820b016c2668ada81631b542ba801f069e049402a8ce909921f9c0318ce519aa0b34670407d803e0d3c3f980b104820034086839f132e01540ee8ce102da119c17d88c5020a01f405941058aea335417d86608163007c1a787f30d562ccc0068321115608542b5815f073a265c1cb89df0bae01540ee8137053617c421680b10fce13243cd827702c5007e00f810d022204142ea813a84ef12540a4415f869e08545c3899682770d3c17d82cd13ae0032082c0ef020a1fcc28c8697003e03cc66b84a2820b265c09d80ef003e044424e81d700aa1fb40778105003e043424e834f07f2057c3f2895904560c3c13c415f80aa0d3c26588ff084a00341208c568277176407786970b621b543f6801f0222)) (q (ReplayFast.packedGroup 6 0x1a3c03f85750f3a03245a186cb0d9e26344f986b50872006412241838ce601645598bc70fe21614033cbaf0f55016633986e70c5e2c94362868b0f521f9c2d98059060e1f8c03387e503f2060a183cb250d8a1ea434587e70ce619dc1c683070fca1f7c2d986950daa32740e387e8860f19cc1c387e1071a1f7c18a88cb06222c9436287a90ab61a54373862f04321ee42ec89af065e07fc1158bfa80b32c9436287a90d161a2433986e70c8a18bc3d5830700b1071e34a83f7097203cc23940598f5616cc2ad87e707f201643f1807f00ce0e7c3ce87e5072e235466684650fbe16dc0e387b880b31fa41fc869511960754188838d0fbe086458b87b90fca164c02c8465088e02ca1cfc7e10fce1eac34a807f0306019c3ce87e50b320e841cf87df062a08f41d2c2cd06610e861d487e1011a0e84434801f0f960cae3b587b8860f1aa45598b5e86071a5438c426188c21bfa0fcc6c5036a2c2c534854d0f961f842268621072e228c49787df0f5216dc3dc40678fce07e43f4869503060c0c35483fb07ee1b1403f879d091611bc130806712860c1c1958c510a6e0cfe5ac87aa865719bc23586a9097203cc08a83310fbd0c1e2ee8ab316062712181c6c507821ea4651426194f21b143d486d283f31f9c0c1869508da24fc1f585150a3626245de894f1352006467983bd12c2129c34e8b170d560b2c3ef8887171e0cfa0c1c6950daa01fc3ce84eb09f626e42188b670fd20fe4236848b0776060c3f28c9d15421fb20c1c63d06d2118420f865700ae0b440468cb90305064e00f87de827329e42f8410391e2026409c8408808b17545c0401384ae1fc400987e1160a0c5415040138fd2095c3f8801306f21eac02287e509f21f9c0e08784808b1fc41d4801306f21eac0c9879d00fe13e43f340138fd21fc41d481810f960c0c08183f900261f942ec836908c2064c20e879d077601fc3f3845d0fda2d942d9855b18e9004e3f883a903021f2c34c80450f56178427c86cb09021adc00941038fe20ea40c087cb060607e2022c7f10d3209645a185b907d6178400987f30d6623d45c183af173e32ec3bd401387d616e43f886990606095c36a8261080e1b84202844d0e5a1fb44ac88950ab608ec11e80130afa21240818cbb008a1482130c699077615043f689590ab60efc11e8c73162d07e63f885cf130a1fcc53e8c5d11a9064e3f881810f960c0c3f1832900b61764266846101d60fe4130819304b2196418185d900b607e42668c9b01d61f8c3218a7d0b42120413a887102160e92130c7f1043725c43f041938f961eac0e98c11195a05040c984ed09fa05ec3dd88d28317175c10d827a830f1474562818712c6062a12ec51d12ce1bea0dbc5c10fda1cec11b8567036e12742d8822b06521d14412825d04c21f9c5f38a7b055e1aec3e54261846e159c11585b10e8a1cec3f981b708da170434c85b1046e08bc119822b0d6609844c483e9133a148a12ec825046e159c11585b10e8a06dc18387cb0f5a2f9c3e087e70e7606dc2e08237045e08cc236826104ba253a130c6b30d320cac36d8671196618dc2b2878c84bb06dc39d846d046e159c2e2869904ba16c4115898907d20fbc2d587610ce6225c483848b003209823e0c2370b62159c11587450fe50c1e183861d0cb61eb4230473b846e06dc24e85c50b6208ac39d881f07ea148c31d87888e7708dc2b3822b0b621d140db87f10fe6293c1ea861908a21cec5fa41ed88c213340f684df0aad1eb622887f28f13293c3448788836f08dc0db87a78d5a1fa20dbc22b046e17142d88a750ace06dc2d54789966a2a123c1c3110ca90286183862101411dfe369867314b11cee2b3842d1476296423086730101085e10b87ca8e07105c23d8cde8bcb0cec00644b184361f2a220c6590882124e2348c57011202ac0d2c8c904a9060e29a855683031f8c1bb81a50e060ebc1758183030220ea175cb3105d60ddc37d8b4318b61b3a04cc09913fd0da626684c707f906963f187e9034a1c0c1bb86c5130a1b3c2f287f30bf2180c30386b711160da423084c10a62155c056865a834b1f8c3818377034a2d0c24941a58fc60ddc0d2871f0fe61fa41fb86990a6230ac3f3807f0f3a130c25880f315cd1c7e1bb8984834b1cec3f687e306ee0ca414f86c5130a1fcc38f81a50f391d0e46687b88e771b5c3f1471f824a1f8c1bb89850fe6159c2ba83770d32233459883af0f7233543a2822b065a0cbc0c0831910611bfe65c85568dbf1fb42df87e48daf0ddc64f46bb86ee2d0c381849389260da2315c6730cf20d341c68c930bd7015c43745e58d961fc22e1c94f1352006406f45b5862a23a22cbc6930a4a1b72282c9cd0f9509862fc85ff0c0e0aa415588bf04c20eec1178690849328d43e54185830a092448b44db89fa10c226cc0430b862d1a253c6a107d62cf449f4473870e0cc418a87e087fb1f9c1ebc07f0f390ed618387ca876332b40bd40c981922c12073c0e70f550326362837912da1eac0648c1104a60032161ccad0f550abe2da87f6854b05d414b82d30b4d0a8e345862a83d711e42f2403f807e102404c812a82070fac34a8c4d094e11d437781030ded011637f86ef008a03dc25240fb87d62c9c253847301f6221a0d4c603185905a625d8872817f17f4302877680cf2c2c0334083803e) (ReplayFast.packedGroup 6 0x73c157852791aa1fca0c0c7df03021fc2157cccd05261a0c24285f70bf210bc0e88125055e149c5688005120e2052293c613000a1f8a157c42f0386074c36a853d199a0a4c34184850bee074418f86850cfe19e458e83f7186a183c36a85f908ae0abc16387df08a223d441644858c7e333220bc3150a4e1df4392877702a617a41af403988a600e21adc37111610a86086814284ff11e425e841682a3107421282a10049053635c835b06ba1b3413f8151029a121230bc617190114be29787f29093164c0464123818a048a423c1d30f5521161bd87aa9083023c45447b585fe0ee23b6c6ad0ed90b8627c87aa84870b84245820b048507660ec87aa8f631fcc4c387e08f5f0d443dc45f18bb21f6a147c28f0be10c1614688a9060a0ada259c1631439129625984a48f17006c4a6478788f22c320c5c2ff03151db60af89bb0019182e1bf8b648967062425940038ab620743c58a4114de0c6c118820308de24f421c8a190006182a387c34d15620922320c3771235025e22981d7140e0b14042409381260ca412b87f3024a0ed43048641012e1c3c1c383a911961a6404787870f621ebc5038ab712520212320c3870d320ca409288cb071e023c32087870f6a082c3b647879672144c592476d8f5e0c545024641876a095c1ab88648c132aac21bc6090fe5024e3f9801b01260ed421b8aab0c130e1c3f044378b8e270a049c7f300360ca412b87e30c821a3421b81ff012629f459585c7117e0dac1678c5f07b6177e600865481271a6412285bb046e16f404944378fc61904346801b129a09142ba8125037621042a686c7086e177c30487870eda18e41728c0a908319a4431483d95561f821c9c5c1072608dc50b466188b619823abc5d30d1a1d5a41dc2910fad20e645481e113ed20c600d85050b0e2f940168892905f278442a47a588be142213cc7a500fe209a0d2c1a504f1205e23289a2902307fc15f4117810e1e4c2c98117172d1fee05d870a8fef15c414785f6888b17542224499893200bc59647cb88e20354246479f8fee1fec03f879e808b01143e5418b83161f2a050c0a10f951f5e60787ca854b2e9c3e5429f853e0a92058c0b10f950a8e15187ca8f83273c3e547bb853e2e823d6cc150f95094e12987ca8f1b2fdc3e54785925e1f2a3c0cc8f0f950af615e87ca8ef72a5c3e5416782ce1f2a3bcc8cf0f951dc645387ca8b17162c3e5476b94da1f2a3a2ca730f951cee50187ca8e5b29ec3e5471995121f2a38ac9f90f951c364c087ca8dff1cb43e54227853e089a026c04d0f951b2645187ca8ac315843e545418a821f2a22ec45d0f951aee5ea87ca8b1f163c3e546a994221f2a352c29f197d197e66087ca8c6f1eec3e5462d992e1f2a314c6290f95188e43087ca8c4330443e5461d8c461f2a30acc090f950ad615a87ca89bb0a7c26e4611908a1f2a2f8cc130f95059614f81648bc3278c3e5429d853a1f2a2cec29f15fd15963c087ca85eb0bd43e5452193a61f2a0bac29f02e913ee4ed87ca894f23143e54497913a1f2a037c06f0f9501b603687ca85170a2c3e542b185621f2a17bc2f70f950a4614887ca851f0a3c3e544898c2a1f2a239c29f0c5901ce03987ca851b0a343e542ff85fe1f2a110c29f044101ee14f807a85330a7c14c4297853e0a5a236c85f0f950ae615c87ca85770aec3e54223853e088a15bc2b70f950afe15f87ca88af18443e5421f843e1f2a182c3050f950fbe4318c3701e6282c5c842e1938e1242153c37712fd099e246866b10ad081e3548b62807b00f454042018d3208dc2dd824504ce0804049c26501262b0401b8715186d080611b8c23040e0804376875f0cbe0cb42cd80fd07d9099e1708c368253010c0eb826714c60a9c36440d381a604a21d0c6a507d2210a1cfcc53115107261a8808b0392235a144c2890f95025e1ab8b5c812326f4048809704cd051e23789f50e461dba062c147018a05221c6c4610ba6196a183c6a90fe50a861e98b2c848b16ec4204085810a2aa210cc2ab0552098a0fcc3f30d5a16ac4f8822b0c5e23da0e3c5bf0782122430b8aba838327ec36d822b108d060e2ea808082070c541b682a080b30f1c4c58b8c803718743e5401990ee1f2a009c6730cee1b9c592862f00b200643f283f700261e7400d868d0fce01fc3f1838d0fbe071c064c95b0fd1006e34a86770ce61fb4347855b162e1fa424b84ae80272c9400c87e50b720fdc02c87f10ce61b9c3178677003615d434687e7002612bc3f484a701921f8c08187df072e32d43b841038fe21f8c3f285b9108207043b840c9871a1f7c42087b919aa1de2009cb2500321f9433986e70c5e01641fb801b0d1a1f9c2dc86950cee03243f484cf08da24fc1f5898901e6062424680cf00261f8c465838d17c61f7c42087b880271a542dc87e907d61674092810300261f7c59b801f0e421ee411a870c8027210400987b881931f942dc83f70fe21a5425c80f3022a1f7c0e3833110821f8c0e088e280371a5433b86730fda1a3c2ad8b170fd212fc2574019964a19cc373862f00321f8c06487e70d1a1fb42d9855b070e1f841c687df062a232c047831104321ee42ec87930ef217e43ce88fb0afa006c5ab40c980b21fc400c87e3070e1f8435c88cb08ca0c44243868f0ba6115c32d401987f601643f881830fce))))) (q (q (q (ReplayFast.packedGroup 6 0x22a41db88170db50a0e2fe828286d713042968556859f11946484111822210820e9c4890f0106c634688bf0c7613a4635413f859e177c62f40218b6217142dd8a750042074c09f881f0362293c30c878907b618ec2b98a3a83a716c42dd8a750042074c5f3882483a7074c41241f9821e050a0e9c2570b621fcc2dd8a750042244c2b381d3065211441b687e90d5a07ba0e9c72d0ace1a3428883d5120a10c423d88dd0bf21f7c5e28c2d026b31843f0402180421f8c53a87f30b7617142d881350fca118402b8a3b0fe207e41c683b5070e074a0fcc7f300ae1fc42308a3b0c36006c0fc8430826b29d412f87e714ea16ec2e287f30b621f941b5813507d230ec2544135978a159c3498a870b4a18bc09a87e9079e2ed42898bbf001a087c567845b87021f8209ac6b302690f3e5e285670b4a18bc54386b30d261b1c2fc8591176a0f64662800c86d7159c12b87df06da11443f486ad03de0daa1b6c7df08a212a21b5c6b30d261f7c22886c70fd217e40658a4a86d311943c141f989da074e4228984819719d40fc406389e61eaa010c5c10fda1fcc01080cb03a6018c2dd85c50fca04fe346836b0c321fc2031c5c10b7617142d882570fce018c1b4836d027e2e4c40f436d8f5207c21b4c7e1196a28a402b413f80c601fc3ce8567178a0c7c09f862d058e189452783d90f9d04fe3d582590c4a04fc270843083a71fcc2dd856701962f1401085b10d8a1acc0e987e700c609641638cb50f561d1409a838683a71fcc2dd856701962f14010849d0b8a16c434681d307ea2424180843108f631841b6424f8d662b720e9c68d06d617e4396837711e9032e3ef80210fe6114406581b780ae1fc20d8c5c500ae207a065c7f3004206dc53a8ae90f3a1b1422881b70b7617141d485b104ae0d4c06587e700c60ddc1bc8cb50fca0da43d5832d03a6188465689b681972f9c3f240218fe617042dd85c5075200840d881b70fd2093c065881b08f230bc586424f8fe600840d887e90b7617142d887e50ace1a4c0fc413b89e21eaa010c7e90fe616ec5e285c10b8a0ea401080cb103612f41e78c29027500862dd85b104ae093c23c882507e623f4010436d8fb22012127c5bb0b8a1f9c03f879d0fca2f141f989bb11fa19dc23f8ad1117106c63f985c10b7617142d882570ff21ff43ff86ad07e6159c48e824f03de200445687e700c60db41bb83790361070633e86810d7e070220fc34d187a21ba1d3c4f9195507ae34c81ea867b158c678431d84f2205218dc4670622195a133c7ed16f21f92116c0d90fcd07f618e831b003a1bba02bc4eb00ad060e14d87e682fb1a4c56540579622015a054c20d18ed01f60be87e680af02a402b807d0fe613dc0bec29b0fc5032e409829b1045015e02b80cb02fa16ec3dc417d80ae13dc2d8817d0de62e4c20f843082fb032c60d8056819713dc4dc80cb15e60c3402b85b103fa196a065c30d00ae16c42dc85b313720b4432d881b08b6060c218405780ae2fb2063c209144d015e27f87ab0c1e13dc03e8aa10da619d433c867309b6031c0658bdd02fa08b43ce8aaf04ce015c1d3819d04c20fd4209833d0fbd104e3078af9183e298219ec2450bb612da133c553099a195c32d85db0c7508b63f387a30fd105f6065860f09320ee426d86d30cee19cc27f87ab09ee01f43f9817d0f3a0d5c437833d08ce195c32d862f0c76104c28987e70d2603644af86e282fb183c369867517ba19e455084ff00fa2abc261805702fa0e9a065c0c70c1e1b4c3398aa109fe1eac27b85dd05be0bf41da80cb0f3a2abc3f687df041208b4261817c845b098c115823714c21d9452c417d8cee19cc299890e81970bf40be83b505be1f9c06c87ed180a08241338a7f04c6124451c87cb0872221c116884e818f136c3dc4057893222a41c284670cae196c31d85f30196176c1b38057018e050226dc4f70fce0c3430784850f3a0b4455084ff0f56036424887ed07821f9224cc1cd0aaa2b1a242c1df1359060e307842d0ad21a240c1441f88c2173448542d1861a2d92126c55d0bfa15fa103c0d91471048e3ce87e700fe1f8a054c4f70fcd01f65fa807d0c7a121203ec60f0c7a01f42fb86750da501f62a7863d0c1e154432b853505a20234054891505f60bf45b3807d0d560d4c091824d00fa1aac29a863d0c1e154432b82fd09ee1a9c5b384ff0f561e743cf82071042256c40c424d80fa1aac29a863d0c1e154432b82fd05f60b4427b890d011a02a42a786a716ce0fe41a984ff0f5624542e9841f0932136a03ec5f50a6a18f430785510cae0bec16887ad16ce01f430986d280fb01f460f824d072e0a5a309c68909fe1eac2a7863d0c1e154432b853505a20234054891505f60bf448687ad09ee2d9c1fc85db083e12645968009052e0e5c1a984db82921e743f382078f46081a242c60f131d081e10387e883870c9419381c300190e1e27684da86c317e4149c9070fe1070e149831f03860ea40c0867917dd070e0e180e90fc60d844544365870e1fca1b0c36117610abe34f87de852701cc07481c302f6138c1b2824b0fad070e0e1829316bd070e0e887e30386074418f82af030201cc35442af855e073c46a428985121f5a157c293024a1fcc5d78004852707440cf82af05261d143f182c7075d0a4e66682930d06121430785f6855f) (q (ReplayFast.packedGroup 6 0x14c406e80d901aa1f9c3f680570d260f045d2848b040619bc3338a430f3a1bb4557871d0fbe27d419845318e561f9a296c35103a20ee20e3c7e5038e1f9a225c17b057e2e240b541c797261fb402b81c70c1e10b431d8af3174a07fc3dc8209076a0afc0b6865700de11a2219c5cf1261071e5c987e708621f943f689b90866112c1cb8ba5038e07fc1da82be8a1f0b2c47787668a1b17343ed44b78d1a12c43148561086213bc00d837f096e142e34981c30fe1141e28980f311b5140e2e68ca489fb0fac20344f3851a04e40b0836689cf139c1c844f18a260d8a276c4b50337066c1c844cf82ba0032019c073006512060ae86ba887315b41a283630b5e136c1fa43ef80de02ca1dec3a508610bee17d8c8a82db05b428543b182da143a1d5c16d0a1901e60b6807882f705ec3d543a589fa1eaa1cdc4ed0f5507160e287aa80df01bc3d5417982f21eaa039c0730f5503a607487aa83ab07543d541cf839e1eaa0e8c1d10f55038e07187aa8733140c3d543978a0e1eaa0b0c1610f5505de0bb87aa82bb05743d543918daa14f21c7c6d50c910dc636a853e86c71b9c3f9435f8a6a1fca1a2c6470fe50cae1cc87f286430e6c3f9430f87221fca182c38f0fe50c0629b87f285c719143f942cd8c7a1fca162ca7d0fe50ac637287f285430e5c3f9429b8d4e1fca14ac6ab0fe50a3e25e887a829b0dc40a642898d460fba0c3c69f030d0a0e2e28706822f0c3c08b426f8ab62852130c6930db1097e1bc86ce84a710b43e04077800e01da0c2c68d106101ee03d818484971a8458b41f18b8e07c2111c6c10505088610b830483a7133413041c38d661b6a0dec6631721059e217828e82970c3c2f84139864a059a083c4cd16c103c62e38a3a81df0dfc37f404d80da013206fc30f0f2503162b481d2808b006c02240a58d5a26ea051c60f15f1027e10e888480f703bc54a849d07e901de07282a080eb0a442fb407180822572035c07f0fce18543c0404b96f62c1c5f48b43079d008635f869315821b6a009c68d085a0c02002c0830fce01fc3f880050fc2012c010825714d21eac035851300261fcc14d8cb7173613c2035c04b01061fc400287e10fce01fc3ce8021003e1f7c5388315065e0cc43d88a6912d6179c11e82cc8043012c00287e101061fc4010806b0d263342035c06b0fe5008604187f10f72008400287e100e233ac02587e700ea0b7c1d582e50a9a25ac035844d0fe60a6c34986bf0aea2d7c36d85dd0c5e28944a08654804316c42e080210b7604e203ac0050fc201c467587b900961f9c04187f100fe1e744b5806b0fe60a6c3498cb70d7e2d7c36d8c03076617742b4862f033e17dc3fb827d195a01d4245866f06be052c0bd807305622a3a03ac57500fe32dc1dd8587149e222c25983bd0fc901c602580830fe21204035c96b0026144c372819d0a8a11343d6404b8fce001435287e100fe1e741d781b50096007c195404b94e21f7c1d6831505c60e92007c7df003e1ee2002c00f0f562c2c3f3807f009600143f9800f0f56220428980830fe2004e00986c88097020c12f400f81061fc400784f3145e1a24369400f8fce01fc00287f307321f9c03f80830fe21e740e1804b199a13cc0078071086201d430787e700fe00143f9863d00d501d61b18295076101c604185070fe1012e00780830fe201d4025808700e101d604480718a0e01ec31084f30c6e0032025c7e700fe1e740e1808d00de027c025807102ee0d9a038c0830fe21a243f3807f0f3a33340078071001a0a6427987b3145e15a43f489a9077601dc2c38221179209bc26780c480e3020c3f8829516bd012e046807101061fc461087e700fe00143f9808d014a028c041804b0fe101ae1b385f702ba15c4006404b885e26e45fe400f8fce01fc04187f109e6003c03a802900d600ac2188077000a149a007c0830fe21f9c03f84f3001e1fcc14d8cb7145e1b4a007c3970fbe29c404187f116be1f9c03f879d01d2092c0de84f3001e05b446a81cf009605ec1b1822300660eec24889a9091619bc23883210662037c078810684471f9c04187f103fe088c10e87ed174a1f944dc82fb0f25088e0ff87df0f72088c1a28a2f13dd06f63f3807f0f3a03a42798073049620ec5af408381061a4c53887f319120e5c58240838d8a1f9c03f8083160a0de41bb87ab0f3a18846568253001a01cc21c824b0a5a0b1426b8621195a01cc1258289037914b63ee86a90fd9094e3ce87ab0f66094c3f48ced0fe510e604187e700b21fb41bc87ab00fe1e7458283770c4232b4039824b0d510b1604183790f561f9c03f879d160a0ddc3108cad0ede1c6c162800d00e6092c21c807318062b3437d854d0766306422682df0fe60e646668b1b011910e60418b0506ee0de43d586210fce01fc3b7871b058a00343ce8cad0d8a0b040de42c58f3a1eac05a87b30b861fa20decccd00e6092c0bd808d09f605843d28b1a81071f9c3658b430d9e263433486b508720ebc1d68777058a01fc0de82e50f72020c3ef42c5865e0b140de44ff90ce0ae227cc37f0b9e0a92076c29101d913c62798507088a10c2275c44d1355136e29887f289830c3424244a98c0e1b1a18dc6b30d261b6c31789070bf20c6a112c225053912662b98650827b1934325813c879f0eb4172888685b3190c16c8522870f) (ReplayFast.packedGroup 6 0x7ec1b3819509cd067623c8b1d03362dac05286ad0e661794272410b83061a2c23c8b1d093a2c640da8359075e0dd428083b312d60b7c2778139086200342c780e503fe2c241dd810a8333060c3f08a691631063e5858056821710c40c183a9031e2254414880b021e042c612839117be0a3a0c7c0a50e8a20220a8c60505a9050605185570cae137c1b882b0820f028c32940879332021a071c3791751028e04385f9120e06da043c0570202021c17180a309be13a41cd81d3020e038c13c4107810e0b8c08080a309be074c1cd84e908c21f8c0a0836b01d31f9c3f487a30f39028e4cf8087827a028c1cd80870bf2015c3f182590d9e1fc2043c1010146137c04380ab02820c3c05782fd020e272a051cad10202118466f81510cb2028c056c311015d028e22b80570bf2028c0c780ad01d1063e08084610cb20b7c2f7845700ae0a6c2d3822b031e170441988cd1025063e22b8057031e189c419418f88ae02b62fc86cf06ee1f8a051c5f900ae02b40518198815b040423086590bf2015c1fc80ad01d6063a056c05708c2066417d835f015a0c842ab8227098e1b3c18e41998f921ef41bb86ce831f1f243e286d70f79054608085cd0bb2337c22b8ad108ed050618281cc8203015c08087f082332f0c3f341018202183400d84490bf210c4401839a82031fb40808b1f0b7e31c416280a30f7d04063f2810102320f043f341198bf22b543f3410180ae11242fc84e9020231c408c881f0862187441985ed041204f4416869710b20a6c21c83630456144c13288570b060ffc4ba413d89b60c1c1b1411982320b841bd8968823313a430e410189d2187417080570bf2040440188328203015c22484730bda040408c83f7023a1fa2080c2e100ae112423985dd0bda040409e80a30f7104f61bd8057089211cc58f855b0bba17e42be86cd0cce1adc3f2869707d60efc090c4a5164d04062fc8057103e1f2405183f70ab61a5408e882d12b20fac12588fb03ce0b2c31c820d0f1e1cf4377823f08ea040208ec4db060e05a208cc0a305361f0c26d836281d3216441940e38bf2097a059c2dd071e069402a80af861e0c1404640ab8bb2118444440a38b9e0a6c1b18551033a2fe2050c52f0861021e14a836280bb0094162829b06c6137c01282c5061e0bf4182808d00ba10c402b802505360b1418783630a7631fc17e8305011a0174043850d01ba2bcc30784130932195c0b684ab095a16c405580af07720d5c0a080cf01d2038c00687f70fce1f943f687b90782082449e40878d1613bc189405d8c3e117c32b4025814200941f983e91626015c3f38c3b0fd100960128bc50d5a100402b4025814610ac58980a116221734043867505a6169431786430232009402e835104a200241f3813d0875017605085cd010e19d42d28025023218bc41782ae804b046405085cd010e19d42d2864305a619dc0518b1300ba0c34012826d04d622bc50440259626015c05085cd1622028c21580870cea169408e864d004a1344169867702320174186864308422e5c223800715a612e42898539011a0f74059411d8142173404382d31626028c33b86750b4a046402e805700c60484219405d8c8610ac58885cd00ae09441ab800b00120f9c08e82cf00ba137c21184d115a6236a08ec64f0c9a0ee462a8420804b107401284248233021c33a8aaf0f3a02842e685a50c8619dc0518b1300ae018c36884df035e0b3c08c84d1038e13ac2a64119823a236a043c0a3162602842e6806309c2137c0fa8087022e054408c834111b5046602b8aaf0f3a06bc58884d10231054605085cd05b2094208bc33b03ed021e0fa80a309be138458980a11622173402b8347048e021c25c8151011a045c0f1835109a10546186806300ae063c1dc835104da13442128121889a15340d7879c82332f3c0a840878232021c0cc808c810f021c08b835102410466215899b098a2b4c003811907ce21220fac0a301422c4458985cd0da6148c326815109be1384031805703ea2abc3ce84d1035e236c079822d024d07d605180a10b9a1b4c29184e30b561a0c4b5842f0676190c14c83670c5e0aba051c0a10b9a07d414b800701460a7c21884590c3e20dc16784330c86110c210805d155e094436982d38cea19cc2d5429f8c1e30cc48440a383ea02842e682d30b42168c2cf88370862183c05182cf0fde22a414f83b485a702842e682d3086202842e6861f059e0f4c02b41f58142173402b853103ea0b4c218861f059e0f4a0fac5cd03ea16840518837086114c619d80a10b9a14c429185a503ea19cc0518c07086114c605085cd150e18bc31d84310c3e10ee16788a9055f2c8415786da852f2c4c05085cd001a10ec14b82d3086202842e6861f059e015c60386750ce616ac1e9c86f06d90b4e307877e852f17341e9846508b210c431d860f014622a432982d3052e0ed21e9c5cd00ae242c218861f07a610cc32d86510fea168455784d1083910ee0508b130b9a015c52f83f3086211641cb83d3084200d402881c78f3a08b4634419b8f0e066c5b540a196260282032c60500ca0efc21d40dd80ae1e2430c85c70de618ec24c40d5861a14b2050c0a10fca1f9c5c9872a81431f9c06a87e5038e2e4c03183a901b21ee43f6879d061a2e9430b889903fe02841dc40d58fca071c5c987e700c6))) (q (q (ReplayFast.packedGroup 6 0x4aa18ec5c1037601fc537831d0f9a082c0e3c9b10a9a1f740e38b3a863b06ec2e0807f008624d409580f501f2082c62542dd835e15343ee80d91296016451c8a7f1461012e3dc87f10fc6078401387ed05ba009c3f682a1196a012a16ec35304361e742c281cf05b9012e5a0804a85bb0f842e0864105160c84293806f02f6057465885ac839f073c29341e18fc60014013414180de1e62082c0050fc5009e02b87f1020a0bec0134105804e0d943f6831d004e02bc16e830f05f20c141b2806f020a02d4051846c820b0be4242806f03c2119c082814105c2134a18ec60306110b763f887b905ba1fb40138603061e02bc42c8467058a0bf414a42dd8f72009c63f8027061e02bc01382f505ba1f7a189cc7f0fbd077618782fd03b90c2661687e083bb077c18781dd015d0bee1b2825083bb119c0ee84db02810b76135846705290b1e1a680f6804f0b7427b87f10fc6009c16e894505c1009e3ce87e3004e064c19481810fe21f8c17d83790fda0b74013825702060b1c3f087e503a62fa42ad83f7023a1fa434e8b7b1686092c11e8c7285f70b8416ec0570fc61f9c03f879d05ba1f8c01382ed803e060216ec7ed004e0b743f141dd83ba2802043c08716c90bae1cd83bc85bb1f9c03f879d0fce1fc416e837906fe30e436787e50bf22d9216ec2dd12e2149c3f042dd86fe211c037805517450abe423832106561de4046806f08c626420fbc925057105fe1628718804f1ee4013813702fd009e3f1817f004e1fb412881f704cf0a843ef4251957e1f820fbc3790b822dec5f8864112e21f841d682e503a6091429481a3834615ba0e9c52f0e8a13d4218417f8fc61f9c03f879d0fc6009c0e981b709b61fb43f3837918721f9436785f90c0605fa0e9c7e30fda009c0db87e703ee1b5c0e941f786f2133461c87e483a71f9c1bc8c390fd226a436787e5077617e40bf84610116144c3d6854b05c60fa455c417f88c2022c0e982e30f5902d6166813c8117022c1574027804e02d43f140b7996a0eba05ac3d70169009e0db87e30e86009c05ac2e10fcd009e3dc87e3108e009c26684610aae028c1af84fb0f5a0b8c63e83ef0119009e3f680b50bf6180401380b70b821b143f287df07820a8465a87e10b020eb435c8a530cda0bb40bf8308804f18042fd8027016f15ec10582030d21009e2e0826b06521f944b883c116a61f842c0829b05160cac2ac813d04a2009a05ac0b50fbe212c15087e0816b1b14243868f0fda170434c826b14de0b7410587e504ce0f044a1813d157615f402c815b053614bc3f48559016a02dc0fb8bb285bb1abc3f242d38516133a120c66b08e2207412042cf8a1a02ba163c0870c150ac617b84fb055f0d7c0e9428d861a173c084402380de05ec0b0815d0a121484011828d00190a7e18782f4852f11e425f89e685170c94279426983aa22a2108c23b143105e6108826882ef0ed433b86790bc20adc15f828b02f205dc0378073011a269c006428385fa214213cc949010909ae317824505890926117884e819717340654109858a196423380ae81ef09240ea886e81370c2c05740998c5e015c28540418d1a188c3dc402985760adc0148078807f00fc3dc82970fe21a5413587e50b720fac60681c30dba18bc31a852500821fb413c86e101320f043f382e10ade13043f140418baa13043f182eb0a820dfc00d8c98807f00fc14b87f0807f01043ce82830b761a542cb849f181a070c36e862f0c6218d428f829f0fca0fac54c804309fa10d44e487770ed2026c01f871d14b603dc084429f8aea222c23080a30ca1010614185750d2a049414b87f1093e30340e187df0c5e2abc3f188cd003601043f2888b08c21d5c32a8ba909f60e5458240418d2a16ec36e8525038618d43188c0d07d61b2c1bc804111360ecc176829e80831024020829f939232ec483429791a2015a141c7ed0ab623442dd869500ae1fc40e186dd0c6218d428f827905061f941f589590dc208c41e28bbb06921c5c33842838d2a015c3f881c30c5e1fb446c846105061f8c1da8295810e195a141c3a7030509e6292851f0df60a1a136c1df0aad09ae24e83f90f72234407540118b7608dc008826b07da20fc2cd426b8ebe2bac1974247953215141f8851715f503fe226854301fd07ce23c81f2847f119432b416d885e10b41d8860f02da089e34586d282a323ec0a888948213042437783eb04620cf413240f9808603d407c80fd04ca0a0c57a86f080cb113c03241fb909e31143618b7e83ef19fc2be83490ab6128c16284f083eb0b3421840a7814e01fc0f1cb130fcd06d61ba887c83370fb418140a780fe1f9c3f881b50336096465a82c7014e1ee418f87df0d0604ec1cc806b08621d1422b8291150616a2053c073014e0dfc15f844908ae073609d8430836b1ccc10d419b8fe201fc3f3894510ba0b82036c5a5027a0fd2011c06d089210fc01182be83331f44201419587463232085c7f10306042c36f87ed0fca015c58c81b5031e1ba402b86930a0213bc57085490a9a10c422785dd0e8a28742ad8b690765042e02b818302161e743f681bb07f6121c0ca81990a0213bc2a6819b08622ddc2d9855b0bba2c0c2be826f038f10d45e8419996162c620cac1bb0685042e0c18199163206d41a181830d1611e40ce810b063e1ac408a828f0f6e) (ReplayFast.packedGroup 6 0x1f8c3f8805d04ae034c47d80bd01ab17e411387e681a71fb43f8803d002a1e7410681e3035e036438040478fda007408587e30fe201742d988fb049a02f40a886051369005600e810b0fc6005455787de802b04943f6801d02161f8c3f8805d0b66114406987b9041208dc5118919112a2d4c13283ed05d2005402340d3803a04943f6810b0fc61fc402e85b30d2600f412b88e70d7e0dbc18a85b50f2227ec4c3883508220d7414085e9045616540a78b0f0fca2eec44140bf863622a204ec1b9013900c63f685b30dbe1db40998031125900f601e801d0fda180c48340678e3e1f8a01ec01d0d261fb408587f10fc6015c02e8b130ab616cc3f3806701a61ee41048ac9103a289c05f879d142600f406a8a430dba1dd428c86350e21035635e8a31109e1514118865c817f1f8c02b8b130fce1fb402e85b30ab6007434988570412289c55784110fbe02fc2288b011445034e00e810b0fc61fc406a879d0fda01742d98b130fce019c05e81ff040a083406f87e501a61f7c3f5834b038a056206fc20d040a0f044a185fd0d21019e302806681a7007434987f100ae104400e87f100ae114434987ed02161f8c02e8b130fce156c06982130dda213c3af86310335034e02e86690d7e0e7c3f040bd861a00743f6805d0b66015c47d8a27049a17e430287e50bb2196c329844d0c5e151457e830280d304bc3b4404b8b82255c0d78549157e2bdc49c8a1b024e2b140e3860108aa1dcc382872500d205c405e8156804f0f04121401d8096007417d80d2803b009c069814b0fda007402580df01260c4a06fc09b076a1ee41a587df06ca1f8418a81950bf205fc06f87e5031a22540ff8103057d06361e2818c81bf037c057419586ca1f8435c86c68297034c00e804b02961e740d2809a82971e74069804b05f6012c00e80d3076a0d9405787e100de1ae4363814b0bf220420a5c04b03a200741da80af00de1e643f287ed01a606542e082570f9a2e942fc87e707c200740258365015e0c141db814b00de10bc2364195832a06843ce80d3003a012c0d2c77b04a106863ce87af0095065600e804b01361ebc3ce409b853e026a069c0d3063a1fc2099c5d104f5034e3f880d302661f9c0258c7f004e012c3f681950f3a08b40d787a3178228b459c81270fd21f942358506832b1e743ef822d035e04b45168491002a19bc0c64133803a012c38781950fbe04cc02e4195809600743dc83510f6a076c05740d381a61fc20c6cc53015d05ce17f852c81a705cc0698257009600741da809b18fe0d5a0b9c04b00ba012c00e870f01a604cc3ef414b803a012c1b2830f015e0bd4037844a8267182402540d3809600743dc82ff01f225ac182836501a611b4081c06f015d034e17f809b02ee0b345f940a9897e04cc5d681c902920be41388c8c8093016c2e880a90291007602587ed0092007402e804a8153063417c819481370ee40ea80ae803b012c3f6801d00931fc40d48436803b1fb4025801d041222541898209045208fc3f2401d809631fc013809b0fda012c054879d0fbe040c21b86050bf21a543dc830d035e2adc02487e70a02031c2ec87e5003a034c1028210809306bc5e087d101b21244103812d079202fc02441038fda009c025809b01521f7c3ce81af11f608141068b130fce08b45e087d10f9628e409681a10dda0122069c31506de13bc21885dd02e607ea063c65309de07d2054c79d0f7202a41b280d30fc102a658987e7061a17e40638a130bb21f9451383c1154602a2069cb130fce0c342d98c7f0fbe156c47d857d1286081410683bb078e1f942ec80c71372135c069814b015d034e2ad862f0c9a0c0c11183e9109e108401a80d2818f0e5c03181f50ca5026e02587ed01360b4c3dc87f10206035204dc04b034a009c3f6809b04ae176c3f28c7f0fbe031c42c826b0fce17e428084988137012c3f681a501361f9430b81e28137026c3dc4283861e0a0c057423f84d6082447d85f9061e02bc17e823e834b012c0d28c7f05750b4e46c87f08577012c3f685b30fbe1ee4104826b046e23ec13185f905be195c23280ae834b1fb4025805b06a2332c18685d9168a06940ff82e312aa194a15ac3e10941026e04d852c8207180c40140498dfa1df4024852b012a151a025c04b0fc5013646f81a4809701340258027056a0bb408142b5804e2c4c00241038f3a040c0c0425f85da1f8a026c027009a1f8c151800483270c9c2404067878e2b52026c7f10fc60134013804b0fda161403387df020706ec15080b680cf01fc3f3837f04ae040c3f0852700de097c2ad85b3056a0a44033404d8fe21f8c02580270fda0014026879d0b0a16cc12b819302061f8412fc3990276073e3a28430809b00142c2804d0bf20dfc4b887e1073204ec2188291057501363ce825f07c22cec36783bb160a149c0e7806f009a0b4c0bd42bb857601bc29341e18b82082406c893d078e252c0d78a7f1472093462c404b809607843f3831d804e0a9e58c84ef0a0205b421841e1890e078207cc6d300c626e2076c34501d9012e3dc87f10fc6012c2c280268097012c3f180270fda03e41508cb5153e2d0c5bd8be914aa0f3a07cc1bb054e1f7c10d83210a4e023c037831d0bf217ec300854d0a9209ac27d844d057e19540ff80f90fca28c42e68515072503e62e0804301f2)) (q (ReplayFast.packedGroup 6 0xfdc0a48bad0ce60362012c7f1007a1f7c55580250fc100f601e80170f3a00540e8834d19960f841c083b5071221bc1c5806f02f604ec491816b0e262e2414e403d807a018e58c8016807b1e7401e87df00b20074228806307c207443dc87af0fd2030c25f847911ae25f4054406380ca016201ec7f10fbe00a61d487ed00b2007434989070fba0084300803c804b0ea41ac8021803a1acc02c8693002a1fb436589070fba0df43008751081e1bd200bc7e70007007424381830fc602ac194801d0d261fb402c8487002e00a42e0802101720494602845b004a018c35f8a450ab6000c56186f90dda1b743b1851911f20fb45a7859b046a1c2205ccaaf0f3902ae0108015090e0ed400e87ed00b2005c0148257004a25ac39d87df048a288c07c84510c5e0fa43f486570ca6036420d85da804f009c3774087851600340ae88a900de021a03ec1db114900be3dc87e9005e1f92013c22f062e0cba010c7f1002f009c00b80590fda008416e879c80431e7400b80590fda007434985c1120e18042fd86b30d96121c0c1801500fa2a9436e88f3050e28743aa802106f9021e0ea817a804f005c00e84870306009c3f14017890e005c02c4027824a021c5578059003a1a4c3f687cb0b8227043598a43120e18042fd86cb0fbe009c03e80610155021e0928015058e021a055ca39091a19bc0a382490665018602c801d00c22dc428b89e51461021e02c801d0d261fb43598a430d96241c30085fb090e060c00a87df010e0df4555803c810f016400e848703061d443a986f50e5e145c5bb8bd3037d016604380590fcd01f62e0820b0af215ec120815b0172123a02cc07d00b206dc00e8693002a0ed44548467038618bc14a4059802a043405581b7003a1acc3f680590b822e343f083b5058e1f7c4fd8aab106a18bc14a84610fca0f04551850e815706dc00e86b30fda01645c6801504ae1a4c05186c70fba0ed40e1862f020e195c226846108ce176c43787df015624a43b3846f154615dc40740ab8f421364402405980fa016462487b880b300740db86b3021a076400a86930fda1f7c1da83b90f721ebc3ce8059038618bc05582950fca119c1e088a915461f843498a9d156e23944c3883501ea105a086c1b7003a01f43498015120e17e455f87e111520e1423381c3018318bc3d6407d803a01f4043c2e1026e021c060801d0fda04343f188f517d217ec5298bf11686068c44341278d26046631a81c2821b0de43f140c185c2005400e80c1021a0ed423080a30132195a060caaf0181043609b80870fda005424387df0fca0ed427a80a302322afc3f082910e8a0adc0ff8b528183021c09b82e1003a03043f6801d0f3a095c00a86b30d260d5c3ef878d0fc20dcc6208a9d156e2fa45bd8a5082070e0412840e5803a03061c0898506e61f8205bc0e5021a04c2043c7b9036e021c05b40bb8c5e070a05bc01d074e1f8a052c0b70fc5021e260801506fe06dc04381b70f3a31243ef87e5014a032400e81eb016302fc3f040a5803a173c05287e907ea210a052c015003a07ac27a87e109d2073a032c0170fcd00c65ff8bbe802f1ee400a8127076a00a400e86b30d261fb40c1803100ca0fec1e08ba51872135436381ff0bf20afc15b8a431276122c55189a904fa02ec00b846b050e1ca439c87550f3a1fa410786dd17820794289815306fa01cc4268749001a046c3ef4065803a060c0148127006201943f28015076a17643ce80a5068e1f7a052c01d0d661a4c3f686c70bf217ec30086dd15fa0c0c31786350caa28742268a0c80cb1f9400e87ed0f3a261448380c105e617ec50980a50fda00744c2845106521acc34980150fd20db4552806502060a1a052c7ed003a01643598693002a156c2d98aa50dba0a1c57e87290e821d54181859b02a60df431a823b050a1d22018c1270052007435986930fda00540928ccb00621f941e08ba50d8e15e42fd86010fbe290c49d848b0426005c33781470e6e079c19b403199960d4400a83b5003a1a4c3f685d900b62c3c05887df054a23241158451001a1fa405284c50062156c450882a824f01f400e41038eaa0df2014c0290fcd03664cd80d881f319dc36940d989da12ba014c01d03061ee400a889f020600a43f187f100c71fb41e085bf002a25ac65e81ff09221e7406c80f900c605dc19f4029802a00a2081c015113e00a43f187f1003a1a4c00a87ed12d600942ad85b30f3a1f941a787850c5e1134181859915c615341f6819f0372069c3b087eb0dee08f43ef402991321f8c3f8896b0051037e16b838e8053277412981730f6a076c461802881870d44061404996de221a017c899125a13143b6802f0091035608587e28187074415a40c181b206bc48140bd87e601964c388e50382141a023c6f5109e1c9c0aa80c2807b24a441a84110ecd005600e87ed007a005402b80470fe1005601e801d0fda0054023c37b116900563f6801d02161f8c3f8805d007a00543ce80bd0fbe011c3dc842703c20352023c7ed003a042c3f187f100ba1a4c0d78b770ab60e043f086bf008e185c0328cd9018218c411140c18ab61da437a81fd0ce21c2c3fd80c1024d011e00e810b0fc60d2c3f280470bb207fc069cbcb10dd02f600a879d0fda007408587e30fe2017401e8451017a1ee410485bd073902f63f6801d0216) (ReplayFast.packedGroup 6 0x1a4c012802f0fca1714094822b133a169a017c0010b8e159c0098bc50d1a0f545b689050bf210c4616847b0269009600085c70f3a159c346872d00361e2c3f288bf03fe010c2e283bb03ae101c1158b4a804300041a3834b00f5005600a87f0803b12fc0fc4015802a1e743ef80210fc6060400e802512e2074c3f04025830200dc01780010536159c34685c700360b143c58013027e169a00ec7e3003a0e9a010c025004200e61a88282804b00943ef803918860b8201ccc43000211443f484bf08f22404356813b073210c456787e10e661e6a012c025005e008201bc00116da244c2658489042e29dc381402f80021a3431140258fbe00dc00ec0010ace1a3422887e908f212fc480801d13ce1f8439988ba803b1cb400040158fe2005400085670d1a1f8c0c080a712e21f8400e829b0d0e11f423d806b0c2a00340768611086100763f187df12e206043f08025130a0de400e40258002159c34685cb122212dc3b8876b001a0a6c4df8614802b005401287df04ae00840178c43006f00042e3801b076a06c4329402f8002159c2e380130d1a2afc62184510fc2006c3a287e90f02088421886ad0905009612b87df0042007600e82e0804300042b385c705360b1405785a70b4a0d8c04483110a1a317c1fa830117b1007600085670b8e004c34684510fd21ab41f287e103e2073200ac0010b8e005400e82c5015e0c440848659089a255a00ecc430015005600085670b8e004c3ef801505360b1405785a50622321c286836307ea18341808430802b0b84000800b0ace171c2288acf0f721fa43f084790d5a000434689110e661a1a005c0410001000e2ba8001800600740008ca90215000e00187e70fc6002c00a8b130fe100560728000801f332c1a684bf151a045403b87131535002e3f18b13002a002c3f8800100b2007435986930fda003c12b89070fba290c2fc86010fbe00841da8a230b6e18d401283fb005e176c0d980ff0091009602c801d0d262bf436e40218fda000402c801d0d661a4c55f85c10fbe1f8422887e908f212fc35681f301e600843f28b830a26145c257828707d20974119832c8043016400e869301960672007c00b0fbe1fc400787ed0002016400e89070c021acc34987af157e1f840c387dd08a21fa43dc8021004a00bc0d984110566070a017c7ed00b2007434987dd0a92153408c8a24804b1fb42ad8059003a1a4c3f286dd161e2bf44954021897e0074349801509f21dac356800d021e07ca007c7ed0b7e16cc02c801d082a00ba005c0030fce1f8c589800b0002040c3f8400b80061f9c58987f100061f9c00e87ed0016241c2fd8601001e1f7c3ce87ed0b660074349805900021acc0d7854d0a922ddc01c82870e721da43ad8059000206bc3f6855b0006005400e8afd14620b542cd80950b02079c09680d7041d003e007879c802f00ec203400f8fda016400e80010d2626142e086b3000600540d7804b15ee15345bb8a4301a2213c101809700c1002e0008059003a1acc3f6879d035e002c2a68907089e17ec59c80390fbd002e0008059003a06bc59c887f002d0006000801d007a00740008021120e000401080630016003c02c801d0fda16cc0b186010bf600945de84b30b19009602c801d1832300c3ba400f80c600dc194800f000200843f6800b00c617ec2fc801d0d66016400a879d03762e7c2a4854d089a28943dc87850fc9002e0318001004200dc19480030fce2f14012800b0f3a0074359805911a216343f4851308f212fc4d2400b803a01640dd887f0a92145c00582e5162900de000801d006e00f636280d4806f00dc00e800100421fb430085fb007a1acc02c80630b1a2e7c6018a1c80c700043f1403d803a00040108907000200f401087df0fda18042fd801d0d2601642e081c308222af43b387690faa08cc164831914ce157a01ec025006f00740008907004100962fc80010042007434980150f7202ec38c4021803a042c40a40178a260092000c0030fce2c6400087f080171fb400e869300b21acc363860114861f7414388870e462d3c5f58a1a8003000c3f3801700420074349800b0fda1acc1d480370d8e1f7430081270dba0ca402c801d0a32145c50e87e903721ac400e80590a3a146400186f50dd610a439087590e7e000401e8043126a0384095403d803a016428c87e90a261fb42ad86930b82000c57e87e50796166c1478895046a096c6314037803a1a4c3f680590d661b1c3ee8a430c021b7400e87ed00b2170400a85130a32145c01287690086091c3b082ef012d00963f48b6b0fc9000600080371559008600b87b9002a0d2c07b40178fe21f7c00e80590fda002c00b86930752000c012855b007a241c010860111ca203c2088068807b1fb42d9855b003a1acc34980150bf62dec31887d311f609bc2cc883503d2083c1be87350ea100961d48025001500a631981c2804b1fb43ee8021003a016441a89fb130e0b2c3ca40178fbe0ea40148aab0041002e031879d002e00540e88ccb070200941f083b5071221bc1c5806f02f604ec0b5800700160892012c015002e07441c0801d007a1a6c1d4800300b2209c40383b510de023c03787991032049c52281c312ee26f43188b551439005e031879d007a005c00e8059004a1f7c22883e103a2016400e87b90f5e1fa406184bf08f2)))) (q (q (ReplayFast.packedGroup 6 0x1b200bc029015202fc00087e714e21f8c0c087df0fe21f943dc807f0d661714087801b17061b6c3178017007612741fa82d902a500ee09987e90d5a169c115832f065a0c6457581891479005e00d810f078600ec00b840b07d211340a982f70ca902fe53880190fe2032c05f819881971acc05e40178786005a05ec10f076a006c4ce86528153006405480010fc6060404f80ad8e8a0baa054c0190152173423081ed01e20ef2054c5cd005200641ab88390151023e23083b50036196a014c08f005202b2036c29b02660b14036402980320a340478029015b0604086409f996a2ea2014c08f0032027c05687df0fe21f842f1802907361872056c09f0b9e02a609987df0f3a1f841d087a707c9027e00c80bf0fe1023e00c808f013e00043f387e303021fc403f879d12e20abc3f0409f811a023e00c808f00021f9c2e787e3030201fc3ce817b0036016c23080eb06fe328413a408f811e1f7c3f085cf14e2027c0cc8176813f1e741d080bd0fd1023e00c8a710b9e1fc435983871071020609a850880330004082805d00320202046c2c5015a0b3a040c7f101020b14087801b076a194a040c35b086d0066000810500ba0064011c0010209006620083610031007e35986930d8e104462d8731011d0066011808d003e00643f886b3093a1a4c3ef89850d8e310c15485ff0c0e0aac208810f0102316c36e87690fca1cc43b083f1011e1ee42e2826304660972047c6930d66290c09283a9061a22a40e1808f0c5e06fc67d408d8046007c00c87f106b21a4c00086b318861f9c25489850d8e290c15485ff055a1e743ef810f01021f94499809d01b61ee41868047808e145c06e8b76808f221c023831704720cba040c13314be10c406580a8803f006430e8401003e008a014c0010b9e05ec17f835102e2027c139816f085a07da00fc6ad093a006400f87f106b21acc04083a90d2600043f387df0fca1ee452180290f96171404083a90d260004099810f076a02640ff81ef07d2259c13c817904c500a6349841100510206000817b05fe055c0b8401f827204bc0bd82ff02e20adc00f856480330d8400c80cd0802008c23f808d085e10ac00081330fe2310c0b0810f010219e426e83670706012464a8298819b0334200409f82ee027a066c0190856127423f808d013e008c1d484d706b200041d580298d261fc43ef87e50f72261435985c505260df43a7874d0eaa1d841f8896719762e54014876e813f00042e782ff06a2027a046c133098a17344f883f3025a22dc16d811318fa0424046402380461f8204fc17102960f8a011c7df0d5a04cc08783e480330d8400c81990032137c270816508021ab434987df021e027c1f980230196033204fc00109aa21341c2811e8047027c0af800c80331004000802309c21ab400c811a804700041d584df09c2100413480010d5a006408b84d5109a0ed44548385165e008a0ccc7f10fbe178c3f0411b822e135408d40998132055e0b782be822f04cc2e683f3025a07bc60f83b5056d006621780010b9e05ec17f8171057e0adc0b7812d124a05ec00c88a8819b04cc2d581170199046e3ef89e70fc103fe3ef87e108a20a5c3f440cd826616ac56b85a48043254458c400b864611e409d811b177e0084066400180160004429815681bb03fc2a2400181ba0002001c0030331066e25b8000818b031400041978eae00020cac1cb000106461108000831b2884000418b888a00020c2c1850001061e3308000830709fc000416782ce00020bfc21f000105ee258800082ef062c00041718b160002022c045000105ae1c6800082c718a4000415b842e00020acc2770001055e5b6800082ab000c6514153995e0002078c0f1000105460018cd4829f0af4000414b93ae00020a3c3350001050e4828000827f26cc0004135946e0002099c567000104c60018402825f2474000412d948e000208cc1ad0001043e2e38000821b1c34000410b95a20002084c1910001027e04f800081df03bc000410790ea000207cc747000103de548800081eb158400040e58a820002070c45d00010206040800081af1aa400040d58cbe0002068c9010001030e635800081772f3400040b9970a000205bc8dd000102ae49b80008153144400040a780062a9a04cc5050001025e4888000812b129c000407b892e000203bc60d000101ae10a800080d3087400040678ba60002032c3d90001018e00183cc80c30f6c000405987be0002025c589000101262c88000808315ac00040378ad2000200dc01b0001006600c8000805f186400040258d12000200fc3d1000100561ea80008027175c000400f8d1a0002005c0150fe2003c3f1800b003e004c0008bc50ace1a342e382c5147e16942d38a77004a0fd423c8115097e24040a183391175009600085c70d1a0f545b684cb120a1c0a009c0010fc6007c5e285670d1a171c00987d90fc200dc0f884308043065c1c8400b8fc61e74053800b004200045e285670d1a171c16285a5117600bc1fa402180ce002e5e280250015003e3f88015004231fc000868d001e0d3402084c903be02dc20f800d01321252020c0010d1a003c5e2804113322db2020c0010fd21464359856707ea098431785c70b4900f655f82e0806f0004346847b18c10086000868d004231fc00085c70ace1e743dc8bc50d66) (q (ReplayFast.packedGroup 6 0xc41c087e1157e21bc1c4838b00de035c006816708d9009e00087b90d361acc2dc8a43120e1f7c12282370c6a18c401987cb004e114c53540278002091431a82370d3609e437b8a67004d00ce000869b0d66290c208809116aa029a016c02d0fe200cc1ad845a8067000401180110fca1e743f8869b0b7200cc06d8a130d66290c24383a900521ee4021812705e100ce2298a0c805300441868028805b000434d8023090e00443f887df0fca1e7414986b3130a000c17980db0bf200b40a8830d005212a43dd82a90bfe0ab404e8046804700943f380230066000400883f716e600e666d8000806700cc011800100221fc43f2879d0f721f1c02180390083241c499898480731e7401c800100220fdc59c81af00ca144c09584790d6230c201cc0010d3600443f287f10d661e7409380390fd20fac27e824f0a322ee4637863101f500e6007801108f20654005c00107ee039c1cc813b08620314005800c806f01040ad804a8067008c000815106960c3408c869b00220fdc3f887e519b21fa4018800d020e21ba011c025004600cc01b87f10fce10040468985001e11e425f890706f603442fc8733032229dc006849b0f2e05b403084e3086100de0198023000200441fb87f10fce1ee43ef8401011a12fc11b824508f204ec06c83990c5e10c433d805b00ee01d2019c023005b000400887c707521fc43dc87df0fca1e7404686b3048a08dc17986350252203442080848047008c3f3402982f6054401440238fe21acc2008151061a008c1a8814b005a2614483837b0bf205ec0b182bf012a015403c402d800212fc1a8812508f200443f285b9001e1a6c1d483e103a204ec24d814911ae0e6421883bb006a0b0452185dd08162894515402380020c340a8800f0f3a008c4ab8c43089a006c0bd8655056e062c06f402382a2004400a8acf0fc2054400783990276241c21885f9006e062c0a18499012e01ac43881750e6605741b3401580020c34008801b01ca05ec15f8059056e01bc433805f04e9004601287f100220bec0194011802200cc621804c8027132c00a80228023004c5578011005a095c2008052805b1ee40098011080200e2008c0110fe1008e03381848023004c019804900021a54262803300d200441a680630d62045431581db114a1a0c5768051028a033c01680230fcd004624e83fb0f720044029c3650119004600086950d66261436387df0fce0dec1228631002228e40294069806600e462181768093131423c80d100920d3403186b1022a2bb403e40498002060c23c8147002a0124183800f14ee05640464049801e1acc4c286c714ee0dec2fc815b01ed004e02480330026020c3ce806596721fa428c8c7e802700cc024801301d1000e3f3879d00061f7a009c001002a004c019804907f201942c9886e80cb1e740008015035e255c3f487df089a03f4436811080931fc4024810300650126019849d00921e743f381310fbd0126019803b8306033c25e84790076060c06784bd08f21e7403381af0036260c33d80b680771e7462181af060e260a019c7f1006600ec024839b08c2019c04589a080931acc266846100ce09b405186510a2605f201dc7f1006600ec026825700d20e04024404d80ce023a01dc0330f72028c1684033807600cc3f881d1009a018c3f48c0d18fd018e1a685eb13290136000804d04ae1f7c046823706ca016e00085bb130a0864483404d809a1ee2019c03b006600ec0e883b5028221ba019c177011a0a2c161808700ca0144019405394ba029a026c00100ce0d4402d830d009900ee3f8803b00a601263f087bb116100ee024805301421fc4000869500760fec1d4879d0f721f842dd86b90d8e17e403d81ff11e631fc0938a450102021437d849114ba296c3ae8062810300042dd869511e6049c52280850e1223b4131407b876a0afc037886e8093014c02487f117c21d2a024c053014202343f882ff00021a540bd80130fbe1f8418a86b90d8e17e415b80490176219c1dd807b1352122c20c840d0fd211ac25a80f30661014e1c080a90142014c034c0010fbe1e7410087b880a7014c034806b00260034399815d09ba31e4454836702ea0da2029c0530026121c040405382ca02e40008165002602ac1c2800d05f2014c13a838304a902ae0b0842f00260c94454830b17f616741b340a9870202a41ab82690e2902a614580a8814302843f340a9800205ec17f8013070622a412a8bfa81430e6409d8431006e042c09f4099873204ec30e8431006e04fa046c0010fbe20f43dc408380021f7c3ce87b90fd208dc574407f806e10c201dc34b002605ec069401782f6058c07a81cc800300ec00b800100bb1f8c00280568077017400b4025804a0552011c0ab16f9005e011801700021fc43f180830075008e00b8001004601b63f880e30fc5008e00b80010fe21f8c011809f00da02b200bc07f155e005a019c17f006501fe0008123002e31fc00083fd0fc6005c1c086930fe21f843598acf01790066032817f0091005e00c8057002d01b61bb8ba880770b14087806d08c203e407880a08053006c04c40178032005c0148181021e01fc0364017802e00043f88a710d66038c3f1898506f602f200bc01700321fc401d87e3030225c43f0839b074a1874076843080ff0b1400d850280770064014c10f011a) (ReplayFast.packedGroup 5 0x8e38f8028803f00040a8800f003603bc072817b06fe0384030818b0ca611a4044838e8023000c09180110fe2015c0088015854e1fc2008c0010f3a00440cb87e50b72005400f80250fd1007e00086b309761f7c5c187b90a260a2200ac00300221b140c084f502a2003c00d817b009613a403f401180060d5400a80110052008c00f84008053000c3f1402380021e743f287c70d6606ec3ef8b830f722d5412280710c6212ca00fc0150036003c01d8067030600dc073401580061b140c040118002054407080ef01ca0dfc21e84928007005463f8003003e005400087df00221f9401187b9046e00a43f484c303b900a600085b90d2a0fac66381bd065d007e00181b7002a31fc0088003002a007c00087e50f3a1f7c5a6826b004f04f43f44023802202bc23381010319007e0008003002a00443f287b90f3a16e40a8830d030e31fc3ef801f004e032400080110fca0fdc08e822d06ca008c3f083150299009e63f87df086e009c63687e8804f02d41cd8430803f000c00f8028802b000c0db8027002a000c0168aaf000200c43ef402d80021acc34a80330002006c12b808d0fbe22a41c2802d0489009e0138003036d00ce00d838b10de1b6c016c4670181009e00a80110fca1e740208003002a095c0138001076a006c35986950db618bc5a48656804f000c1ab878d011900560018015004e000402b87f10d6600fa013c0150f72000c624800100221f943ce802592b61f7a011c1ab1525007e00083b50036054407280ef02f6194c0c383bb089a119c2058035012a09d41a5886705b6095415c800900f1005600187e90f72015c3f886b3002a007c1bd86ca803f076400f87eb0fbd007e02b87f10bc602c200ac0010f720c3402b815100220fdc00d80e5008a05ec44683bb0c5e005400f87af1996009c059800f0315007e3f886b30f3a098428981690fce08b4248401581de119c0a8817310de0052001c025003e31fc001801f00a60004008835102a20c3422082cd0165000e00f8c7f0006007c3f887df00a6000434a879d06ca1f845f08309062a2adc5a18b510bf2181c0c6844d0a9a06e4443823d065d000e00f8c7f0046121c001801f0051008e00f8c7f003e00b43f8879d0fbe255c049801b004500b600f802c8053026c1ab8151002b0054014402d8fbe1fc43f3879d01261ee40a88014804711340c687b8803f0094016801f0045009e000801106a20544186817b01ca006c139816f09fd007e00087f1130a241c2fc802706b60dec3f083810fbe007c3dc8031846e016a00fc151003d009e000869b0fe200443f289070bf2121c09283f707520ed401480270072))) (q (q (ReplayFast.packedGroup 4 0x1f8a008c0170022000c46687e2802300a42c28017002600042dd802107d6259c0148c0d00222c142938321073204ec037883b0861004600086cb0022199c28d8b268027005c12b80010006002c00983f70fd22dcc23c84bf003e03fc1a980d105160074006402385da1ee200bc0170f72000c00586c504bd005e0148585002e007c00787e900421ee400083eb0b72006c0a8837f01ca05ec1dd804b080a156422688bd0495008600580130fc9007e000800b00260fdc00d800f060e11e425f80d110d604ec24d800d01860b343fb401780521c7c00f87b88023000436586650d6a092c34e82350a51002e00181230016005c0db400b800200a40088377002e1a54005819716a20fdc3f2811d0fd20fac36586cf0cce1adc3038120802f004400b87f100421e74014800b036a0b7c17387b9005e054428080c68043005c58c87f0802f1e7400889ed0051004600b81370f3a00a44a28010802f0054014858500232c643f882e10f3a00a4005801101321f9400b82a1160a217200bc0010f721f7c04685bd0a4e0c840ff806f01a900460078151002d002e001812300161fc402b802900221ee401082a28023002c3f8802902a2066c0c78b188017002c1d380288017000c36280110f3a008c01481bb0b0a029404c8039001e1ac423c81590015) (ReplayFast.packedGroup 3 0x4009801900121ee43ef801b04d6004423080670ca10026007800900521fc404f80e30e6613ca00cc01902fe003200cc0010026007c006801900431ee43ef801184d61f9400880268033006c0338018803f000c00780130052027c036800d003b01cc0a782ea8003003c00d815106fe03940098001002b17240774001801600040bd804f005613fc13a40138006003c0824011924e0002007c01100ae004401482e104b20004008800f005206dc1d3803d11c6218c13387e0801f2c4c3dc801109d2054400b800b00221324007818502f6062c0614011802a002c008801307c1005e001800b00461f8a009c0030b0a)) (q (ReplayFast.packedGroup 2 0x3c00a80e4801b000c007809f00da064c1754001801e000c02e8001005200260078005002e23340db4001801e000c02e800100520034004400b8016006c158816a801b004c0088003001e027c036828a801300a40008013001a0024008c1b70542086a004c003001e05fc04f806d00390006007800300ba) (ReplayFast.packedGroup 1 0x7800300ba00a4004800f000e00a40028001001a0042003c0030302003c0008029000a003400580070026003c00280208027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475756 : (runProg 6 (evenMask 217) (s2475756,get4 s2475756 0) p2475756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h90 h94 h95 h110 h120 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u130 := (R Z3330 u207 207)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475756 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,Z865,Z1825,Z2770⟩,⟨(R u7 Z305 7),Z1028,(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨Z509,Z1220,(R u110 Z2372 110),Z3359⟩,⟨(R u7 Z710 7),(R u95 Z1580 95),(R (R Z2565 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4132,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z911 u90 90),Z1867,(R u120 Z2794 120)⟩,⟨(R u71 Z362 71),Z1080,(R (R Z2191 u44 44) u171 171),(R u57 Z3013 57)⟩,⟨(R Z544 u67 67),(R u121 Z1276 121),Z2395,Z3427⟩,⟨Z759,(R u95 Z1600 95),Z2639,Z3944⟩⟩,⟨⟨Z160,Z945,(R u101 Z1934 101),(R u120 Z2837 120)⟩,⟨(R u1 Z402 1),Z1129,Z2254,(R u57 Z3123 57)⟩,⟨Z594,(R u95 Z1384 95),Z2435,Z3525⟩,⟨Z780,Z1726,(R u60 Z2662 60),Z3990⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z991 u28 28) u148 148),(R u120 Z2054 120),(R u57 Z2921 57)⟩,⟨(R Z465 u26 26),Z1183,(R u110 (R u101 Z2307 101) 110),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z635,(R u95 Z1485 95),(R u57 Z2499 57),Z3645⟩,⟨Z804,(R Z1759 u97 97),(R u37 Z2706 37),(R (R Z4018 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4057,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,(R (R Z1843 u44 44) u164 164),(R Z2776 u56 56)⟩,⟨(R u71 Z321 71),Z1051,Z2126,(R u121 Z2977 121)⟩,⟨(R Z519 u3 3),(R u120 Z1224 120),(R u110 Z2376 110),Z3384⟩,⟨(R u7 Z723 7),(R u95 Z1584 95),Z2589,Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4141,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z916 u90 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2798⟩,⟨(R u71 Z366 71),Z1091,Z2198,(R u121 Z3037 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1341,(R Z2406 u39 39),Z3449⟩,⟨Z768,Z1606,Z2643,Z3961⟩⟩,⟨⟨(R Z164 u3 3),Z952,(R u110 (R u101 Z1939 101) 110),(R Z2858 u103 103)⟩,⟨(R u65 Z422 65),(R u7 Z1145 7),Z2262,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z598,Z1391,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3550⟩,⟨Z790,Z1732,Z2676,Z3997⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z996 u28 28) u148 148),(R Z2059 u103 103),(R u57 Z2925 57)⟩,⟨Z477,Z1194,(R u110 Z2356 110),Z3317⟩,⟨(R Z649 u69 69),Z1502,(R u121 Z2519 121),Z3665⟩,⟨(R u1 Z823 1),Z1765,(R u37 Z2716 37),(R (R Z4026 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,Z887,Z1851,(R u120 Z2783 120)⟩,⟨(R u7 Z339 7),Z1058,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2999⟩,⟨Z525,(R u120 Z1228 120),(R u110 Z2381 110),Z3390⟩,⟨(R u71 Z740 71),(R u95 Z1589 95),Z2593,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4153,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2817⟩,⟨(R u71 Z370 71),Z1108,Z2218,(R u121 Z3041 121)⟩,⟨Z574,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2414,Z3475⟩,⟨Z772,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2647,Z3968⟩⟩,⟨⟨Z182,(R Z964 u67 67),Z2026,(R (R u120 Z2906 120) u128 128)⟩,⟨Z441,(R u95 (R u71 Z1163 71) 95),(R Z2272 u124 124),(R u110 Z3201 110)⟩,⟨Z609,Z1437,(R u110 Z2463 110),Z3602⟩,⟨Z796,Z1750,Z2683,Z4002⟩⟩,⟨⟨Z288,Z1017,(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z491 u90 90),(R Z1206 u56 56),(R u110 Z2362 110),Z3322⟩,⟨(R (R Z674 u46 46) u142 142),Z1509,(R u121 Z2532 121),Z3689⟩,⟨(R u65 Z843 65),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2736 101),(R (R Z4032 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4105,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,Z1859,(R u120 Z2790 120)⟩,⟨(R u7 Z343 7),(R Z1072 u69 69),(R u110 Z2161 110),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z532,(R u57 Z1251 57),Z2388,Z3417⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1594 95),(R Z2616 u179 179),Z3866⟩⟩,⟨⟨Z156,Z928,(R u37 Z1911 37),(R (R Z2830 u39 39) u56 56)⟩,⟨(R u1 Z395 1),Z1125,Z2222,(R u57 Z3112 57)⟩,⟨Z588,Z1369,Z2421,Z3496⟩,⟨Z776,(R (R Z1658 u94 94) u128 128),(R u60 Z2655 60),(R (R Z3981 u26 26) u90 90)⟩⟩,⟨⟨Z186,Z971,(R u120 Z2049 120),(R (R u120 Z2910 120) u128 128)⟩,⟨Z453,(R u95 (R u71 Z1172 71) 95),(R u37 Z2287 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z626,Z1447,Z2488,Z3632⟩,⟨Z800,Z1754,(R u120 Z2692 120),Z4011⟩⟩,⟨⟨(R Z295 u69 69),Z1021,(R u121 Z2093 121),(R u121 Z2934 121)⟩,⟨Z499,Z1213,(R u110 Z2368 110),Z3327⟩,⟨(R u110 Z696 110),Z1516,Z2548,Z3703⟩,⟨(R u65 Z853 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2753,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4050,(R u1 Z15 1),(R u1 Z15 1)⟩,Z868,Z1831,Z2771⟩,⟨(R u7 Z314 7),Z1032,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨Z512,(R u120 Z1221 120),(R u110 Z2373 110),Z3372⟩,⟨(R u7 Z714 7),(R u95 Z1581 95),(R (R Z2567 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z912 u90 90),Z1868,(R u120 Z2795 120)⟩,⟨(R u71 Z363 71),Z1081,(R (R Z2193 u44 44) u171 171),(R u57 Z3014 57)⟩,⟨(R Z545 u67 67),(R u121 Z1277 121),Z2398,Z3430⟩,⟨Z761,(R u95 Z1603 95),Z2640,Z3951⟩⟩,⟨⟨Z161,Z947,(R u110 (R u101 Z1936 101) 110),(R u120 Z2839 120)⟩,⟨(R Z410 u137 137),(R u7 Z1132 7),Z2256,(R u57 Z3124 57)⟩,⟨Z595,(R u95 Z1385 95),Z2444,Z3545⟩,⟨Z785,Z1727,Z2663,Z3991⟩⟩,⟨⟨Z264,(R (R Z992 u28 28) u148 148),Z2055,(R u57 Z2922 57)⟩,⟨Z467,Z1184,(R u110 (R u101 Z2311 101) 110),(R (R Z3237 u31 31) u191 191)⟩,⟨Z637,(R u95 Z1487 95),(R u57 Z2503 57),Z3651⟩,⟨Z808,(R Z1760 u97 97),(R u37 Z2710 37),(R (R Z4019 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z880,(R (R Z1844 u44 44) u164 164),(R Z2777 u56 56)⟩,⟨(R u71 Z330 71),Z1053,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z2978 121)⟩,⟨Z520,Z1225,(R u110 Z2377 110),Z3385⟩,⟨(R (R Z728 u31 31) u143 143),(R u95 Z1585 95),Z2590,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u101 Z1891 101),Z2799⟩,⟨(R u71 Z367 71),Z1094,Z2201,(R u121 Z3038 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1355,(R Z2408 u39 39),Z3469⟩,⟨Z769,Z1620,Z2644,(R (R Z3962 u26 26) u90 90)⟩⟩,⟨⟨Z178,Z954,(R u110 (R u101 Z1940 101) 110),(R u120 Z2886 120)⟩,⟨(R u65 Z424 65),(R u7 Z1148 7),Z2264,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z599,Z1425,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3598⟩,⟨Z791,(R Z1734 u33 33),Z2677,(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨Z284,Z999,Z2064,(R u57 Z2926 57)⟩,⟨Z479,Z1196,(R u110 Z2358 110),Z3318⟩,⟨(R Z651 u69 69),Z1503,(R u121 Z2523 121),Z3666⟩,⟨(R u1 Z825 1),Z1773,(R Z2722 u181 181),(R (R Z4027 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4073,(R u1 Z38 1),(R u1 Z38 1)⟩,Z891,Z1852,Z2784⟩,⟨(R u7 Z340 7),Z1064,(R u110 Z2144 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z526,Z1235,Z2382,Z3412⟩,⟨(R u71 Z742 71),(R u95 Z1590 95),Z2594,Z3824⟩⟩,⟨⟨⟨Z87,Z4156,Z87,Z87⟩,Z922,Z1905,Z2821⟩,⟨Z386,Z1121,Z2219,(R u57 Z3106 57)⟩,⟨Z575,(R (R Z1365 u28 28) u155 155),Z2415,Z3488⟩,⟨Z773,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u60 Z2649 60),Z3972⟩⟩,⟨⟨Z183,(R Z966 u67 67),Z2029,(R (R u120 Z2907 120) u128 128)⟩,⟨Z444,(R u71 Z1167 71),(R Z2273 u124 124),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨(R Z621 u5 5),(R (R Z1442 u90 90) u124 124),(R u110 Z2472 110),Z3603⟩,⟨Z797,Z1751,(R u120 Z2685 120),Z4005⟩⟩,⟨⟨Z290,Z1018,(R u57 Z2076 57),(R u121 Z2930 121)⟩,⟨Z493,Z1209,(R u110 Z2365 110),Z3323⟩,⟨(R (R Z675 u46 46) u142 142),Z1510,(R Z2537 u97 97),Z3690⟩,⟨(R u65 Z847 65),Z1799,(R u101 Z2742 101),(R (R Z4033 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4108,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1861,(R u120 Z2791 120)⟩,⟨(R u7 Z344 7),(R Z1073 u69 69),Z2167,(R u57 Z3010 57)⟩,⟨Z535,(R u57 Z1253 57),Z2389,Z3420⟩,⟨(R u71 Z749 71),(R u95 Z1595 95),(R Z2618 u179 179),Z3868⟩⟩,⟨⟨Z157,Z932,(R (R Z1931 u46 46) u166 166),(R u120 Z2833 120)⟩,⟨(R u1 Z396 1),(R Z1126 u94 94),Z2250,(R u57 Z3116 57)⟩,⟨Z591,(R u95 Z1372 95),(R Z2430 u103 103),Z3500⟩,⟨Z777,Z1712,(R u60 Z2656 60),Z3982⟩⟩,⟨⟨Z187,Z973,(R u120 Z2051 120),(R (R u120 Z2911 120) u128 128)⟩,⟨Z455,(R u71 Z1174 71),(R u37 Z2290 37),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z628,(R (R Z1469 u31 31) u157 157),(R u57 Z2490 57),Z3635⟩,⟨Z801,Z1755,(R Z2697 u124 124),Z4012⟩⟩,⟨⟨(R Z296 u69 69),Z1022,(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨Z500,(R u120 Z1215 120),(R u110 Z2369 110),Z3328⟩,⟨(R Z699 u94 94),Z1520,Z2560,Z3750⟩,⟨(R u65 Z856 65),Z1818,Z2758,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4053,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z871,(R (R Z1839 u44 44) u164 164),Z2772⟩,⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1046 u5 5),(R Z2112 u97 97),(R u121 Z2944 121)⟩,⟨(R Z514 u3 3),Z1222,(R u110 Z2374 110),Z3373⟩,⟨(R u7 Z716 7),(R u95 Z1582 95),Z2577,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4135,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z914 u90 90),Z1869,Z2796⟩,⟨(R u71 Z364 71),Z1087,(R (R Z2194 u44 44) u171 171),(R u57 Z3015 57)⟩,⟨Z546,(R u121 Z1279 121),Z2401,Z3443⟩,⟨Z764,(R u95 Z1604 95),Z2641,Z3958⟩⟩,⟨⟨(R Z162 u3 3),Z948,(R u101 Z1937 101),(R u120 Z2841 120)⟩,⟨(R u65 Z415 65),(R u7 Z1135 7),Z2258,Z3158⟩,⟨Z596,(R u95 Z1386 95),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3546⟩,⟨Z787,Z1728,(R u60 Z2667 60),Z3993⟩⟩,⟨⟨Z267,(R (R Z994 u28 28) u148 148),(R u120 Z2056 120),(R u57 Z2923 57)⟩,⟨Z470,Z1187,(R u101 Z2313 101),(R u95 Z3257 95)⟩,⟨Z644,Z1490,(R Z2511 u33 33),Z3661⟩,⟨Z811,(R Z1761 u97 97),(R u37 Z2712 37),(R (R Z4022 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4060,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z883,Z1848,(R u120 Z2780 120)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1054,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨Z522,(R u120 Z1226 120),(R u110 Z2378 110),Z3386⟩,⟨(R u71 Z736 71),(R u95 Z1586 95),Z2591,Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4145,(R u65 Z69 65),(R u65 Z69 65)⟩,Z918,(R u101 Z1892 101),Z2804⟩,⟨(R u71 Z368 71),Z1096,Z2214,(R u121 Z3039 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2409,Z3472⟩,⟨Z770,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2645,Z3963⟩⟩,⟨⟨Z179,Z958,Z2011,(R u120 Z2888 120)⟩,⟨Z436,(R u71 Z1158 71),Z2267,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z602,Z1426,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3599⟩,⟨Z794,(R Z1735 u33 33),(R u120 Z2679 120),Z4000⟩⟩,⟨⟨Z285,Z1004,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨Z481,Z1199,(R u110 Z2359 110),Z3319⟩,⟨Z652,Z1504,(R u121 Z2525 121),Z3668⟩,⟨(R Z833 u145 145),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2729 101),(R (R Z4028 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,Z1853,Z2786⟩,⟨(R u7 Z341 7),Z1067,Z2152,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z529,(R u57 Z1248 57),Z2383,Z3413⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1591 95),Z2613,Z3825⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,Z924,(R u37 Z1906 37),Z2824⟩,⟨Z387,(R Z1123 u94 94),Z2220,(R u57 Z3110 57)⟩,⟨Z576,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2418,Z3493⟩,⟨Z774,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2650,Z3974⟩⟩,⟨⟨Z184,(R Z969 u67 67),(R (R Z2034 u39 39) u56 56),(R u120 Z2908 120)⟩,⟨Z447,(R u95 (R u71 Z1169 71) 95),(R Z2275 u124 124),Z3211⟩,⟨(R Z623 u5 5),(R (R Z1443 u90 90) u124 124),(R u110 Z2476 110),Z3604⟩,⟨Z798,Z1752,(R u120 Z2686 120),Z4008⟩⟩,⟨⟨Z291,Z1019,(R u57 Z2080 57),(R u121 Z2932 121)⟩,⟨Z496,Z1210,(R u110 Z2366 110),Z3324⟩,⟨(R u110 Z685 110),Z1514,Z2541,Z3696⟩,⟨(R u65 Z849 65),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2745 101),Z4034⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4109,(R Z61 u130 130),(R Z61 u130 130)⟩,Z906,Z1865,(R u120 Z2792 120)⟩,⟨(R Z360 u136 136),(R Z1075 u69 69),Z2170,(R u57 Z3011 57)⟩,⟨Z538,(R u57 Z1254 57),Z2392,Z3424⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1597 95),(R Z2619 u179 179),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨Z158,Z935,(R u101 Z1932 101),(R u120 Z2834 120)⟩,⟨(R u1 Z398 1),(R Z1127 u94 94),Z2251,(R u57 Z3117 57)⟩,⟨Z592,(R u95 Z1373 95),(R Z2432 u103 103),Z3501⟩,⟨Z778,Z1723,Z2657,Z3984⟩⟩,⟨⟨(R Z188 u67 67),Z980,Z2052,(R u57 Z2919 57)⟩,⟨Z458,(R u95 (R u71 Z1175 71) 95),(R u37 Z2291 37),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z631,(R (R Z1470 u31 31) u157 157),(R u57 Z2493 57),Z3641⟩,⟨Z802,Z1757,Z2700,Z4015⟩⟩,⟨⟨(R Z298 u69 69),Z1023,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨Z503,(R u120 Z1217 120),(R u110 Z2370 110),Z3352⟩,⟨Z705,(R Z1521 u26 26),(R (R Z2562 u58 58) u178 178),Z3752⟩,⟨Z859,Z1819,Z2760,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,(R (R Z1842 u44 44) u164 164),Z2773⟩,⟨(R u71 Z320 71),Z1050,Z2117,(R (R u121 Z2945 121) u125 125)⟩,⟨(R Z515 u3 3),(R u120 Z1223 120),(R u110 Z2375 110),Z3382⟩,⟨(R u7 Z720 7),(R u95 Z1583 95),Z2588,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4138,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z915 u90 90),Z1870,Z2797⟩,⟨(R u71 Z365 71),Z1089,(R (R Z2195 u44 44) u171 171),(R u121 Z3036 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u121 Z1280 121),(R Z2404 u39 39),Z3446⟩,⟨Z765,(R u95 Z1605 95),Z2642,Z3960⟩⟩,⟨⟨(R Z163 u3 3),Z950,(R u101 Z1938 101),Z2843⟩,⟨(R u65 Z418 65),(R u7 Z1139 7),Z2260,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z597,Z1387,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3548⟩,⟨Z788,Z1729,(R u120 Z2674 120),Z3994⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z995 u28 28) u148 148),(R u120 Z2057 120),(R u57 Z2924 57)⟩,⟨Z473,Z1193,(R u101 Z2317 101),(R (R Z3258 u125 125) u128 128)⟩,⟨(R Z647 u69 69),(R (R Z1498 u94 94) u125 125),(R u121 Z2516 121),Z3663⟩,⟨(R u1 Z814 1),(R Z1763 u97 97),(R u37 Z2714 37),(R (R Z4025 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,(R Z885 u26 26),Z1850,(R u120 Z2781 120)⟩,⟨Z334,Z1056,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2998 u90 90) u124 124)⟩,⟨Z523,(R u120 Z1227 120),(R u110 Z2379 110),Z3388⟩,⟨(R u95 (R u71 Z739 71) 95),(R u95 Z1588 95),Z2592,Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,Z919,(R u101 Z1901 101),Z2806⟩,⟨(R u71 Z369 71),(R Z1100 u150 150),Z2217,(R u121 Z3040 121)⟩,⟨Z573,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2411,Z3473⟩,⟨Z771,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2646,Z3964⟩⟩,⟨⟨Z181,Z961,Z2022,(R u120 Z2889 120)⟩,⟨Z440,(R u71 Z1161 71),(R Z2270 u124 124),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z605,Z1428,(R u110 Z2462 110),Z3601⟩,⟨Z795,Z1749,(R u120 Z2680 120),Z4001⟩⟩,⟨⟨Z287,Z1011,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨Z484,(R Z1205 u56 56),(R u110 Z2361 110),Z3321⟩,⟨Z664,Z1508,(R u121 Z2529 121),Z3670⟩,⟨(R u65 Z840 65),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2732 101),(R (R Z4029 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4078,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,Z1854,Z2788⟩,⟨(R u7 Z342 7),(R Z1070 u69 69),(R u110 Z2155 110),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z531,(R u57 Z1250 57),Z2385,Z3415⟩,⟨(R u71 Z746 71),(R u95 Z1592 95),(R Z2615 u179 179),Z3854⟩⟩,⟨⟨⟨Z155,Z4161,Z155,Z155⟩,Z926,(R u37 Z1908 37),(R (R Z2829 u39 39) u56 56)⟩,⟨(R u1 Z389 1),(R Z1124 u94 94),Z2221,(R u57 Z3111 57)⟩,⟨Z579,(R (R Z1367 u31 31) u155 155),Z2420,Z3495⟩,⟨Z775,(R u95 Z1637 95),Z2651,Z3975⟩⟩,⟨⟨Z185,Z970,(R (R Z2035 u39 39) u56 56),(R (R u120 Z2909 120) u128 128)⟩,⟨Z451,(R u71 Z1171 71),Z2276,Z3225⟩,⟨(R Z625 u5 5),(R (R Z1444 u90 90) u124 124),(R Z2486 u128 128),Z3613⟩,⟨Z799,Z1753,Z2689,Z4009⟩⟩,⟨⟨Z293,Z1020,(R Z2086 u33 33),(R u121 Z2933 121)⟩,⟨Z497,(R u120 Z1212 120),(R u110 Z2367 110),Z3325⟩,⟨(R u110 Z687 110),Z1515,Z2547,Z3701⟩,⟨(R u65 Z851 65),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2748 u125 125),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4112,(R u65 Z62 65),(R u65 Z62 65)⟩,Z909,Z1866,(R u120 Z2793 120)⟩,⟨(R u71 Z361 71),Z1076,Z2188,(R u57 Z3012 57)⟩,⟨(R Z540 u67 67),(R u121 Z1274 121),Z2394,Z3425⟩,⟨Z758,(R u95 Z1598 95),Z2636,Z3943⟩⟩,⟨⟨Z159,(R Z938 u3 3),(R u110 (R u101 Z1933 101) 110),(R u120 Z2836 120)⟩,⟨(R u1 Z401 1),(R Z1128 u94 94),Z2253,(R u57 Z3118 57)⟩,⟨Z593,(R u95 Z1378 95),(R Z2434 u103 103),Z3505⟩,⟨Z779,Z1724,(R u60 Z2661 60),Z3987⟩⟩,⟨⟨(R Z189 u67 67),Z982,(R u120 Z2053 120),(R u57 Z2920 57)⟩,⟨(R Z461 u26 26),Z1182,(R u110 (R u101 Z2304 101) 110),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z632,(R (R Z1473 u31 31) u157 157),(R u57 Z2497 57),Z3644⟩,⟨Z803,Z1758,(R u37 Z2703 37),(R (R Z4017 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z304 7),Z1025,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨Z505,Z1219,(R u110 Z2371 110),Z3353⟩,⟨(R u7 Z707 7),(R Z1525 u26 26),(R (R Z2563 u58 58) u178 178),Z3754⟩,⟨Z864,Z1822,Z2762,Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475756 ok2475756)
