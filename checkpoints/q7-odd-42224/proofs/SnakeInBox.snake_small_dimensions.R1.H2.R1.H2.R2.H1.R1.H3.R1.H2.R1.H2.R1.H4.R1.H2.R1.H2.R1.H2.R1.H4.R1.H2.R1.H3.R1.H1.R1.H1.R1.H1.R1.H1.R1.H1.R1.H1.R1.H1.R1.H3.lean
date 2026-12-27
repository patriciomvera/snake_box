import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568200896536) (lf 57349) (lf 57349)) (lf 32438613270563) (lf 15906611405) (lf 811091)) (node (node (lf 1433745) (lf 123156845821996) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 104576584825608357357961242) (lf 3293455)) (node (node (lf 1269787) (lf 15435874371) (lf 1269787) (lf 1269787)) (lf 1423205656064114732) (lf 8302034753247350751392) (lf 3227975)) (node (node (lf 11476967587) (lf 16644882534) (lf 11476967587) (lf 11476967587)) (lf 125907840344261) (lf 7449960491) (lf 3482023))) (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 26941055131685) (lf 12396576851988690042896) (lf 16711884985)) (node (node (lf 10805715085) (lf 123157516910646) (lf 10805715085) (lf 10805715085)) (lf 8855301943827497287824) (lf 139103053766813) (lf 3522847)) (node (node (lf 990879889489084556) (lf 16107765832) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115691405495) (lf 13134550210374361710628) (lf 3178833)) (node (lf 11611218085) (lf 8486466157489704943750) (lf 139104396091627) (lf 3359103))) (node (node (node (lf 1122439) (lf 15436316774) (lf 1122439) (lf 1122439)) (lf 792728653582860428) (lf 186922681647172) (lf 16980476124)) (node (node (lf 1286291) (lf 125356808634426) (lf 1286291) (lf 1286291)) (lf 12953526455) (lf 1826911) (lf 3309867)) (node (node (lf 12819095703) (lf 2031695) (lf 12819095703) (lf 12819095703)) (lf 35738356260897) (lf 1071984270166769830) (lf 3490139)) (node (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 9298240007368016167084) (lf 12214919222))) (node (node (node (lf 7379382255801213173892) (lf 123156577386536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 136904298930391) (lf 3195139)) (node (node (lf 47832446984211) (lf 16644571200) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 123710025162911) (lf 3522875)) (node (node (lf 106113677910169) (lf 16107880534) (lf 106113677910169) (lf 106113677910169)) (lf 581699) (lf 132506789388489) (lf 3424613)) (node (lf 10920688686960707141640) (lf 1925339) (lf 9372022478413690945710) (lf 15033171975)))) (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 10994736874783114616866) (lf 663631) (lf 2089209)) (node (node (lf 1433759) (lf 16644407340) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 122060556427418) (lf 3227927)) (node (node (lf 120407194837147) (lf 2031683) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956091) (lf 1013430876934635680) (lf 3424585)) (node (node (lf 24741763391523) (lf 16913399932) (lf 24741763391523) (lf 24741763391523)) (lf 125908377247941) (lf 16040943787) (lf 3539315))) (node (node (node (lf 11074084997) (lf 12215091254) (lf 11074084997) (lf 11074084997)) (lf 33538393350157) (lf 132505178546321) (lf 8389615707)) (node (node (lf 14026940553) (lf 16644489270) (lf 14026940553) (lf 14026940553)) (lf 3959840803) (lf 139103322218701) (lf 3424547)) (node (node (lf 4228128799) (lf 14227767375) (lf 4228128799) (lf 4228128799)) (lf 106115691372719) (lf 129757943210180) (lf 3391829)) (node (lf 15369347237) (lf 44535120437257) (lf 139104127639725) (lf 3473791))) (node (node (node (lf 1122313) (lf 17046929534) (lf 1122313) (lf 1122313)) (lf 1062946280693858444) (lf 14832836821) (lf 16980476124)) (node (node (lf 1253509) (lf 138550948364346) (lf 1253509) (lf 1253509)) (lf 106115288719513) (lf 69825498701911) (lf 3522861)) (node (node (lf 35736342749209) (lf 17046683727) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047604256) (lf 57731273269289) (lf 3277151)) (node (lf 127005875298467) (lf 745549) (lf 9298240007367613317292) (lf 1597447))) (node (node (node (lf 24740152582149) (lf 16644374568) (lf 24740152582149) (lf 24740152582149)) (lf 16040583343) (lf 136904298930389) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 13423370312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 94905178124558541550600218) (lf 9371954918371161129118) (lf 3326271)) (node (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (lf 1630403) (lf 128108474212521) (lf 3359079)) (node (lf 10920940892388331929608) (lf 6241787981) (lf 132507057856689) (lf 15435874311)))) (node (node (node (node (lf 1204359) (lf 13892780056) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 1712335) (lf 2089191)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 68725718605909) (lf 3408153)) (node (node (lf 981871590655615122) (lf 17046683715) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956079) (lf 7181492323) (lf 3162443)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172895966150788) (lf 59930565189677) (lf 3219847))) (node (node (node (lf 1351813) (lf 1597596) (lf 1351813) (lf 1351813)) (lf 90673421238059478307651596) (lf 5839167571) (lf 8523833403)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 121510330736797) (lf 3326247)) (node (node (lf 4228112407) (lf 15033172047) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 1062977070777794724) (lf 3539285)) (node (lf 30239321546787) (lf 12101532530700077006856) (lf 139104396091597) (lf 10201653272))) (node (node (node (lf 22541666230281) (lf 105564391079976) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 52232641372183) (lf 1720444884832075870)) (node (node (lf 1745029) (lf 12885549120) (lf 1745029) (lf 1745029)) (lf 16711688377) (lf 69825364418591) (lf 3408183)) (node (node (lf 53328528744465) (lf 125358553464916) (lf 53328528744465) (lf 53328528744465)) (lf 869299194036617376) (lf 132506789404901) (lf 3408225)) (node (lf 1384489) (lf 1695949) (lf 69826438291503) (lf 13422878792))) (node (node (node (lf 918820095555379332) (lf 102266124582956) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416622121) (lf 136904298930377) (lf 3547567)) (node (node (lf 153933305790472) (lf 14227767363) (lf 153933305790472) (lf 153933305790472)) (lf 12752216218) (lf 1585320401457348640) (lf 3440961)) (node (node (lf 123708011454617) (lf 138553498501216) (lf 123708011454617) (lf 123708011454617)) (lf 55531042054213) (lf 136904835670185) (lf 3506535)) (node (lf 97318121808009) (lf 7315628109) (lf 1085498367919587504) (lf 2031623)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 1712209) (lf 1892535)) (node (node (lf 5435957257) (lf 12214460470) (lf 5435957257) (lf 5435957257)) (lf 132504104607913) (lf 123709890978005) (lf 3522841)) (node (node (lf 121506572230797) (lf 116561655005256) (lf 121506572230797) (lf 121506572230797)) (lf 69823216705591) (lf 59930430971973) (lf 3293515)) (node (lf 11342749859) (lf 98531217785703672605851654) (lf 59930162339885) (lf 3441021))) (node (node (node (lf 73735) (lf 14228357204) (lf 73735) (lf 73735)) (lf 130304007577771) (lf 5839151123) (lf 1711436586065690684)) (node (node (lf 10109185075051814371347) (lf 13893058618) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1396146124410372118) (lf 9298167940976811344028) (lf 3457321)) (node (node (lf 12819112095) (lf 15435874383) (lf 12819112095) (lf 12819112095)) (lf 7084410014100092207262) (lf 13208364209916567371814) (lf 3473751)) (node (lf 56628540153895) (lf 128107668906121) (lf 139104127590573) (lf 11275395112))) (node (node (node (lf 92919001391241) (lf 11274936360) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 1540282755446259734) (lf 14093884496544365527102)) (node (node (lf 47830433718291) (lf 123158187999296) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184553) (lf 105785658223678075989245982) (lf 3522871)) (node (node (lf 10625756950164884619280) (lf 138552693194836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 869299194036617376) (lf 132506789404873) (lf 3514795)) (node (lf 26940786663433) (lf 1794255) (lf 132507192090799) (lf 14227767303))) (node (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (lf 35737416572945) (lf 9150562459341049888920) (lf 3162383)) (node (node (lf 14563877001) (lf 15033172035) (lf 14563877001) (lf 14563877001)) (lf 68723839311931) (lf 123709890961569) (lf 3547567)) (node (node (lf 2617548835) (lf 16644866148) (lf 2617548835) (lf 2617548835)) (lf 46734412128261) (lf 7449976939) (lf 3211631)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 1085497268139327664) (lf 17046683655))))) (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (lf 58826892337187) (lf 14832738445) (lf 811059)) (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (lf 132503030849709) (lf 14967087323) (lf 3326223)) (node (node (lf 1270046982769172498) (lf 15436636262) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 1564735) (lf 1013431976714764448) (lf 3342663)) (node (node (lf 11476983971) (lf 138553901154406) (lf 11476983971) (lf 11476983971)) (lf 125908377215173) (lf 7181459499) (lf 3359091))) (node (node (node (lf 2483134469) (lf 139648178307096) (lf 2483134469) (lf 2483134469)) (lf 59926672416811) (lf 132505178579145) (lf 136904768684216)) (node (node (lf 14026940557) (lf 125356540198966) (lf 14026940557) (lf 14026940557)) (lf 3959873587) (lf 123709890928845) (lf 3178785)) (node (node (lf 1302559) (lf 16644636744) (lf 1302559) (lf 1302559)) (lf 106115691405487) (lf 13134568224772871192612) (lf 3211601)) (node (lf 11342749829) (lf 1646665) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 1237127) (lf 1966236) (lf 1237127) (lf 1237127)) (lf 1062946280693907620) (lf 1531274456545771588) (lf 2072812)) (node (node (lf 1745043) (lf 126456320278586) (lf 1745043) (lf 1745043)) (lf 12416639145) (lf 53332690034775) (lf 3375405)) (node (node (lf 14966579351) (lf 2031823) (lf 14966579351) (lf 14966579351)) (lf 35738356162593) (lf 1908841) (lf 3162463)) (node (lf 100616656707747) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 12482723847))) (node (node (node (lf 7379454313395251101828) (lf 125355600674856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 136903762043081) (lf 3227907)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 34638710399019) (lf 140202833862815) (lf 3195197)) (node (node (lf 123708011454623) (lf 16644751446) (lf 123708011454623) (lf 123708011454623)) (lf 680003) (lf 132506789388457) (lf 3457381)) (node (lf 10920940892388331929636) (lf 1053962173398220994) (lf 132507192107217) (lf 15033491552)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 10994736881380318601250) (lf 647239) (lf 2040039)) (node (node (lf 1695903) (lf 138550008840236) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 1810525) (lf 3277079)) (node (node (lf 102814874558611) (lf 2031811) (lf 102814874558611) (lf 102814874558611)) (lf 35738356211759) (lf 6913040483) (lf 3457353)) (node (node (lf 55528088969251) (lf 17047617662) (lf 55528088969251) (lf 55528088969251)) (lf 125908377182341) (lf 130857723322538) (lf 3252619))) (node (node (node (lf 13221568645) (lf 12483526714) (lf 13221568645) (lf 13221568645)) (lf 59927477755949) (lf 132506252353681) (lf 8389615675)) (node (node (lf 11879587985) (lf 138550679928886) (lf 11879587985) (lf 11879587985)) (lf 3959840787) (lf 123709890863261) (lf 3178789)) (node (node (lf 6375612447) (lf 14228774996) (lf 6375612447) (lf 6375612447)) (lf 106115691372703) (lf 129757943210148) (lf 3424597)) (node (lf 15369281669) (lf 12101532530700077023300) (lf 139104396091621) (lf 3506559))) (node (node (node (lf 22541666164741) (lf 94569274638376) (lf 22541666164741) (lf 22541666164741)) (lf 3288719403) (lf 14564368581) (lf 2089087)) (node (node (lf 1745049) (lf 139650460008506) (lf 1745049) (lf 1745049)) (lf 136901614297241) (lf 69825498701855) (lf 3178801)) (node (node (lf 53328528793625) (lf 17047347326) (lf 53328528793625) (lf 53328528793625)) (lf 1441187618913386528) (lf 57731139051561) (lf 3318163)) (node (lf 6715398561535624495238) (lf 876621) (lf 1957999) (lf 1105987))) (node (node (node (lf 1207006482650996740) (lf 138549740404776) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1450033) (lf 123709622493337) (lf 3350935)) (node (node (lf 1253401) (lf 1695811) (lf 1253401) (lf 1253401)) (lf 94905178124557991190806554) (lf 9371950412022486253726) (lf 3350935)) (node (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (lf 1613893) (lf 136905372803273) (lf 3408231)) (node (lf 10920940892388331913224) (lf 7315529805) (lf 132507057660081) (lf 15436144742)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 1695943) (lf 2089175)) (node (node (lf 1140957193) (lf 12214362166) (lf 1140957193) (lf 1140957193)) (lf 132504104607917) (lf 53332555767885) (lf 3424537)) (node (node (lf 121506840682651) (lf 17047249022) (lf 121506840682651) (lf 121506840682651)) (lf 69823350956063) (lf 6913024035) (lf 3195211)) (node (lf 55528088969221) (lf 1630279) (lf 68726792478765) (lf 3375485))) (node (node (node (lf 1613957) (lf 13423050824) (lf 1613957) (lf 1613957)) (lf 90673421238057828838834188) (lf 6107603027) (lf 2072701)) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (lf 34638307680279) (lf 139103053717661) (lf 3375401)) (node (node (lf 6375596055) (lf 15034081376) (lf 6375596055) (lf 6375596055)) (lf 105015911309471) (lf 1892455) (lf 3359063)) (node (lf 56627600613411) (lf 119310502109321) (lf 139104396091565) (lf 1277959))) (node (node (node (lf 40133852274697) (lf 11274838056) (lf 40133852274697) (lf 40133852274697)) (lf 7449468971) (lf 1540282755446358086) (lf 1720444884832075838)) (node (node (lf 954848893111255172) (lf 13893107776) (lf 954848893111255172) (lf 954848893111255172)) (lf 12416524441) (lf 105784551419033653416149022) (lf 3424567)) (node (node (lf 53330676293657) (lf 126458065109076) (lf 53330676293657) (lf 53330676293657)) (lf 106115624272048) (lf 136904835916005) (lf 3440993)) (node (lf 26940786663461) (lf 1679555) (lf 13503516619794991923246) (lf 1695751))) (node (node (node (lf 918828891648401540) (lf 105564659515436) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605737) (lf 136904298930329) (lf 3383707)) (node (node (lf 1261025489527685128) (lf 14228676692) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 104466155389082) (lf 1585320401457250336) (lf 3473729)) (node (node (lf 123708011454609) (lf 139653010145376) (lf 123708011454609) (lf 123708011454609)) (lf 46734143692805) (lf 8855486620552901755048) (lf 3539303)) (node (lf 6789194545579406164104) (lf 100344827939109294114897932) (lf 8892402629997261095088) (lf 2031751)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 53331750395977) (lf 1761463)) (node (node (lf 3288604689) (lf 13893025846) (lf 3288604689) (lf 3288604689)) (lf 132503030800529) (lf 139103322218715) (lf 3195163)) (node (node (lf 10805813389) (lf 117661166649416) (lf 10805813389) (lf 10805813389)) (lf 69823216672815) (lf 59930162274341) (lf 3342667)) (node (lf 11611185315) (lf 98531217821735768159698950) (lf 68726792233005) (lf 3473789))) (node (node (node (lf 188423) (lf 14362574934) (lf 188423) (lf 188423)) (lf 130303739125925) (lf 1744981) (lf 1711436586065559612)) (node (node (lf 1269907) (lf 116560715481146) (lf 1269907) (lf 1269907)) (lf 1396149973036613654) (lf 9298167940976811278492) (lf 3506473)) (node (node (lf 14966595743) (lf 15436734566) (lf 14966595743) (lf 14966595743)) (lf 9371810785588483047582) (lf 13208337187768711561254) (lf 3490135)) (node (lf 56628540137507) (lf 8560262142083443769540) (lf 130307497500845) (lf 11543085063))) (node (node (node (lf 110512261177481) (lf 13892911144) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 14967054551) (lf 140203706269886)) (node (node (lf 30238650343447) (lf 125357211287616) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184537) (lf 123710025195735) (lf 3359035)) (node (node (lf 10625756967207516225552) (lf 139652204838996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 106115221553312) (lf 132506789404841) (lf 3539297)) (node (lf 57727649128487) (lf 1925327) (lf 140203907735783) (lf 14228185172))) (node (node (node (lf 9961593105864873607174) (lf 13892943916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 1794139) (lf 3211535)) (node (node (lf 101715631349897) (lf 15033983072) (lf 101715631349897) (lf 101715631349897)) (lf 68723570860077) (lf 123709890896033) (lf 3178821)) (node (node (lf 2886000675) (lf 138553766936676) (lf 2886000675) (lf 2886000675)) (lf 55531042021381) (lf 7315742819) (lf 3285391)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 1007715) (lf 17046757502))))) (node (node (node (node (node (lf 286727) (lf 102264782405656) (lf 286727) (lf 286727)) (lf 58827831877675) (lf 15906480269) (lf 679987)) (node (node (lf 1302663) (lf 126455380754476) (lf 1302663) (lf 1302663)) (lf 106114751783081) (lf 14832853147) (lf 3358995)) (node (node (lf 1270064574955216914) (lf 1966147) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 35738356244535) (lf 1013431976714698912) (lf 3375433)) (node (node (lf 93469629776035) (lf 139653412798566) (lf 93469629776035) (lf 93469629776035)) (lf 117111478853765) (lf 16040960235) (lf 3391859))) (node (node (node (lf 4630814725) (lf 11275567144) (lf 4630814725) (lf 4630814725)) (lf 59926403964965) (lf 132506252353741) (lf 8523849851)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (lf 3691405347) (lf 139103322218709) (lf 3359011)) (node (node (lf 2214846491) (lf 138551887888456) (lf 2214846491) (lf 2214846491)) (lf 106115691405471) (lf 13134568226422339960868) (lf 3342673)) (node (lf 15369314469) (lf 44535120453701) (lf 139104127639781) (lf 3408255))) (node (node (node (lf 1368199) (lf 2031772) (lf 1368199) (lf 1368199)) (lf 1062946280693907596) (lf 186923151433796) (lf 2072796)) (node (node (lf 1286297) (lf 16107651130) (lf 1286297) (lf 1286297)) (lf 16711622839) (lf 69825498701915) (lf 3391789)) (node (node (lf 14966841503) (lf 16912449615) (lf 14966841503) (lf 14966841503)) (lf 1441187619047702576) (lf 57731273498697) (lf 3211615)) (node (lf 127004935774371) (lf 8560262142083443753096) (lf 9298240007368015970476) (lf 12483354682))) (node (node (node (lf 7379454317793297612932) (lf 126455112319016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226791) (lf 136903762043033) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 139650862661696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94905178124558541550665770) (lf 140202699612319) (lf 3277117)) (node (node (lf 106113677893785) (lf 138552827412566) (lf 106113677893785) (lf 106113677893785)) (lf 811075) (lf 136904835899593) (lf 3506533)) (node (lf 89464347790445215167578120) (lf 1679437) (lf 132507192107185) (lf 15301640199)))) (node (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (lf 96218878664867) (lf 778319) (lf 2040023)) (node (node (lf 1695919) (lf 139649520484396) (lf 1695919) (lf 1695919)) (lf 97318390276241) (lf 53332555817045) (lf 3326231)) (node (node (lf 120409073885339) (lf 16912449603) (lf 120409073885339) (lf 120409073885339)) (lf 35738356211743) (lf 7181475939) (lf 3490121)) (node (node (lf 55528357404707) (lf 16913465468) (lf 55528357404707) (lf 55528357404707)) (lf 7822338331541218279556) (lf 1941613) (lf 3449251))) (node (node (node (lf 1155205) (lf 12886179904) (lf 1155205) (lf 1155205)) (lf 90671650296583557193433100) (lf 8265082710607389065360) (lf 8523833451)) (node (node (lf 14027071633) (lf 139650191573046) (lf 14027071633) (lf 14027071633)) (lf 1515685) (lf 139103322218653) (lf 3211559)) (node (node (lf 2080595991) (lf 14362001487) (lf 2080595991) (lf 2080595991)) (lf 140200686117039) (lf 127558718357668) (lf 3473749)) (node (lf 8412490009117514285188) (lf 12101532526851584983048) (lf 132507057823949) (lf 3539327))) (node (node (node (lf 40133852209157) (lf 100066832859176) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 120960776315076) (lf 69827243663455)) (node (node (lf 1286277) (lf 13087801408) (lf 1286277) (lf 1286277)) (lf 12953526441) (lf 69825364451415) (lf 3309873)) (node (node (lf 53330676293663) (lf 117661971955796) (lf 53330676293663) (lf 53330676293663)) (lf 106115691389105) (lf 1621353597059760200) (lf 3342687)) (node (lf 8486322024707362447494) (lf 876635) (lf 69826438324327) (lf 1597575))) (node (node (node (lf 95118293082253) (lf 139649252048936) (lf 95118293082253) (lf 95118293082253)) (lf 26941189365801) (lf 136903762026697) (lf 3482023)) (node (node (lf 1261025489527685128) (lf 1597519) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015911211163) (lf 1843297) (lf 3375425)) (node (node (lf 123708011454621) (lf 16107962464) (lf 123708011454621) (lf 123708011454621)) (lf 46734412161093) (lf 136905372803241) (lf 3424615)) (node (lf 97318121824421) (lf 6241755205) (lf 132506789224625) (lf 1966087)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 1827023) (lf 2089143)) (node (node (lf 2214731785) (lf 13087719478) (lf 2214731785) (lf 2214731785)) (lf 132503030833297) (lf 68725987057749) (lf 3473689)) (node (node (lf 10537361549) (lf 13422420040) (lf 10537361549) (lf 10537361549)) (lf 34638576148527) (lf 1876069) (lf 3244363)) (node (lf 10773348923200854310916) (lf 56630687899719) (lf 68726792429645) (lf 3391869))) (node (node (node (lf 13221798021) (lf 1278031) (lf 13221798021) (lf 13221798021)) (lf 90673421238059478307602444) (lf 5704933395) (lf 68726792364093)) (node (node (lf 1812127763) (lf 109963645616186) (lf 1812127763) (lf 1812127763)) (lf 1396149973036711974) (lf 139103053652125) (lf 3408169)) (node (node (lf 86441664369572614550798358) (lf 15301640271) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866543) (lf 61029808136231) (lf 3408215)) (node (lf 30239724216359) (lf 119311039013001) (lf 132507057627309) (lf 1278087))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 1540282755446358038) (lf 1720444884831944766)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 16711622825) (lf 105785658228184424664121374) (lf 3473719)) (node (node (lf 53330676293649) (lf 16107864148) (lf 53330676293649) (lf 53330676293649)) (lf 106115624272032) (lf 128108608659657) (lf 3473761)) (node (lf 22542605918217) (lf 1794253) (lf 13503584176538449985582) (lf 1105999))) (node (node (node (lf 918828892453707908) (lf 11543273516) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055115281) (lf 136903761928345) (lf 3178765)) (node (node (lf 153933775577096) (lf 14362001475) (lf 153933775577096) (lf 153933775577096)) (lf 12550750362) (lf 1585320401323032608) (lf 3506497)) (node (node (lf 8264866511433774596240) (lf 126459138850916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55530236715013) (lf 9150634525732254580904) (lf 3228009)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 1085498367919390896) (lf 16912449543)))) (node (node (node (node (lf 872488965) (lf 16107372568) (lf 872488965) (lf 872488965)) (lf 1053944579064422562) (lf 53331750395921) (lf 16712016089)) (node (node (lf 5436088337) (lf 116560447045686) (lf 5436088337) (lf 5436088337)) (lf 132504104607889) (lf 123709890977949) (lf 3277083)) (node (node (lf 14832378013) (lf 125357748158536) (lf 14832378013) (lf 14832378013)) (lf 69823216672799) (lf 13134568226422340206660) (lf 3391821)) (node (lf 125905692565667) (lf 127008023060679) (lf 13429720636300764741676) (lf 3506557))) (node (node (node (lf 319495) (lf 15033663584) (lf 319495) (lf 319495)) (lf 130304007577765) (lf 1531274456545771588) (lf 14020088513050138345532)) (node (node (lf 10537345171) (lf 117660227125306) (lf 10537345171) (lf 10537345171)) (lf 11437260579116744491030) (lf 9298154428528259072156) (lf 3522857)) (node (node (lf 12819095707) (lf 1966159) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 13208364209916567142438) (lf 3539287)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 139104127393965) (lf 11543830572))) (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 999917878962077846) (lf 3162371)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 136901614182553) (lf 123710025195679) (lf 3391803)) (node (node (lf 106113677910173) (lf 125358687682646) (lf 106113677910173) (lf 106113677910173)) (lf 1597507) (lf 136904835915977) (lf 3375461)) (node (lf 57727112241161) (lf 1794243) (lf 132507192058031) (lf 14362001415))) (node (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (lf 11215908654132681342992) (lf 6376104027) (lf 3244303)) (node (node (lf 119307817394313) (lf 15301640259) (lf 119307817394313) (lf 119307817394313)) (lf 68723839311917) (lf 123709622460577) (lf 3227973)) (node (node (lf 87650737709102135901454371) (lf 139653278580836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 97926681079912863791333380) (lf 7315742763) (lf 3309935)) (node (lf 1400875) (lf 15906480325) (lf 1007699) (lf 10470227992))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563317338136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747488291) (lf 1695823) (lf 1666398938913718322)) (node (node (lf 1433735) (lf 16107536428) (lf 1433735) (lf 1433735)) (lf 132503030849705) (lf 14967070875) (lf 3211543)) (node (node (lf 102815008792731) (lf 1966275) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244511) (lf 1013431976446263456) (lf 3408201)) (node (node (lf 1351717) (lf 2031856) (lf 1351717) (lf 1351717)) (lf 125907571875973) (lf 15906726059) (lf 3424627))) (node (node (node (lf 1122437) (lf 11544002604) (lf 1122437) (lf 1122437)) (lf 33538393350181) (lf 132506252353737) (lf 8389615723)) (node (node (lf 11879456905) (lf 16107618358) (lf 11879456905) (lf 11879456905)) (lf 3691405331) (lf 123709890928797) (lf 3391779)) (node (node (lf 2214846487) (lf 139651399532616) (lf 2214846487) (lf 2214846487)) (lf 140200686117051) (lf 130307497435301) (lf 3375445)) (node (lf 11611185285) (lf 57729796874309) (lf 130307900350637) (lf 3441023))) (node (node (node (lf 1630343) (lf 16912711804) (lf 1630343) (lf 1630343)) (lf 1062944631225090188) (lf 121510599237829) (lf 16980476124)) (node (node (lf 14295474329) (lf 16644522042) (lf 14295474329) (lf 14295474329)) (lf 106115288719529) (lf 53332690034719) (lf 3457325)) (node (node (lf 1318945) (lf 16913129596) (lf 1318945) (lf 1318945)) (lf 1441187619047702560) (lf 57731273498665) (lf 3244383)) (node (lf 127005338443943) (lf 630851) (lf 9298226494919463764140) (lf 12886007872))) (node (node (node (lf 1155085) (lf 16107503656) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 123709622493385) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 13422362691) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 94905178124558541550665754) (lf 8265145767599913156766) (lf 3326269)) (node (node (lf 123705863938201) (lf 139652339056726) (lf 123705863938201) (lf 123705863938201)) (lf 1614019) (lf 136904835899561) (lf 3539301)) (node (lf 10920940888539839889416) (lf 5436448837) (lf 132507057856721) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 10201194520) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 909391) (lf 2039991)) (node (node (lf 927837191354318982) (lf 102266795671606) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 68725987057755) (lf 3375385)) (node (node (lf 120409073868947) (lf 16913031292) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956087) (lf 6778806307) (lf 3539273)) (node (node (lf 24741763391493) (lf 17047683198) (lf 24741763391493) (lf 24741763391493)) (lf 8412634141899923931268) (lf 68726792478821) (lf 3187075))) (node (node (node (lf 13221601413) (lf 1278019) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307651620) (lf 8855446076609906966672) (lf 8523833435)) (node (node (lf 14027202705) (lf 105565599039546) (lf 14027202705) (lf 14027202705)) (lf 1507492) (lf 139103053717709) (lf 3227943)) (node (node (lf 6375596059) (lf 14362992726) (lf 6375596059) (lf 6375596059)) (lf 140200686117023) (lf 129757741613220) (lf 3490133)) (node (lf 1368103) (lf 12101532530700077023240) (lf 132507057823917) (lf 10200743943))) (node (node (node (lf 40134925950981) (lf 102265856147496) (lf 40134925950981) (lf 40134925950981)) (lf 4228259887) (lf 1761367) (lf 69826438225983)) (node (node (lf 1745053) (lf 109964048269376) (lf 1745053) (lf 1745053)) (lf 12953526425) (lf 52232909938719) (lf 3359031)) (node (node (lf 35736342700049) (lf 123159530176596) (lf 35736342700049) (lf 35736342700049)) (lf 106115691389089) (lf 1621353596925313064) (lf 3375457)) (node (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 69826438324271) (lf 13422362631))) (node (node (node (lf 112711552966797) (lf 100067101294636) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622125) (lf 136903762026649) (lf 3514795)) (node (node (lf 153933775577110) (lf 1695939) (lf 153933775577110) (lf 153933775577110)) (lf 12752216234) (lf 1585320401457348688) (lf 3408193)) (node (node (lf 106113677861009) (lf 16644833376) (lf 106113677861009) (lf 106113677861009)) (lf 55530505183301) (lf 132506789159081) (lf 3457383)) (node (lf 101716705222823) (lf 7315497029) (lf 1085498367919587536) (lf 1966215)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 1958095) (lf 1892567)) (node (node (lf 3288473609) (lf 109963377180726) (lf 3288473609) (lf 3288473609)) (lf 106114751733905) (lf 68725718556749) (lf 3490073)) (node (node (lf 14832345243) (lf 13893173320) (lf 14832345243) (lf 14832345243)) (lf 34638576148511) (lf 57731139264581) (lf 3260747)) (node (lf 95119098552483) (lf 98530627489893313900199942) (lf 68726792429613) (lf 3416479))) (node (node (node (lf 1105927) (lf 1695900) (lf 1105927) (lf 1105927)) (lf 97318390292621) (lf 6107619411) (lf 1711436586065690716)) (node (node (lf 3422740499) (lf 12482895930) (lf 3422740499) (lf 3422740499)) (lf 1396149973036711958) (lf 8265136760400524181660) (lf 3424553)) (node (node (lf 10805829787) (lf 15302516836) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 13208364209916567371846) (lf 3424599)) (node (lf 56628003282983) (lf 128107132035209) (lf 139104127590605) (lf 11274616839))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 1540278906820018198) (lf 1720444884026638398)) (node (node (lf 30238247673875) (lf 117660629778496) (lf 30238247673875) (lf 30238247673875)) (lf 16711622809) (lf 105785658228184424395685918) (lf 3506487)) (node (node (lf 10625612834976808763408) (lf 16644735060) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 106115624206496) (lf 136905372803303) (lf 3490145)) (node (lf 57727112241189) (lf 1925325) (lf 132507192090855) (lf 1695879))) (node (node (node (lf 253969) (lf 13087637548) (lf 253969) (lf 253969)) (lf 35737416605713) (lf 8265118743802991411352) (lf 3326221)) (node (node (lf 10805780617) (lf 14362894422) (lf 10805780617) (lf 10805780617)) (lf 35738222026797) (lf 123709890961617) (lf 3522881)) (node (node (lf 1335331) (lf 16107995236) (lf 1335331) (lf 1335331)) (lf 55531042086981) (lf 1925227) (lf 3309933)) (node (lf 8560118005452542083208) (lf 14832771277) (lf 1085498367650955440) (lf 16912539772)))) (node (node (node (node (lf 2483101701) (lf 16644243480) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 53331750363153) (lf 16712016057)) (node (node (lf 5436219409) (lf 117659958689846) (lf 5436219409) (lf 5436219409)) (lf 7084346957107568115856) (lf 139103053766869) (lf 3326235)) (node (node (lf 14832345229) (lf 126457259802696) (lf 14832345229) (lf 14832345229)) (lf 96114251522628260181950494) (lf 13134568226422340206628) (lf 3457357)) (node (lf 15369281699) (lf 7896134315035445444742) (lf 132507057873125) (lf 3539325))) (node (node (node (lf 581639) (lf 15302099044) (lf 581639) (lf 581639)) (lf 130303739076749) (lf 186923151433810) (lf 1711436585126035516)) (node (node (lf 1253523) (lf 123157785346106) (lf 1253523) (lf 1253523)) (lf 855785096552431766) (lf 9298167940976408625308) (lf 3195179)) (node (node (lf 14966579355) (lf 1966287) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 13208364209366475784230) (lf 3359067)) (node (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 9298240007368016167116) (lf 12214255623))) (node (node (node (lf 6198790635083801870468) (lf 117659019165736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 123709622509769) (lf 3187075)) (node (node (lf 47832447000599) (lf 16107700288) (lf 47832447000599) (lf 47832447000599)) (lf 9150449853405433495704) (lf 140202833862871) (lf 3440955)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (lf 565315) (lf 136905372803301) (lf 3391845)) (node (lf 26940786647049) (lf 1925315) (lf 8855513644349823500462) (lf 14362402902))) (node (node (node (lf 1302673) (lf 117659287601196) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 6376087579) (lf 3260687)) (node (node (lf 7969822190145161576584) (lf 15302418532) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1423172670715281452) (lf 1013431976714764496) (lf 3211591)) (node (node (lf 11208532131) (lf 16108011622) (lf 11208532131) (lf 11208532131)) (lf 117111747322053) (lf 7449960547) (lf 3342703)) (node (lf 32438747504683) (lf 13758931085) (lf 1007667) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7322efc4170bbd072e02281ca839f01140e744e9882a13a21c7c367071d13ae20a84ea89cf105427343a186d20e821cfc369073d178620b85e080cb01040324ad584c62b52562c041158903de02080f694cf045c5334afb955a18ea26fc4df0a052be621880df08a919fe33f807a93c70efc48b466189a60f3c4f18744800f19840034a0986e20eb24e6c1b903cd1b8637c86e08db71e8c36d40ab8156282214ac7a313990a0e14a8283011d2bde10882ee8e270f3c2e987130f221de2201c40108060912553caa70c752bd62d7853095e7134426689e495e32bc403d43a589de0e94229415780f6055c578c6790f1e1a8a577c08100fe0cf2365c7a30d952bb6312863a8ef706bc15a467f8ef619fa575c48505e12b9e45f88cb099222f256fcadf15cd0e461b3839095d310c421f4ae78bee17e4200858507c52b960b2817109710fde1fd83f707752b8e1958329011d2b861b583ba95bf0d9c1b483ba94070a5c5014add882e10442fb4adb8c7617f421e4ad98862115a56bc59712ed12fe2b08528897312fc1ea84b895ab162410d4ad3832e084412044c38422061221bc4370986114a568c7990c6d2b3e31286548cbb1e3c32e80068dfb1e2c37e4acd81ae03c2565c3ab08a62b263998704958f16c432040f7814a009c07b805e958b029401380f700c12b0e2b686228e371c6c1e74ac181e626a41a54abf8a16151c5358a8d0a3d2af616886229577107c1d74ab98b1217ca524cab3149218ea55bc75309e92ad63b1851e9567125421f49af935e2a8a558c56b155f11c43114aad8bfa10fa555c0db01ae1992538c2f914e11ca639483ad0f2e1c1a4f9c37113e52aa631e8aa7949210fa552c1b30a752a8e06f82b695430e5429d4a9f85220a040474a158c6e1d8e50a87628d271e34349469981ea19c633886988cf719ec03d4a9d92b61ae606788488ce719cc06f86ca8cdb19b435c4a9b828e0c0c1aa46b78f1a1ada54cc5510a552a5e16a82ae952b148450584408e2b1c541e74a9390462a460628848951f1ae43c0869493a327443944a8d8ebe1ad2545c187055d27ce285851c8f07142c218844113e61c9c3d187829513054c0774a878a422a16300844095070dc44fd4a8186e2111253fc36b088929f602b80f494f7063c0f5471785ee0d12333c3cf0cce1c5a53cc06f049129de06688488d2f1d6434b49a993521a4a53ac1b9056928be517863894e70204148833d06b129c631583050c7226f41a24a6f8c4a132424a8655145a18ea536c5fb0c7129ae2a381b903c529a60dc854903cd1cce3d1873294cf02ec242811094cb0b3c1574a63870615542964a61861e0d1252fc9ad0f2529762d586428e230a74144808e8cbf197c38883ce94b7189431c4a59812e02541a44a578af215fc28e4a5588621152529c3ad01320eaa528c50b0a71293e31882e4949b17fc32a4a4b84ce09740fc4a498f321cae3c6872a948f0c6415b4a458bfe18ea198c331011e041c19982f08663083c1984a43818a2092520c3830a5128fe2198491088528f64098a3b819e1ff251cc4ad0c8928de38983ce86630cc41774a35866a0cdc047468d84220bd2335c68d079e19ac38d4a0d86462832519c4c90ca928a609b82f105ea04e4514427f84fe023a518c2dd0ae228aa517c655145b1e843c941fb865a0cbc047417f83f205fc0fd4287850e07e2515c4750c4528a6130808e944f066c1574a258b1a17ca511c58d09161902510c3fd07f6190250fc1a5055d28762398622943718942cb8638936326c429d4a198bfa18ea50bc60b0c1a0e82502c235140a18e250ac7810f35284e0b8847301fd28461b383690781283e1208243080a01c2506c325011d282e3b187810e59282612d8139011d281e2088413078528163cd86c78f021b1a501c285011d1d7e3cb875e9403066415749ff8b66190a4fec3c307820fd41c849fb886211024fcc28f10391a6e3c8869a8d8b1e5c36249f78b72190a35fc7910d7d27d616a846d0ae2188a479c8f3003527ce218860693e31f6c495808e8ec31e343b048b391661f1400d49ef853207e24f6c2990bed27ae16a85670c4527a63d0874e93cf26b435946cf8d9e1e8c34749e580f60f3c33d89e38f221c4a4f0c4b30c89277e4de834a8eaf1d643ab479589e21e543cb87508edb1e343b646d98ce21b623d0c7a30f4127763b6878d0f4d276e3d386d38f1a1b4a4ecc0c11065275e3d387378f1a1cda4eac58d0c85274e0a9834893a31e5c34849cf8c0e18ec3c187a30f2527363c1860693971c0c341c07b0cd61a0a4e4c29306ad27162af89c4938f16bc0d4852a938b16bc295472f82a60d1a337c66f0e5d270e1248245030208724dfc153137d27064de8346937f0d1c31d89bd8dde26ee3cb87949373031441949b7885614124dac0cf106526ce28581910372147c29c89b18eba1da63d18768935f1bb44d6c7a30d9d26ae0058015035926a63c686f08ccb001c03d86610f2219ea331c0070cca198a4d3c7810ec51bde33886f6934b1e5c39449a3800e0f3c331878b0e290a6e215829b0bed19a6003866b0cd11b2e36782b684f701ec13d86790f1e1b2a4d0c1a1055d267e176824482d705ac0af808e933b22d446088bb06e210f21efc3df0035266e0dc85391333180c15a499781be115a4cac4550c0a0ada4c9c3830899) (q (ReplayFast.packedGroup 6 0x7a25cbc317056d2e5621a84409727251c00c800f002e1e423e5c92b0f9519062d5864096172e3c5854b9184ea07aa5c6c5b30b7a2e325c7c5ab0b6e2e3649f8019001e005c00d4b0b92ee24dc2d88019001e2c2a2dcc5b30b712e2e44385ab11052e2642185ab107d2e1e1358356970b0c7418d867a9707062c28f4b8185820aba459c0c1019a22ca5bfc051029e03d25bec1e3003e07a25bdc0c1019a1e3a5bcc3090e2d2dde24684f08faf00ec01c80f28df70fa41f384448b7316e44bb465f8e36197c33486fb05521f5c1be44f3881210342794b758e3e0fb621f83ed08812dce05a80e70d0e1a6c0824b7194ea094a5b7c03115f92db61b1835f08812dae0a48307068d2da613c814f06912d9e0a4813301dd2d96219847d087d1206219848d098a12025b1c129025619520adcaf102b52d86207840d0ca12d5e42d8b5696bf1ea438c853696bb291c3678a8896b3212c5138b5896b703343a54b59855e069c5ac4b3581be132459a4b5981821d2a5abc00f0032005c3a54a3782a628dc1a3432b86561c4257fc1a703362bfa58ec9a50ebe2c725aac433091a10fa25fc381097d2d4e0cf8b0496a3022403f82a0969f16943234b4d960a21125a5c60f11391f2e00787ca9693183c4374907801e241a5a3c6090c1e22b25a2c03b007203c25a1c311062619f25a0c72d134e148259fc9a515012cf6318830914652cee0c8851e9673054c41e4b379136006400780170f152cd62188a8908aa1ccc3474b33934a1112598c6311465154e2a9852a93b3276439f4b2f858a0aba596c1a9055d2cae32889d708a52ca61b88520964f1234249871a964b183c40146f9883e106c58946a381be10c436886d7134a1a5c38e843f01e203bc57c847d00a204ac0ad84d50df21a8a1ccc67d0e020e62591c1b90a8e2c7a590c1b9163f142c29d4b1d8a960dc45434b1b89922c6630689649217003c4854b178b66192247fc00f11fd2c5603d867f0d821a74104810505d52c4e26284cb13c92c46028815101e92c3e100851302f92c3602581e6817310d406b80b8956f21ec44385b1001e2ada585c0170edd2c2621a843e847b08f41574b078c8a2632582c0cd01821e32129c6310ca60bac1298581160701ec3be85d2960313042814aff81821e4257ec0c1003528262a58a0895bf054c53e4ab7802e00643a14a378de21a4c53e4a178c161faa38bc2730e2d28460dc8a7513ce078a489c3190546291c47d82b4921f0e741de490b8032005c45949078032005c3ba47cb80321f2a47dc1b511f5240e35e87ac8fab0c543ea48ff8032005c3c648fb836229ca47bc191157d23ce07886cf148d23be36b871d08ad23b63498ab691d30b4446f48cd836206240f348958816272c1cd4877904e0bdc41548558c1618344af48318c162102405c52d0a561fde1fe838c8fc7015c1a589a901e91f6e0c881ea8fab0a8c0da82b48dd70d7437586648f9b1f341784333820e0ccc179428185020a443ea47d78a1e0a523eaca0d011e041c17947cd821e0f723e5c0170f0d1f262648ace8f7b16bc2d180190edd1ed60428a1080371fbc00d47978fc61e5a3c8c7f70f211e3e3d8878e8f1b1fcc3c6478b8f821e2a3c4c7c70f111e1e3ed88f28f0b1f7c3c347818fd61e123bac7b50f011dbe3f387748eb31fec3b7474b8f721d623a1c7bd0e951cfe3e8874287c71f5c1f146eb8faa1cfa01bc0370dd50da6023836886bb1f2c1ae47a38826285a1d0c41307410e7e209839e8e831f5c3a0439b88160e6a1ccc40b07310e5e205839687370d841cd439986c20e621cbc361072d0f8e3e683e2803300641f1400f801e0f8a00bc01707c5006e483801a8f2f23ec00d4791921e006a3c7c80b00351e36485801a8f17225400d4789919a006a3c3c8f700351e16481801a8f0320c400d477591fe006a3b7c91300351d6642a801a8e9721dc00d474391d2006a3a0c8ef00351cfe476801a8dd71f2400d43dd87ba006a1b4c36900350d761ae801a87a70f4c00d436786ce006a374c6eb0dd11b9e37586e68d631bac358469f8dd61a7a33bc6eb0ced0f3e3a583ce80f71d2c03d473b8f161dd2357c78b0d5d1a263c586888e031e2c380471f8f2228da003c791000d1b8e3c886e28cf31e3c33c46f98f1e1d0a09ac6f902691af637c86bc8d931be436446a98f1a1aa2342c78d0d091c263c687088d4f1e5c35346a18f2e1a82340c7970d011b763cb86dc8d4b1d64352471d8eb21cea386c7590e190fce3c083f28e331e043b7470b8f021c2a240c7a3090105f63d1817c81731e8c05c46078f12181a354c7870c0d1a9e3c2860689031cfc24046a58e8212021f9c71f07e51a8638e83f2879f1c641e7417d8d4a05f2342c6a902f91a06353817c826b1a8409a40b98d0a02e203dc68100f519e633c807a8cfb19f403d4aab95ba2b7a539c03b155528a603f8a728e27103c3894a11811628a24feca1113f926ce2a389b2948f0a8c5234a1385b6284a0dfc03d037d070601e81c08bab103c2ea4421881210821bec35f06f9174e20785d289b3103426c44d3881a134a26ac40d09a90e6e01f839a873300fc1cc4397807e0e5a26bc40d09ad039e01d80e681cb00ec0724a1786d2285a1c6c3670719018e020806280bf010402f406180820182216c411085910be208842e81d3010c07441cd808a) (ReplayFast.packedGroup 6 0x22fa601cc370c452c06232847315cd20ae45f8877119211942378ae71176125427740bd900a0b5c40280bd02cf183445e40bd982a02f4074c609119502f60b380bd115e0e542a4860f111e06e443b88c90c4a03a4239882b1182142c29d876b13762fec31d482b918a0ebe2af862282cf183c44780bd115e0e5443b88c90916304c45d8495117e20ac23981670c12232c1878b01180503a6187864b072a113c5738c02817b308462e83950a92183c44781b9089e10c462b88bf02e2309424583af0a0620ac0248a13017a050c0744c258c460e541d18c251879315e21883950a92183c44781b9089e0e8c43b88c909da125461288c118b210f41b58c5b0e72315a62ec473117e11bc45d843110ee232462c8ab298b70e542a4860f111e06e4227887711921c6429d85fb118a157c304852915ce1634229863713761cd262cc431072a113c393873318af114c62ac60915cd309628a850b184a14ec38c872c91db23b407a4c5386220c4c4f247958f2a18ea628c7a1159d313e1a389a9935203ca5ebcbd7076131364ee853c949310c424a8a489897157c29649c194b60c3c4e04c49934a2aca623c2fd0689307660e8458988b0fec1c84c338dae1b4c38e87a718652b2e5658528988719e433a806a987310c42294c278cf61b8c180499d81be265e551860508a921de4cb88af184e267440288770c1a22f445f86090c1e232c573888f01be0c3c61c4c418c02148a61fc55f0a520fd412ec5f90bde09742f04c398e5e1bb439987a1186711542fe8a3290ef23144cb88af1172190c32285a10b6216cc48584a110ed30a630288fa933b23144ce88b5183315ac16b8a2a933b267460ac60b118526764628997115e309c4ce88bb08de0b5c561860f109e3054447499d8746231421d899d1182157c2d585290a562884565c0350719288e2a2850b187126761b885450a2a309c45f843b07461f0c45888b70c1218344658ae7117a0e542188acb08a6106c39a8c290ebe267451189f29827031c4154997932e2312359c0df183207ac0a386b30d6a0d544d6875f0606147c3018aa293ab269457449978c1a22f44ea88051866150c2b6855f0ad6155c42788c1116a230c02b8395182622ec21883710c1e0eb444787050e66265a609c6430b42304c3224c398e6a1ce43af870b0e3214841d681d50a75275616d8c330c1e223c30588c313aa30e261dcc3b0a6d275661989d5187b23042af88c498771dc43b6871d0f4e114c2fe8bf093ab06e430688bd1866150c28588c50ad622d41ca853b0ed61d7c4ea8a8b0a3d30e64278c378ada231261ac169052e0d6a619c60f111e309c55e86090c8a182c306848b118622f45738449117610c421f87270e662be42298805072a11d445a4c31934a1cd2617c8c30aae2312616cab1118930ae13988f69417282c21e4c27984e191209dc13b09d530a639689a70e161c9c3b487330a160e5428e84530a6e294c2bc85d115e5309e256882a984b10c421d899c984715ac46248b3916620aa610c0cb1175304e45c849f18253056304860d182a232a60fc3951805307638e8770983712943224c1983d62a3c0794c1785aa2b0a60ac8bd15ce0e541878c02982712bc4854c11911e18ac4554bfb85f22fea607c2d51341272e21884350a76001c37f839684bf097c4e54c0d95462f765ee8af89397060c10d46f386921c6437941b78a7214dc0db89cb072d302e38c86d4981300cc1c74c078bfe194a267c45708b210e43318715099e19f206ec0dd01b21992602c2a5054e001a601c5491806180c3008a7517ba114a601c1b90a761dcc3b886d90e3a29d430284529803277c31f4ac981be27421d7c5030a12130420c845315920eba5ffc30d061619ea5fec6930ea52fee17e887110560abc0cd88b297f315241ca83ad17ef0dac2944bf585a22faa5f9cbe90b2e269c3cd863897e313243284bef830e07825f6c60d08ed2fae149835a97d3165c59d49d1888227440784be7884e2f96238850897c70b9c05a857d85ca0b9c2be81050d3e1c6a5f0c43309222f3c31d44df88c2137a5efc565155d2f7638e86d6979b21040668bcc97b720a4066878a97b3033439f4bd3892a2f4c31b4bd78e161cb25eac31905462cc44ed8aa295fb1c243cc4a85965e069c0cd8afc937f2a1428e4317892a26fa18ac317062a19f25e9c7990e5611125e8c9a513f52f3e3cc872b08792ed64988bb4979b2104060878097970b7c1574307824e04cc2784125860e04941a3450f8552143c35342ab855610d43534bc984aa09440f14125824a0b9a5e3c12701e12f16286851c972f0a8c06d8b969787180429d4bc18e2a143c3314bbf955a18da5dec15306952a1e138831106891afe35f867a8eef1d7c4d2837b03262a1a366c3190ca509f6366827c8b3b16741e787769777173c3294bb98ff224444f24bb78fda24144f24bb58fc223e44f24bb384f2053c1a5414b8296036c0794bb1825a0b9a5d7c83d018203343cb4bad855e2eae0d581a9033e2ea63a180c1104d1026204840d09dd2e9e1b1835f08792e0e2878b8294ff163431a8a7f0a5d2db65a28b6d13c92e9649a88fd0fca2792195c2c106b60cac1aa4ba39746198c53dc04b14f52e8e0c481b103c523ee15a88fb056d2e860a7867c973f15841c64b9d8096064c0f54b9b819a1e425ccc1eb02f2))) (q (ReplayFast.packedGroup 6 0x151c139898b12fa271c446487180a221c24e8c0f116fe21c602588708eb318245a3860b130a18344b38a930d5632944938cab12b6037c36886d7134a1a5c38e8ae901de2a2457c848b028e25cc26084710a051aae304865d90da182464f8848832b2a8c074c6d90c0d0126304804910da061c54b40498c1221243048b470c162614306896715263294493804912fa061c65a852d070e0dac0dc8cab12b6037c21889490ff2244415780c105a21d64472817713a2110453b804b0e4e1cc40ca89ad0ce21aac074865c94ef06240c789d1088201443938731135a19c407482bb000e2ffa024c1870092188415740498c12182c4c28cab12b62d1c30689671526329449381d1196a037c21887fb0f4629dc28a80eb13fa012402f89d101522b8265ac1870c3e0aba659c3710c8619142c6848b141627ca02ec05d13f92a56218850b0a8a0dc454a4cb18d7a078a45ec1ab117a14a2549c60915250a5614a875c995f1c9c2204cad8152017a655c0cf0c122122654c5a90c85297e315830514bd329e3b1863c994b06e46524665809e1992652c54914dd328e341874d09a9005e4a58019002e1d62650c6f10691327e16a8c9d8182280406687589937142c2a2851e98eb0c8c17a818104351f362648c0c821f043c00a800b07c21f3463a82f4992b275c5f845698ad214a25ebc285186a2b8a1cfc047073d1fde5eb843c8acf12d4324428586a60d541428b028897159c4f581a518c614b4295844b0fed318e019852c98af318c3d24b1f8a8a2c7a133cc5704cd2a8620f815509e922be2a2850b15410dd61b7837513450a6e285854506e2300c64a852083eb0e541b885450a1607d2133c8af03ed07d629d8bd10ed501862f885f707f202b421640298532099c0fa81f900520184040829b085617842c285f884cf0a6413384fd08560d6413281cf001a01840bf4c698bf231a42fb4c9982e60d6a100c2a30a1606ec100818d0a761a043b54837819e20da64bc35b06a60cb45814c958e3a1d9260ec39501be307429b4c93818603443c74c91892a32444f94adb934a26ec56d4c918ec618fa647c0cf107d3236067884297872f0c22b4c8b862217443294c89819a20b2643c57108e20752598c319166132163b780c1107d320e41480c1055e06645ed4c8196f61ff263fc48b0c8931f617e8a1a98f71c842104c7987fa0e4263bc44d01860d9a63ac26104352aa62cb8aa898e7010402281f898e30c841a94c6f970a19ec265865498db1e14060883a98d7037c18c82bd13b628ca133c5f90bee099c634c5850bc1319e46a8c65819e20b2631c9bb14350af61518319057931861e88411082600ac1dd4c5f819e20a262ec57d14b5316e30a861b131e13244b14a5f85460be453a8a5f0c75018e03180fe98b3009c07f402b80560e4262bc1f5014e07da483c837120d30ee1ca84c9187617ec3008b2a98ab250c2d885a111fd30f61308265030930de045808d067930be0cf82ae81d3035c15380e905712f06313858f0c7114362868bc0956b2ad450d453984a2093429c4c238aa2271a60ac4b5158d2da612482410b460872581c16902ba023a50ccbc308a522fe0848488916717fc551484f945a194a05ec0bd109e0b5415780bd1166213a45ec38d07ae30fa459c199116522d631385930c7113663a484d8915f009c03048779376269424a8a191565075616c862282cf06d40d8866481d3075407840bd982a02f4307888f10ee23240b380e908e211b423188bf117622f4218849501be10fc393873318aa1152074c167184603a455e88ae82cf183c44781b9017a22d42a48a6f02cd2b9e16882ae94df037c1ca8a6f08ae181430082b9181614ea537c73d0e721b6438c82b90c0614ea3e2cb5509b103a6307888f14de1f143d180e8918b054c3e140e981d2059a3e1c49509e103a63e180e890e3301433d47c3817a21c445a87c303a203ac57388c5155711c421383bb078600ac02f80a5014e2f9c283848315552b9e43b88c90c4a192c307888f017a037c22788bf15ce265e51987ad0f561b6438e899690e31f0c05e860f111e2da413988c510e2183445e80df1606182c46181b90a920e5415d86d5138e1c6458f88c0985b054c51980f30ce21eb2612c60508ad27a632a89e909e130862c7818b13452da65b485491829304e32989db05752da6307888f14de2da2601c0df072a2b625b4c0bd00ae183c447860d117a037c45b81b9182922de0f489e705751f0e3e18c2e916312444f247c38a8602f4307888f0f8622c445b81b9118a15ac2af88b51182015c5818c030dee1b6435e8b69056a0aec0f381e9054a0a9c06d819304e21992601c543118a15ac45a855f1182142c307888f03721dcc29d839502cd2c0e307888f14df0c3c07448cb861a0c2c36c86bd03ce07a40c9818b04f229cc33d882b980a0ae2076c05101d902f64658609017a22d440282d70c1a30b441548cb817a22d4611880505b602f451588b4905722f446588bf0c1e223c43b88c9115e2fec1878c1314de22ea05ec805017a213c304882b05ba300a580c1af030e07d2415cc2108ca22f423788bb086221dc4648473117e12544658b010c1e223c31287c3116e1c9c39587330f421e643a98a5508a62b3c328863710560c1c1ca831b0af2107c5814c2188ca22f423788bb086221dc46484731566) (q (ReplayFast.packedGroup 6 0xcc61ed85af0aa2097c2e44183928e07f404683db043a06040c1833111a60cee15782d112850cc645c862b05f20cc449d894300de2cbc42d889b060a0a8c53a82e506671b7436843318b920a862ab8942850b12d4250801885030b3450041c9986a283414241c585fa1254600419d85fa311c4de8a1a80df0b545004015842201bc4878197038a0ef448784c30b6a0cec46f8197121e130c2da81c9114e066c14082af05ae08440378241032e071419d890f002a130c2da82a1014e06140d7826b07f200342b3819d019e31e42c6858b12aa2074198899f0aba2482198c81d12aa169c1e2896112da037c24a8a89177e1a42140c19703920cec0e2819b018a2f2a13fc0c51039065e009821100de243c0cb833304fe0a0c2da824484ff065c0cd8b2f130d065e009821100de0a044878013042201bc3de8331139202ac569819704fe091c08385ba95a701bc108890f0f7a0ef643385b5077927261088ad3048a16d443343318f7a004c108806f05e6041c13f83310506219a3dec9c90f7a2bda4e4c21100de0cc23dec0c50026243c2c580cf042201bc1de80ab04d60c0c0e8858d080216d41fc895511be25fc4538b51103a27244c387bd12da137c5f28961150b32944904a0591ae329446749bf92ba329448e47bd892a1ef24d4c4c115f109664d48348839b09640e6490f842201bc1de85670032168c4c385670032168c037821105ea041c13f8af703362a140c28c3d140a18440e647bd93a62efc37742a18482061412c82a08abb015c1b881e90d6a26943af89be802b00342b3821100de067400a819b048e1ef44bb43c588e215741e241c9842207240cd81848b77100409045a788c6243a2c5c567098616f458789888987084403783bd8336091a19dc013042201bc140c2810663066c120428d81be134a037c06f15ed07160e284c284ff004c569828d04fd08fe1e283bd0aba0e820cec19d048e169c2dd406f8422004c2b3806f00da00645068a3505ea04f4198833b187a09a411f858a8b7b16f42d480188b7716ec00c49c984b6272255dc86712ee151c4bf4a058422004c61e824113930a0419d499f92ee152c490478b8c861004322405580aa2aea346c319056916de24f84af166d159e086868c83f72d3c32385b7166d00b645387c1113600b40a3816d02d222842b38303141a07ec44788ad0c622ffc45588a9019e227424a89e90ca31324306889e8acf2814016889b0f8205743888352822b17dc1fc85f0805b159c4e4802d0ace0a4c3c587c1113628340368121133e04342da85a3166d00b62b382930f82226c0168c3f140a19441a88aef027a023c08a8c6b04c20902016c5670f1604840168c6b140a0aba2b3c567053a28141ad421984320bd22b3ca050acd327e24a8444940b0b4445445678f161f0444d8567111e283464f835102420bcc144802d00e60f5c10d8181055d159e1ad889b0f821944456863110de1e2c13582990e2221341aa813d0242019c016807307fe10142b388ab05f628144518cab115128162cb8191140932ae2af8528993f2834083871106a1325e2d086488ca3325c630815d0e21095e32a82570ca103b60a880ec992301ec3be42178646085c1774c6186b60d5414e81fa973f0b645cf4a1d85b62872608cab105b629da5dfc9a513762efa5cfc29906b52aa6297852b07f62e7a3c5cc6110de047424580cd019e03043c58bff115222ac44e87c111360b441ad83550e220c944478c1105f60b443068c2f113e228c2188aa898f7167c2954c6b8182066c3c54c61823a2fd44544c5b821a0bc2628c58705dd30fe006800b17b530a6250864497ff19143218c150942168459b4bf18b42190a5f0c09901e92f5e33f868b01cd2ee64be830f11452ede3978c510dd92bc62d6859f172505665788158971f03045008b9a971b142c0dc85470a761dcc3b686d90f4e2e2e5268a748987065c26147db8a961f6a5bfc0f30d9e0aea465c1b900ae232c5a34b7b8db21d9a5a3c1b900ae1b6435e8a75057629a40f482a5032609e41388a7296271cc42204b0f8b6a168c5c949cb88e60b745614489821a12221b1c36313952bce2d68c3e821f004408745c98826105c2a043a5892a189431d87930f422fc4399843109921e64395843d0f3a1d5c1d28a3304ae2954098840f007613c4277809d07ce19e463d45c18b820f5c2e4465f86be197a4e5c601139521c601c887086eb0d7c1ba46f9881a1be2570c5451921059e01e8166956f0d8c61440dd80760372555c40d15e51bae01b86ea953710345894a978c6231aa163c2c717ad25264a48bb8952724f45db47bd8b6a1ef253bc56b155527ce3148be093a30aa458740b9854e02e24b9c54513e5242e6308a06890318bc24044bf8b5a12fa44ac03f112923fe3d18ab68f6b01fc3da48c78c1e316a446c0c516f51e8e2d48b8c8eb316945c745b98b722e2a355c8b912151a564a188fe8cbb011c3d143a1808e0e8200bc0bd118d003e4a5800f002d0126304865d0c1232ac4ad804911ca2d1c549860d12ce182c4c281b913163294493856b0ff61e8c0e880eb155625cc16884310d2a2acc5748c7f13211a5606f87270e6226b433882bb153603ba024c609168e2a4c306896701be012430589850d5606e44a487f912221d6415c82bb06160c344e886950cda21c40f381e10a86) (ReplayFast.packedGroup 6 0xafa495c50b0a8e2fa248bc4c516ed1aa635486de857f1e8415f490f818a2102485c0bf01921e12229ca010d7d0afe399876908a617f43008655057e14ea475c6531916173454d48d3818a20b2465c50b06e2282c29048b9818a20f244dc0c5107121ee062883a90b7190c322878b12da168425084c2906f0dc451142838b5e0a0c1244811868a0d1c13c81588fa70d0427847bd90820e544194783834e1e5a35fc0bf01921dd2104c6bf04110e6620583988edf00ec01f8ad90fb91d8e33e8b4304e20d223a0c965167a23220a6c14d09e11c4606288448de702fc064878c8d57033c4ab468d8ec61492310c85f074a217230fcc550c8d17a65d88be28b6f07dc00c85b68b93045434a45bd82de058404745b5911216d42d186948b7716b42cf86948b6f03e43c745a783ee03e400c876e8b1716345fb4567979e2bb22aec12d16e5156e25084b50d29147e0fb80f900321e12261c0f903ee00643cb445d884213ba1c4c38b0712105e1f180f900320d9a20ac0f9003207dc3c0441380321cfa098c13101e50afe0d78303057d0a1614288570a8a2192142c54b0a8e247a013c0270509072601381c8802b009c00a4197804e065a208c0271405101e01385bc87d3009c63043db804e162a163c027058d0f660138b028657009c19543d1804e2a7a00cc02700310f160138ae28157009c05543b3804e28d2141c02705050e1601387108677009c506408f804e023a0b5c02702d500ce019844c867311345108c08815f02a405781f8866315ac3114321951a1482150c9810c2e258a14fc4b3093e12bc4834281899230ca12fc2c3143d08f61ca84528437119422e417982f20ae20fbc0cd120d07c61f489e4830731d417840f98182241a041c9d30dda26b4399899c804f009c49f8411082e17bc4a1861f12860cec041893f1286105c20880270bde15ac2b6885b122e155c49d8811194a183c44d4083804e020c3218946810724fc4a184170822009c04188d30bde15b442d821b126e17d4149887b0aae24ec285856b122e150c5f4875d0ed20ecc10d8937128624fc20b8411004e020c46985ef0aae24ec28585f5052621ec2b6885b0a8603e40f88bf28107250c013893f0822105c041856d0bdd03561b8843109920e5451184528107020c11e89468107020c44d885b1286009c49f8411082e17bc2ab893b0372035449981f7127e250c20b8411004e17bc2b589170aae24ec2fa826b043624dc20a860d0c3a24bc2838395028e1bcc58f40d5927e250c20b8411004e17bc2b589170aae24ec44d80490c1a0c3c49784c9183d023606a84588107250c19f8027127e02340418411082e097c2ab85f303060a7a12fc21b126e216c49d85470a1607c411c887b03070f641ed83d10306241a11ec0270c8508e617e8bf28437009c49f8411082e250c2af85ee83ef105420b8303061e07da0c1c0c1019a289c3a0418183720aea0b2c2a30d1903e61ec83db07a20bec48386ab02ca0c841aa4027928606042c6893f07b20f6c0138937161616bc578887b0c1e226c304894b0116234c16883d907b60f440c182af120e00c40608740811709cc17e823a804f060407c858d127e0f6c1e885150436171c01385e90c1e155c49d808b10f608e413988d305a20d4a045c609011630dc3228a6705e908e644d88f710f5009e28a83db07a2171c0e8858d082602340418411082e17dc14f860f1136182c49d854703720b44311860d125e191415784490062009c4958c7904be278a10dc181127e086c305893a8437151c307860d113624bc0dc823d0436245c6528238843707442b580cb043508f6306892f0a2a1634495825f047a245a12fc50b072a26c44b9423d8822105c2b5890b0c4208f42fb421b8826020c208846d0776281c1c2805e842328544b9418190b6060449f828f082e104410885f683e3189430a894a83df0b0c4d041818302216a0f6c27713c906064a18181127e15b456e81ed03de0aba0c0c93f03020f6c1e885c703e2250a0fbc65b129507c62b181a503ee14b20c0c93f066224ec07c83d9011a022c1ed8415082e2c2c0c088b90436097c44d83390546191432d8943129615b4306863115ba24bc2b685ab0826104460b82d5055e07c40d18449125631e43c183bf06e2245a12fc60f128508e6065881084370cc449d858d0822105c4f685430ade245c285864509160a0416682af030e068c28f87410eca030c3378a811255060611c82f481f324fc1ec808d07b603e43d188ff1616086c0c0825f054202340418943055e2b74168829e8543216c2c683db0a860a8449d89430ad6245c32283c512e62b9c49588d3165e30ac2db43c58a161d743b4860f0767226c0dc853b072a0cee306892e8663156c2e4425f80de250a11cc08b14ce191207cc93f07b60f4407c85c712860f6c046821b04be060411c80830822105c625855f03ee0a7c2fb41f78abe0b540fb844b076627aa11dca61137a296a11cc94303070b4461740f9927e08e40c18adc804f03e4013805e830724fc2d789370476060c2c6833111360cec469821110b620dc49589430a8623ac3e984070ad6245c4b987671196204416b82ae8423084449f433b84760cea1dec2a701ae0ae2198cb2f128508462b68942830724fc49d833107b60f442e3823b030608444a185570b92303c0468b2f0395)))) (q (q (ReplayFast.packedGroup 6 0x5342f983f3013e025c476464797fa03d22f9c7bb13fe1fb20a6c4cb029a27a43a889a515590fce2a782e10c1e0fcc607886f166a13ce306887e87e7054c279874f0eb61d444d687a10ce2269407a8445155a0d7c1f944f382a613cc2d9872f0be60f921f9c0210ca609441f9461f94ba06a444345f38c6609c461345b389ea245c37686ef0de21e844d2869305ed15a601d8039007a2dfa2adc1530996053406d89e90e9e17fc365454f82a60d24244c6ed0dde1bc437a87a1134a1a4c3ab814d09ea2f8427a891705ed0fce5a783ed0cf50bde3eb8b4f01ea111437d835f05ed0fb61e583c707cb212c4ff886687972c0c43743c7980a23ea00ec01d188508a611483090606005c1d4c93710890c06341872504f6015c21042298452211217bc3a90dc908a6114898685a71914654855a845331fc114422b8912187a114cc2b02a61fc418082290f5a1e943d586f7134a1d5c397834902aa13cc0a684f109ea09ac11583f3111209bc33c87210df61082115c90909820f2c1e38888845330ac0a987f1060207445a782d307ca1d3c3ad87510ed21bdc4d2872f069209ac491856f07e6222451a82f7045208ac1378017182a16cc1f684c10996132433e89630e021cec244839718aa185c4c0854f0ca6172c2f984190d420dac1bb856912f1153e2fd85fd0c9a10f429b83770a9d0fb632a85fd07d916ce48481530fe22ab44f484c1153615dc244869487e706842d98249023e19121f2c153122e053427a83e50dde1bc44d286930df624245a781530fe22f8437243e582a613d420c84f10982053448b8b4f0fe21cbc1a4815504d6242449186e50ade0f941f982f7002e122462a86950c8e2ae449d43f3869209ac27a8419111206842d982431572156c32242d39856054c3f882d30eb61d443aa86f7134a1cbc1a483cb111208a41158a35155a27a434c841b06da0fca169cc2b02a61fc418081d109e213d4550841b05a61bbc4d286998992258c4848aad11d618be30b8980879727dc540897885a7054c278890909ea106c2608b4f0c661cbc1a482d3078f0bdc13780170df212242bb8c150d290c061e3886885a7053416983010ca50f1e6158153078e1d3c3ad87510f421bdc4d2872f069209cc1388279079631fc61581530fe218bc34c8bb112f118be44485b312122d3c319830113d22a6c32385770ab50c06318862d0c5e0c04373871a879730ac1e383cb0eb50f1e63f83c68e470f9c1f5890a878f30ac1e386f102a613d40a686ed0f421a4c56f89090dde269448b84f30fe21bec58886e588421c8c390871f0cf218b45dd46999246158420ec9c711110f1e6158c7f078d0f2e3388ade878f054c1a4827904e209cc397891709e61fc4319814d09e213d433f867908321b9439083010c621a6421083c707960f9c1f589431866107432987a7121625e2619c9790a8e149459fc7650cde11124a1c26b0b56248c2b085f30b96194c59987a48d3318c40a983490832015c20d8c330d32242431886530b96106c02b87f104f209c420c84c904e609ac4758895111216cc2f9854312f20dc459f89429867054c1a4827904d616ac61981530d331a643d64c338fe2194c2e585f30aa2242447589809573168455c448989421222615c13d181320745c5cb8b0ff92fde1878b2497e71ff4037888c97cb067c640445d8d062a6c392845c97c7035c33441ed916a07b25e7c5cf0e292f2e02580f4896f19143c58aeb096d2ec61bb8444971730543228643094216842db4b7d8c5a26b43d082b50ca617340e04b778c5e131432a47d38c5e13143e98654827b04f4548400f801e12844244b738b2e27025a8c90b0f31039624a8aed0f3a1d5c0a687990e560c3c3c987a10f3e1bdc4d68a0702aa039454fc6051565242e3b0872b188210f2345c06f1215114e06480bf0f2110fe062882681cb0ad407282b6829b132c0a642d3869213d41288a9e82ab05541a4809f09e904f609e80c505a6114a072cb4f087e17f407286530d16095433f4b4f881e103432b413d827a22e25a1c7ab0f52286638e87190a920e5450c411185de044417a4b0393fe229a20ec5d30e261dfc20e86829193251c5bc88c8925f0e1c298413d827a234a384c70914a504f64978a4281cb10c421a80e4822304f4088492f8e22031449784c91417183441d492f818a24bc3888a0b16052cf615780bf01922c3e0cd877496070b5c306883b10620c3c60f8843066220ca578c63102ca276c32a47cb8c8a1e2c32184a10b421f2a571c97713fe220a528c1b914a12b760dc816495a709341288c0705692a7e04f827a946b055413b8348937b064c4de4a23833e06ac3c6492f925e288606288288133026427a4a15837222ba505c0c5141620f2506ca5d12d9282e062882d018a2094062892f0e2211d42328829107620cc18784c9183e20c2503c03b007a0aea501c273033918d631a843c93d726042a48922928f09cc62346878ed226b418781b914ea26c40c0899b054a0a9c09985d101ca1a1c3458947000d278e322878b0c8612842d08b569393172c0d78540937b0dec29049b1935a1e845c5494b8356067c3a5488f861e0c2444749478cfe09e45be49438e0e0eb249fc9a5150524ce52a89329277045c17a49378c8a190c628855a926711641ca8918925f183c38842bf818a210a046c733011a) (q (ReplayFast.packedGroup 6 0xec42380970132222a04bc0bd012e1c5c37687a10c1a1d0204ccaff055d00ee325833f004207bc000813d1042025c0a98945121a1fd404c848d0926211c06082af00621e4412983db111609cc4e9876300750266325833f004207bc000813d1042025c0a98945121a1fd404c874f0eb61d443ca87a10dee19c44d2834904f209cc13882af111600c40cd8791029a2a2455680b31466001204cc64b067e00840f78001027a20840a98b1b09e1025e187803b8c1e22aa002c03b17ad000e17e8bfb055e00dc01880028003192c19f81ef027a00041878b250c960cfc0f780010612005c189830f000a0264307809681331254312874f0eb61d443d08671134a26ec5b08ba716122bb431b82fd055e00c45d58b5515d22a24222825101ce0fbc2c7866a800b0c3c16a82c5109a00143ad87510ce226ec588830f092a2bb417e886f061e226444987bf02a60c2418983110c96229c08188c71771001618782c50009025e18780058ca22312000c64b067e07bc09e80010c9a0b542f980e51649000624a862502a60c5c32389e905f210342658017012e0abc0188bab04a20264001803704a600041f6875b13a619c41388b450205000e4d08a011751000624a815309ea191c3128099006227a426284cb081a094c17b89d304e21a640008003000a1eec3d9819b01821baa04cc87503360262128c83f1106005464240978c960cfc0f78625062e0be400b864705aa025c01b4155849a0944609409782a6192c19f81ef05aa05542b48495012e1d443ca89a5174d025e1808625062e0be400b8647012e210a180c625062e0be400b8647060221d4417801501310c0624a815309ea1064325833f03de0b540aa85690c4a27a4265840d0c8e156c135827904e223b433c869906021c8421086f90abe155c4ba8a69120623aa37cc6250bee17e42e5858d0df2194a476c62507d60f9c5e9415582a6189424a89e90996103418b82f9058a21343df889302aa1d3c3ad87510f421bdc4dd865313a618dc2e5826b04f209c42c688a7020617c42af88a282ab229c323886f11261efc0aa88a3118f157c4e3415582a6189424a89e90996103418b82f9118e274c0aa82710205231e24a862502a613d44f484cb098a0bda42dc1ef0042193416288ab163213243e68af90f57275c526479582a61d3c3ad89ad0f421bdc33889d317960f923b1c6ed0de21d8c3498bca87cb09e413883e48ec71e844d688fb07ca17fc15382a50ca6198c5e7455b8ab6054c27a891706920bde37886930dde269437687a102a6094c17b464d83de04f43ff8bf70c9917ce2f987fc8c9b00840f7813d104216e432687fc8be70bf42f98bfa8c9b0abc446819b033e200450188188b730b1409e880310421ff407282fd05f220042dc80bc8c3f189437686ef0f4226ec32986370b9628921e7c61f111107be09e8021079e193418781ef103e054c4c68625092a0bf43ca88c7115107be187888903de22a23aac0150e4b03045cd464d8e4a193440f4725903e263431283170e470be434d461f8c3e211237cca2d0c6d0f3e09e8021079e207c365886902a609cc4c6849505fa277c57646cb86121a6e42284819112187c00b4103892a189433d869b0d321d3c3a889a513762c2431b81030b2a163c24089e48d331a0c39284950c4a245c27a869913ca10842c786a186e21a765a886368d3316543918ad08d1317cc3fe43cf827a008440f83cf0c9b2634323c62505fa0c5a1e7c86902a61fc432386ed0dde1bc437a87a1134a26ec35b8757169e245c484898d130e189424a86530c6e2c2427a85cb0af2163420c83eb0bea17bc1e7871b0b3a09ac2a1877d173a2f240f185d3036619a2323c8450e5e191c4c682f9002d191e444861f802a2c122f9c8010b73005444640218042216c41e454f910227fc4b64229802a2eba010c229185600842a785b3861e0fca2a7c3f3166a16cc1e582530a9d16ce03782d5055e00c43068c6c8a9f054c139834918fe0fb21f9c60f06b90fb637a875702a605342d943e5969e23ec1e385ff18dd0f2e43389e310490d764538bff10510086114802106060c3c18480bd05d70bc405d860f10de2bdc5ed425382a62c4413c869319410086615822918fe008204cc82f018203341ae4097910e0054025c0c1019a006a01bc825109600540608b5a8043054c010803714b2191c0aa40378de21bd43498757013203d2010c15300421eec2b487b30f7e0b1451380c1019a00da010c097017a054c1f983490c6227a426484cb081a012c3a7875b0ea226b43d08671134a194c07a80ef088a0944010835f0cfa1a24129827b12260f2a129c2b11612039a025c097017a054c1f983490c6227a4265840d0096074416a82eb04a6320a175c06f165e07bc0188ba88097054c27a8097017a0fcc1a4863113d2132c206860f00962134129c27b04a2093432989db02c9012e0a983f30c6227a4265840d02a60d24138867f0d3a13141e582a316ba035c0828253009603d434789ad0db61e845b8425387ca0bac0a98349079609ac26584c5081a09c43b1867f0cf61a74082825285d721d44ff890484a71c0415184c90996103431883ed02ce198c36886d50da61b7438c87a704a60bac475851303fa106c1cb853b0a8e2b8c2dc8a5d0c3e090c44343f38c6227a426586f50eae16ca04bc1530a9e) (ReplayFast.packedGroup 6 0x56456781270f5a1b640c0412b8c1e124c000860d0ad211cc311854310f60314414883f000213b442087b3106a20bc3de8489025515a600084ed10361ebc404880f1006206440688150a8e12241ca812b868a0d1c5438b8d04f204ac0ac455b90060ebe23982d7075d124e187860f0925154e0a48ba08a471c9442341258c1604921e3c30f0c4a18e44e0823b0f261e640a4814f04e226b43d087610d0619ec1e386530efe0dec0c985d30afe148a2a7c2a30c4a26b436d87a10faa0b9c3298acf08fe1c4a0cbc2fd032d05ee172817b038114fe06284c5904e0b5c59e44939442200a092c12513110a3602b81e8824b0494433419785f200dc05e4125824a25fc482893d0fda0b5c162881d114e210c06d82fd05f2221c05e81970095036e0dc830f0c4a000427680db150e0d1c5d981490d061c0c3a683e7051a1e4c52d863b092e27942bc857b0ca61eb43d486d90e3206044cd853f01be15241cb428d935a26c4146818087cf12442198aa681b7189437686ef135a1e844d889bb0302194c31d80df01b6173424b84910cc104964c4812510cd0f965ac8824824b183c4538843024a0f6e1f382ae824b0c3c4bf82bf108606e4482893d0fda18944bb83db0a16221c1f280bd02ca297c15180b50da226b424b84910dba0aac3768bfb0c4a296c092857c87cb03040cb83e5055d1236543834702562042244c30f0dda1bc44d6876913621adc0c08b2108a21a1a210c975185e2f32203c19717990fb60a7805315810f9e6178b6e87cb00c400d43db957625dc11cc50b04710afe15f881c875317dc2fc85a10bc10d7e1288986838706942b180eb0746070c13343498cd21734266871a8387070c5a643138b1a02645a6430185fa0f3a17bc711103d0946322849b18aa190a02ec473019210ec1d082510ae20172175cc7d0b2e1e643b0897285a7125c555425398fa165c0c8868c84a302fc500873e847b1524434422b8b2a2aaa114c6390f321d844b989788433125c38f41fb886208f20f7c08f04d217da0efc63512e5074e248863a834720940d18774833306944a541178a16151c59d4005800a06840cc81a30e85001642581a703361d2a000c00112de0004002810390c2035e0378bae8077053c33d4005800200144b74021822e0862002c001004200ec0c889690312063c0c38b2f114200145068970800b09cc002833f0c9604f4000881711f21f8449882fd188e08ec37686ef0b1a164c2cd89ad0f4226ec2a98acf15da25ac23e818117c61c6a01dc0010076153c4b8403b80022ebc19f864b027a000440b8005107a18944408021030e2cbc45088f90fc224c400a80bd05f20a8c05a81028043192c19f8001000a00844b88625007602f417c81d3119209cc06b41d38002074c5d740b58f2602d44d681b102c9074e00088810c960cfc0108971007602f417c813d102e001431288f90fc224c40bb819b165e228415180b502072bb431c84970922040c0a6c6ed135a1b6c2f48a4682070be447c87e112622dac5438bb312da27942c789c512d102d615182f90c4a1e4c3cf89ad0db61e8437b8a470faa2e5c52782e7159e194c5d980b50b0211fc58a403b867e192c0008005004225c4312803b04e6251c17e80d7833a1bbc4b489bb0c7216344b6855f175e02660cf852a8077000441e822911010016000830f1142183c4b7400180020014081803b03de02644c681530fe224244a08869108a2c140bb8a01058622a41698889029a1bb437881d30f421a4c245848d092603bc07a80d7003e001c33186ad0e2a18b432a86530982173c4c38b7d04560a8c00b41d382a612220a6c1530e5e089c1a440998002040c01d81ef000a263463f825302a61fc404c814d07da03d439789d30d1e1a4434982270f4226943a98b4f0fa62ab422284f509e20d7c37d86e51112261c47583711302308c4bc403b83a600ec16a8005079621aa0e9c1d303de040c00081df18fe054c2b4809903f603d41af8b330d21077e01d81d3058a0d720e9c1ef00760b14081800500021fd448689451156094405e81530f2a245c12981fb09261d8c4e981df03a603d4367816484a3001401d81ef02060b144558153121a1fd43ca8917128a000412981fb0926211c3b187550e5e274c113888a83f7094c0a9809907da03d44e9868f0d2226b43d089a507ca00942224027823e128401384070426091a0f7c33f0c9604f40028c091041040e184801700020014181810307522632081c30f0612192c05e8a8b05aa0b14455884d10520c0c178810d022e0bac0fd8191177103962d7855f0a6229e4124802f805e0e32002c625000200ec0728103000a0c5c3238722800b000401d80e50206001417e86ca800b0c4c188830f020622a44a082c3000a21a2081c153092a189416a82c502060c5c32389e905f2103426280bd006e026407a868f0d221a4c3d089a5177e1d4c3298ba7088a13d42bc851b07ce1672081c30f06220c4c4478899109a001417e80f390de039e41480c1002a2f6a002c153092a0e94576879f0f321bdc338872b17662ef458481df000a03ca072c64b067e04f440f803b0c660cfc32585b88133094c0ef83ed13a5025e17e872280772a2c000c64b067e00840f7800100760b54162885b061e22aa01dc64b067e0084000803b10d62e3c423403b8c960cfc01081ef0002))) (q (ReplayFast.packedGroup 6 0x32c2ad454f868a08ec37685950b1e153a2adc55b113600fa2c0c60f0af108e62a38238807f156c51e403d807e00f429d457f8ca619542e983cd0b0215fc2698a4f08621aa20bdc2a3135a1b6c3d08165149e194c12a858102f6174c358877e8b87165428e45b990d2280458245a9935a1e846038aa28b4f318c4054127824e2d8c2ff82b682f70a8c318817b02c90de61bc8444825b1e844d6812f025a293415b459d821e288a22ec4330d4907b613781ec80731514465401d80720072204c40908b907b617e81ec81270c64578401d81260072286c3650a19162e4f087ca8afb151c5284399807e0e622bdcc87182115e630c89808ad32d9c5b28b6c8ab7017440f805d0e2114fe5d988b115d9122602e898681f7125c2ca863681cb2c3c413405d8002039402e80fb075f0b54558844a85a7122441941258096210a02ec001024a01742ad897680bb0004092805d0c160a6e51c8840837f243c40d405d80020494072805d037e0a6c60b84710af90a6e2a2853f000228e450541bf8c1a039400081bf05aa24842b88aae837f183c072896105aa320c545829a80bb183400080e5024a0b4c0df805d064310c42a28cb285a715c416a8aae80bb14cc40682dd00b906fe3458814824b000407280fb1396049440c88fd0fca25ec0e882d50c16183c3068ab112ea228c4ae891d0006026a092c00101ca03ec09289cb10422c6416a860b0c1e2ac44c188ab124a300c49f8734824b03ec0df860f0249039e187862502aa1bb437789ad0f4226ec56d82bb0ca62f0424b80e682ab0c3c3128a61068e05541694125824a03940e882d50c16215449c87e9114a000c0e089a1110907062cb81c1029227020dfc0fb0c1e183409280e50ada00044e582d5156206fc190883300de1222190c54505d60c8414d8a6f030e06bc1334321934221fa0dfc89705d62684437412581ca00044e582d50c162ac440d880d05d62684400403b829200ea088c6af037d03ee072884300de012a072c0fb0002039451c882481f70004072812501ca000419080fb01d6056421d8111017a0c24318860b12ee183c4bf88a70a160a8c53a86d10d4e10c415fc60d12c1044651c86450c861e2c24d81110b5215ea07dc0e500020c8407d8bdf14ba0b5c40e40fb80020c8421d82bf02b2197407d41118b86161c17a80bb02210c8600080e50642192c21d83af0ad10c8600080e50af20c842beca391065104e07c81f708250c86000832101c90fce58e86b486430fcc2ad837114720c844ff88268643152c19088308af703e40fb80d28af3039400085699472210a2adc6430c8a1e2c2d0849b0b4d14fe2188cb2875f157c2d5860b117a14aa190c50b04e606441908a6a824b28e432186450f16169424d890681cb000409280e516320ebc410886b02b2249430788ab194a182c4c143af81ca21ac00081250c1a259416b83af0c1e182c558897b1156260c4928493837207d2246c3d715e50b4e0a7827a81f7109c238856b15620eec1e180fb00560fdc5f341978e621e7c4fd858b14b50396092800101ca290c0ac819714861ffc42987b710ae183c426860d10be026c30588648383037c1878625033a31f40aa82770f2619f44d686af15460aec15281c081370c3c3128c030e7a1cd439b86f713761e9c1a2834714b62bb456786531916026c2bc82d281cb182c0724451829227921f6c70f0f5a0eb42288ace825710c456440e784aa1c4a072c12b01d60004092815902560494073860f0abe183407282fd05f202f420383ed091a32944e38878891b271c43f43ed938e21ba072c55f0c1a124c2ad80e50fd2240448f88a501be271c4428273128e08ec1f686ed0b36164c4d68733057626540da8aaa8693037c02b8273128e08ec45b83ed0dda166c2c981b5135a1ccc555899481cb10ec1a4848d0abe015c652853f0dee251c1a2886f04d606a4072455b861e0c4445288991126225c2a48057138e14fc43780dd8d7a09cc53d80dc8a7f1c3c3cf8bf901e7163452d40dd8dee19c435e8bb31732037407840e78256183c079860d01cd143e2a781f0869320a43d98835105e036a073c0e712ea24744ae81df994a228a073c62508760a1407382fd05f202f4203850b03be245444b88e70f9e246c0dc80df08620aec36886d50dae1b643bb86a70e321c7458982a5054e294449983770691077e02b81df0a1d101e42084071109143e1b8805712be24b444f87dd11ea142c5a3870f0ece2c4c1d88973137a1484219843507d63082073c0e7123e123648a889711ce1f3c06d40e7892610c402b837101ce2b2445240e786e2094c02b84310c4a32941ca8899112621bc41b83ad01ce2b64382870f0e0e02f43d086f70eee143c645848c8927257c496889f0fba23d406d40f38c960c3c4478bb9114a225c17580f283bf0dc42188395075a1c1c4d2875f03bd07c602b86ed0e0a1e4c5d98b6b150e0ec45768bc103e112365d980dc891303045ec412b8c16049409580010c1a0e84249860f0ab60ebc2468a77091112362af82fd138e2002244c00109da206c3d7880f101a20540dc8549072a307c24686ed135a1da44cc853a8257182c092800102562ac416b81598cba29da095c12b05fa0be405e853f0d1104ae3078493000213b409582d710361ebc404880f100620642a38489068a0d1c5438279091a) (q (ReplayFast.packedGroup 6 0x22242d7843110d2248c0d48c23130227ac1ca852f06d61ca42204111800600fc4c686250126005c184886905f20c5c4b7892316f21bb437786f10f4226ec3498acf15da13042458a7d028e140a049c0dd0125039e31f80b78b36164c38d4093816e000c434808d131a248c4ab8093089e00fc4c382e100ae18944a087f112121a6c17e8273128e0c5c37686ef0de21e844dd86930d6e296c57688b50b1a0fc4248871f0e8a29f40a4803b09a6322c32b898104aa2fbc54c40938006263405b892312c621a417086251282242434d82fd04e6251c37686ef0f4226ec567865314b62bb445a84cd07e21c7c4a087f1007e024c01d85d10af102de05b80dd8006101a05bc003124600fc4c682e110d20c0434d82730126053c2f4800312ae10c44a089230fe200fc4c68845011a0c4402b8625121203040668aa71446202c24884970a86314c06e879f1169024e3f18868811b000c04680010c8d0236001897909da023400b80b70c8e0744001898d05f20c24312892312821fc4484803f06e227cc08888a901ce04cc0a4814f012608ec53085950b1e1bb44f287a1191605ea049c2f9061218940c6817b0f26286c07d8bc104f6199c126874909a6024a099c2a305f20c2431289c1068e16540a640e785f20dc44f980df0136035c0e08b6b01cd0446088844f00062634491803f06e20be44f981d1061225043f8813316d60d1c1a2814f0af20636312850b0a8a0bac13d8c8b13ba14e2099c6251282242401f86ed0dde1bc43d089bb0d262b3c07d8bc10cce1d245b384d28223000c4c68923007e0dc417c81d1061225043f8896301ae2dac1a38345029e1604312854505d60e5413d85d1049a156a06bcbd10ddd02de0018923131a023400b8869007e24243f8894112f202dc454864705f2152c184837101b60f1c4f985950b1e143a05bc2b10006191c001808d002e0c244bc898d007e248c02b854b05f213b431289410fe224241b889f303e21b6c3d080d70222113c05b8149029e1894567865309a61d1c3a487010cfe0e6c2e782530ccd02de17c8347189e1bbc2ae89bb0eee0b9c07d8bc1016e0aa44d14111807e000c491898d05f225042a583710fe224244f981f10f4210ec02b83090c4a03ac4b1847908622b3c32985670982134424584970222051c280841907621c3c38386f70ebe26ec5438a570a7d044617c8309068e313c37b83ec81af0dc44f980570a9618941148c8b159e16542c7871f0e8a00ec1a38c4f0dee0fb409984d2811b000c49180d7011a22a40e884ed131a25e41e7830f007e18944a087f105fa31f4327819d0f2605240a7826f0f42211403d867f159e194c3be8749022207042e983cd09a5044617586aa811b035c0018979011a186c16182b103a2000c4c68625124625044848963134222242cb8c7d0f261e643b487a10ec22b3c32984cd0b02142c2a28c8b115e326c2e6851d031a0dbc088408d80062634491808d0bd3186c4b1408d8c3226042a2850b05860e544d0888918fa1e4c3b485e90119035e00188690006248c4bc80d70c8f255c203c0cf1089094e1b78595075a2bf431c423984720f3a06bc54b131a0dc412983ce806f01744ac40038006017406b89588007000c32a8036811713244cb404d81be013201bc647000600fc01b80170c1e1a2430582f90116101c4bf408b8abe18344e380cf0115101e4538921194a0afa01bc647000600fc307866b05fa317c4da860b080e1a1c01b468b819e209a343cca50c1a1942335cc8d0c16157c30689c7019e022c412404d935a1ccc026408b811622144378879194a21fa045c62504e620a41878a610dda1e84567865310820c3c1398a610dda1e845a789ad140e1bc435b86ef137629d40c085cd01160a9c52280df07e211f448d88f50e2a15245d146478006191c32ac2d5143d191e3238003007e195402e8919129e21742f9855f146e0bf44e3887c8cab0c3c02e8b4a8c8f000c01f8647075e17ca133c05d10b9039632682811165000e001826701af033c42340038006323c133404d984a2a8a001c04d05f2005c06b82fd00060b5401b40d7809a0be400b8267007e035c30680e4899f00cc63b422b8c9a0a0404181d90575039617e865118be26d4652860b080d035e026826705fa2cbc029c0cf01860344072404d8c1a183c11582670d0e014c02680d710ad013601f804d01af00fc26786510caa035a267c30f18bd013643081530099014e234868905aa2b0c646404d8a16151433587b710a6217c42680df072a0c3c4e08a6f189e0d1c2ca858f037606f402680530dda1ccc2674689819e2092115c22b04ce1a1e30580cf108108ae01f862504ce183c306868711ce1f3c44b891b061e037c0c086d1135a1b4c4dd86ed0f4e18e45e08bb3150e08ac5674687807e19446528c5e8cd7103c206892d183a2262330c0cf107919562648bb68ca3033c41d464f85fa2dca326c30f01be30b2133c03f0c9a17cc02e856d01d6074448c895912a20b54305860f0c1a254c44e894d0a1615145378003035e099c0c381a10c9e21f2133c2d504cd193e2cb8ab48c9b00fc323c05d12322174307889d0c16254c31acca50c1a2532316c0df135a16a44e482ba8be701744aa4035806a0d9a2f4c64f0a6d156e6268652841309cc13c82088223044438a40e98a1603a453a403f807e) (ReplayFast.packedGroup 6 0xfc06c8845012e000c4c385610c4a25043f8890901d60cfc06e82df034a2c1404c80b50a5a163423d836b0c721e7c3cc86f70e5627ec0af40dd96a60aba06cc0370006261c2b0841d006e036412f886881b3035c30d80d881b70264511892f0f1903664a3803712c6025c37b8003130e15840cb40d7806e261c00183030612005c4228c5b160a02d62b0819f097e31ec34a404d806e255c000803712ae261c001842712f22634026844f01ae036445480b501b60f3c00b862f05460be401b8869130e222414780030ade00fc31289411212142c06e86ed0dde187c4d686db13760aac2488497172e317206ec2a305f200fc312803712821fc4530834716d6053c06e827b0f5a092c37082e481b700fc312803712821fc448482fd0c9e286c0ce826f0292053c01d87930f3e1e6434187a10dee1cac3bf865302be0f3424884330ba6142c4e7814d180902d601f8037115218944a087f11212280c1e7801705f202d406d80fb15da2f042a7849104e209e4228813281b3035c227803712ae25e430c8981108a0364072414d86f628fa072c869058616e206cc50b09da00dc31289410fe2242400183a31406151c1e7801705f2036437686ef0ed21d7c4dd82ab137a03ec5768bc109221c543808663072e2a9206cc2f90a8e142c01f8bb3150e0d145b580d90f262f0407240d980060e8c01b87f112821a0c38183970e9a0be431286db0ed21e840db853b159e17340d984d3041211fc17440d7806e0c3c30d88a8809b00dc4c684ed01b200dc01f88a9061e258c06f89410fe2035c0e8804d079e005c17c82a3148e30344d684d10dda0552026c03f01be0c3c01b89410fe20bf450d81c10f2626b42d4804d0a6a0aea06bc03711520c3c42288691406035c24040d9806e036443482c30b72211206cc0370c4a036418480170472160206cc03709da280c1e7801701af0be401b89630c4a24240a680d90dda1bbc37887a113761adc567865301f6296c5e084cd01ae1c4c28c851b1791036601b89630c4a25043f8890900060e8c01f8bb3150e2dac341867d07321d343bf80d901f62f0429f40d98f261e6439987a10e562b642bf80d90552198c1bd89fa829b00dc01f8963086218944a087f11212000c1d1814d17662a1c5b58683154e124424b871b17821734427414d8a16151c21886250dda1bbc37b87a113761ddc1558b13159e03ec5e084cd0cbd0396312803712821fc4484803f01f614fa041c0df01c900de041803703a20b5403780c3019e068c15740e589920632041c05d029a00de306803f0c1e0764041860b006d020e430885f109a13240d44037810600dc07286450c86168414f40e58106033c01f860f03b225b407288a712c225fc06f8281030105ee236817a81cb0c3c41440838c1a00fc01b826703b20394307805d129a2274264830f010609cc2f989ff10f9076601b8003007e03ac0ac8c1b0be5070e019844d06fe105a01bc60d006d022e00d819b110d00de01f80370386183c045897110d6259445580df09920c3c14082bb056e07642ff864c811700fc312865118be0c3c06f808b0cc107660ec8082838700dc01f80eb0006024c646417b8aca0e0c1e083bb0152034402f4037807e00dc312860f00ba253442e889d061e037c0bd80e5099208aa0bdc03f000603ac2f9809395620b540ac400382f6024c001800112ad06a618780df031b0a0455187ab1339000e001809306bd05ee20380938006024c0bd818d182e1124322418d991a05ee049805d029b20e406680c100de1e1a04dc58705e9024e30680930006026c01f40f3907620a4652884081cb01744a7409b813610ec60d860f06ba03942c5878b0c86191459c85a1093e03e40fb8b570032147c47f873f00ae037c139825881cb248404d8c1b0c1e0d744b6886712c2015c06f80e48137183c02e885d129a227448c8ca50c16254a049c5b30005023631184470a51000e001808d01e6024c44486470912158c4e340938006024c454808d0136113c0798647131a12242b1803f061e211404b89410fe224240d28c7b029a057c37789bb14b6163404c8b0482bf189418b8347068a05240a7826f0cfe1a0c3a480b709a628ba0a6c47b13e61a541b581118b5a14c2079c08d0006024c454886901e62224323803f131a025c4a087f11212036c2448c23130103ce0018923007e21a402b809311520c3c4c680970c4a25043f8890904e6251c37686ef0de21e844dd86b7159e194c07982a5054e291452d88b507e211f438a8ba30cc608f40c78713036a0782079c003012622a418789ad013629d4317409b8006024c454808d1246258c1cf81110c8e00fc4c68909061e025c0d287f10912026c2b189810c5a2a643c980f2822300fc4c689091152025c3f880eb067e21a416f8ca513020444596888882230c3c4a386ed0c5a150c1a440dd991609ea049c003011a024c491811101ba255a088c03f09120b0c0e1409381ba000c4c68093002e0be4184803f10d20234312892312821fc44848957062e261c422896f0222113c0a688890b5e1fcc0d480cd155214bc1c683ff07ea0a0c270815f0a090536312830905f20c5c5bc86ed0dde1bc436d87a113761a4c52d8aed116a0fc4248871f0e8a29f40a4803b09a607fc52682e48223000c01f88691246255c4c38057011a03ac4b184790222))))) (q (q (q (ReplayFast.packedGroup 6 0x22420abc3d507c2171a0aac54b17d1054e531819f03560da20a7c34102ad04c609481308293103c64885d4826f16b42fc413384420b92088c64b009103ee067895481eb270c036808e81cf139445f40bb84ca073a04bc7a311fe1684443401d829a211405d8001003a01244c6401d803a00040248096803b000400e814d131d0396202869481231304606401d803a024206ec4c30b4225b206cc759161616844bb401d803a000402489870c1202e2048c14d1089007600080490039012e53a8c0b1645008e315843101be0a8c15b8c0d032a1b44206836500450096500804a803b185400e898c80471b744d282e705ca11fc097858309aa2dd43a2401d81ba10c400e894112121fc445480230c560a8c55181950da226b436e89bb0dda0b9406c863b068e0d145b5824b0b06125c0a789e4804700944b78023002d009600e8153062e0d1c2ff89ae804721143f8890912821fcc00e80e515f213040128335076605ac1e780910bfe2a8c36889ad13761bb41a383450292008a048c091098213b43f8894101ce18ec24589b7130d039e06f801d00021e4c3cf89ad0dee0aec1a3834502920934341874d07ce1352012c2f105de316c083802481cb1fc44848941003a1cf439a86f713760d1c1a2814900460f3a012c7f30cb618442c482630d2a177c012808e8047008c06c81ec803b053400e8001131d02ee4c380b98c8a01de32184a118a9007603b801c80f312a456340778c2a0c0c21d86091152261c1828017126e094425b401d803a05344c6406b831206cc4e84069950630c40fd403b8a8e24ac0c88cb10ecd00960b584ab136d007600e8001003f01244c7401d803a005c1828001003d007600e814d1281007600e82fd02a9008e24b81b6803b00040af8001003a068c00fc0490c2a22a200ec01f003a0d0c0a9814f02920b841818001061600ec01280fb116a036406f867f00f619e43a486c10cea135457c873d0e6a19c436c86c9134a008c2cd8b6c804722d431c863f0bfe125c15c80230362082a01dc0e50cfe19f4341867b0e92135c072813305e20bbc08081fd00ee01a41528189036208bc36186c702fa1e6c536401f8606000400f80ba804708c4117802300d50096227830b02a6053c0a480010f261ccc57c876f0cfe1d2426a83c9079a00ea00fc303003a0d0c185807901be113c0008153029e052400f82f105de04040fe80250b36165c2c9803b01b227945498bb5174a1fc41d787b680770c2c0a787930f3e1e6439986710e5615a457c40258002007c0a78149004a036445a863f092e27940ce8948804b1e4c3cf89ad0e661b243b78231045e154c01d8023004a30140bc40798002054c0a7814901ca154c01d80e50d0619fc3a484d701ca007c17882ef035204040fe817700d201de05b80d902221e72034c02501b222d410c863e804b1e4c3cf80b90d92198c1188023045d007e0cb8910803b055400e807706961bbc4dd88b501b21bd43ab86f10d6e1a4c4d280250fae2f2c00f8495038a13d45848ba715b6165c05b86690e2a1bf41be8057074e2e6200fc01f004a055400e807706961bbc4dd88b501b21bc434989a50d8a0004073806880ef125c2cd8c0080d30b8418182ef03fa03d438d80690dd201e403b831e81eb2424307889280d31f5c38d80690e29039e1a586f10d261f5c376873300020c2c1868af901be1354560874900a219fa00fc001003e03d206ec61312c501a637e8677179601ac118822d0b2e062453e866306fa2e52012c155003a0d2c37789bb116a1bb4399802510ee26ec06c8303000202ec1868af901be135456c87450e920d8438f849701b9009618180010176007e00e834b0dde26ec06c86f50eae0004186801f092a1f0c06e84d8803f0c34185800102aa00741a586ef137622d406c89a50d8a1bc4376830301ca04cc17882ef020207f405c81a902ee007c600863b01ce166c2fe89a300d2110c012822c803f0c0c17781bd0352085400982f10d26122c00f8091011e041c09b883d1076137c422401d82aa0c0c0008273003a02ee17881a30176063430a88a900de21320d1c8ad0c1e263a0c6cbdb0c1e2d3207ac18d037900760aa824f04ee000418680f503461e643958ae90f3a1d5c3cc872b0f3e19c400e87d70f861a0c3a687c4834703640d181b78b3618fa073c0e5003a04cc34180d901cd00763ce830301ca04cc34182f10e9a040426b8111016e0c0c17781330f321cac3cf801d06f206da0dec9670c1a263a0dbc79306060bc408080b901ca19ec09981b7000d00763648671003903d61868155049e09dc00084950922125c0d187930f3e1ccc33886c9003e2be43eb8ca2803f0394341849709220c0c09982ef016e00760fe80ef01ea0074119801f14e606de0bb81a980922d320d1c277116a25240cb81ed033b18243f841978c1224220c6c6130c2a227a099c1331221057e02483ce82ab0f3c0a6c001009104ce30988f4822318a4248845c81f701243f840e58ff2184c3ee40dd937603644d2863b0c7e2b6c5d3862707de199a06cc62903a5035e51f850d0a42308428e40b581f2034a017c3ff005d0136565852a807f0e040884037802200243c74003856a0adc0de81bb14e5000601b8407006e255c4c3800304a20002001c037080e00dc0268003130e158420e804d006e26344ab803701ae) (q (ReplayFast.packedGroup 6 0xb1a0f5c00907b10756004832a835b00241e841a380120d9a055c00907b9023e00483de811700241e9408780120f12042c009015501f60048384808f002419d40458012023a021c0cd01820b4404582ae8083224401bc02d1051004e2658b6309e10046166835a801301140f58013002200241008009002600440d18013001200440f7807d010e02144f880430f2e1fcc01b804903521dd43c886430c8a169410c40378026002400881d50e7e01f4043808513e200743c481ef00861e5c3f98037008e01041c881f5077e012421781a90f2227fc0d68ae683eb08243f941d580260044004821b0e95010e0228013001200440d18013001200440ea80470fe6006c2bd873f00860104509878f03ea1d2a128cca50495068e0d1878483e30b443118251049507560098011001207c2022c0450fdd054e29981d4814b14cc052402982a600a2079c53301e5099e29983a8839b14cc0e642638a66123212fca630051071e0e3802884bb0e7401442598bba00a2129c5d7005109462998572849f1844014424d8c2e00a2125c60b005108f629985748477155401442398ab200a20e7c533039d08ce2a080288463176c014422d8a661782115c551005108a62ab8028834718343f9403783460fe41fe87f3008e010401b87d1077e08262b587ee806f1fbc3f9820901d601143dc8037142d086e3f981f583de329450b41a383461fba022c0130012004402281f184521e2400087fa83471fcc0f78087010a01f411487fb00021f1c02287b903ea27c410d802903461f4430687df194a07c210dc60b0fe507d63f98a170fe608a43fd80010a66068c3e887c707aa0214116842509d207d424687e683eb01143dc81ef03721fcc023804303ea08ac3ef821b0f6108b611487f30ff6000429981a30fa21f1c1eb80450f7207bc0dc825d0abe1f9c0fa860d0fbd068e1eb856b034508ae0f78013001200440db8775030e06443a1829314f100de3f981ef002600dc3068ca50fbd01163f9856d008a010416c89ee845318243f9421d85b22b0a10cc4a1096a0f8a105c59f0bdd08260098009002208063ba8013111907de02b89cc83e3032c3d841ef8f82183c3f941eb819e004c00480110ee9079600c821c83b320744338961150a229a0eac2690bc106fe1ad835505220cea0a8c11102d20f6419d81f082230d541ad829d067502ee16d81ec814b15bc14c835306b602940bf80bb03f1029609c80a5076a07ba049c2db08de188a014c8410052075203cc629091e18da014c02905a22602014c42112fe079445281bf130207ac42a80df12d6054444280eb03ee1fac049891f0052254c0ec811110ca0a144c280790322015c4c1859711e61acc461826b19320cea014c1bf130207ac4b580eb0126247c42a8151110a07941b882011306165c3048ae7030e2a0c39689a70a4a150c0148284840307ac14d896a80f301e432286430936168420a41eb930206fc0fb83030402261419687eb12fe07ac1f4420183ca2294041885483ff0abc1928a670136060a0fbc97f06aa1fac1a9828903d507c6144835283b3030c50081d883d70f6442041e58c1e26020ecc0d10f0107560ea80c51035075646e801d019e254a0a8ca27179900a60ea8a1d0051027e0a8805109ea027c0f541c583b224aa063c35b06a605bc19d406185b6018406380cb10ba07b448c81c512a2182c2af860f12a6287430480490c1a22744a7848d129a06e4264804d168616ac3e48958838b21743058953038a0b6c30589530c12256c0f689190c1a183c4a6889d142a1dac3b6875f0f4e0d6c0b8894f0f9225644ff864310fa163408b41c5853a0a244f8816102460214149887d04d62174304895b05b607b448c832b06aa227419d814111760714031cc5900c5071631881b90a1606442a587d911e224a42398465129e25340e984c9072a285415e81c504021dcc3b880e10ba21af438681e500aa19920f6c56b1455078662b87c882ab05540ecc597194d031e063895483a7132436a8a190dad01860658060818f031c421406185b6255451882990ada272c6398060838b2d7c32c406186a60d6c2de826900c103e61f1801903ee03e41b3844c838318c4366413d8a1606e409e41bd814e23820dbc05707e629a20d1c42304b9057e2a4828c827b181c36c82b8814f237c644813d119e15ac0af862311a6024c30782d50c161834024880711b2224446b83a10c12068c02f80a7010210a463441a381be132446f8c6511aa27f42188a550e6a26945598a5d11c5057e09e88cf08c6235c23a88070c1e224423688d508e223640af87270e662be4264860911c9057e2188ab315d231fc471415996822a0a09ecc6502b2057c088813c82bf05640af88db0746237c0d1855f17da188a0d1c8df02be236c2af83a30345057e307860d11ae06dc633415991a6056430688d682b3056446a81bd11b6183c0db415991be11a40af82c511be11a40af88910c1a235c16a8158837b237c30688d70c1e224446983af02b106de469880711222a0c39387331806182c46e41a9899210c457c8c490e69068e15685a6833b1b8c17f415990a2201c0ac860b119e329446e415f9586057a0cbc6270b1e18da0c6c9a513762bea0c4c4c908b105f62cb86a082f30cec628416b8002256c00e882282bf2144403860b0c1e18340ac88dd140a) (ReplayFast.packedGroup 6 0x344045409581de0254078438d832224ac54681f686f30b0c1c641b18cc60de40c582a503621a021ccc197170618dc2fd851d137a0ddc1be42f38686058c0b981ad008e0114107840305e6121425e4385816201120c9c19316190d9e143886c85ab165c31f4287953a21245488823003a23941668c9c838f071c1434243859a0d4c1aa816303e90286124824301420a0609c839882b725544ab80ad0c122354000895a828f058c0b9804481a706e402b81f702be23340c7826d04ea047a056c0ad0ad624642b6885d05a2092c069835306060184409860f0c6a2272073c1b9054607dc4f382b481a7034c45d80ad0abe25442b6885d0a86092c304895b052621f40c8826b0c1e039c44e40d3815a15ac48c856d10ba157c168824b15ce054408881870062051c149807d135605840694147828e031c6388813113a29f454781f6815b0b4416a828102b622ec0238111053a02b42fb415b85a2183430782810606018416a86230496056c42e82990bee2e7c052834b05d50a0616a82d10c1a2534311860f113a18244ad838511760c64030881301be056c42e829906b217dc523828105d5056e168860d129a183c44e860912b60c6403088130c46092c0dc8a9702b50b56168860d129a183c44e8623049618244ad85cb06ce0b5442e838511760c64030839b10250e1608883530f6a01f20adc38504f2056c40942d585a20b521b3c5cb05a218344a6860f113a188c304895b04960c0c0a980610b0a204c06f839b10ba0a642fc83671232112c1a5839512a20ba42858545008e14dc45d87730db2291a1b3c0610532204c306894d0c1e2274304895b01060d9a1cdc0df194a060448c86d70da609e438e87a7099211542fe86588733098402243678ade0d9a1c2c28f0c450026004835302e6011a13bc16d03a900ae1708239061609740a7827706520f0c1fb802a829f05cc0b1814e87030c3c4c9400f8c8a190c3c585a1001d082e129820a86ff05cc14e835684bf0aac1878b3682b7329448c4095812a056a094c25f0251035e12f80d6816f097c05b437d84be268a001c25f00050de612f850c86eb097c438436f84be0dd21b4c25f164d059e12f816686cb097c55b431584be0c520adc25f02b50c1612f88fa85f3097c5c2424784be279211bc25f0e3d089e12f871a8437097c341421384be19ea03dc25f00f5079612f8714839b097c33e419b84be244a08fc25f14e503d60b9808681cf0a8c18c8a10804f089c10d4015837a031419580c1019a00743c7819b004e039c062801d019a03043c78015100a066c00080f5023e2cbc40f411f8ffe18ac17c858d0336208c401811f039a1b444dd8638839b200c15183050ef6061207ac01d00de207a073c0c5003a039c4fc80f5003a031440f40f581ce033406080c5003a1e3c0cd8b2f01ea009e41080270c8903d600e8015100a200c3ff80011046047c07a8246823f18ac17c82a3060a07f41b240f5846e06140e6824e81cf031400e80cd01821e3c00a819b0002208c121824914f20834109811f03ca039c07a436585ca1b7c3698a75049d0cae400801d10e50b5614c835284bf097c4a0427784ba0c2c1dd425f8c1a24b412f8929086209dc4a2840d081e102c0248625165506ae0d5852c84bf033c41a41a585860aac1954029847609ec014838304be0f041dd81a50356032c65642c9854e192213bc9410c1a24f452e89410c1e2264496836505aa24d428582770ee21c741b48929081a102c22c80df05910da6206840b18710b564a0836506d224f4307836f126a15142a3891510b228c416a8609182e05ac05288d086df297449e4369927a25041b28a5d126a15142a3891513ea21621b3c2e10bf10d96125894086bf0a4432242c98196203a0a7c04500fa09642fb41298252053a093c129024d07de2a481f6844f0b24113417589da05d21aec4ed09750d2e2768476869313b4216434789da10ba1a2c4ed09cd0d0e27684b881bb141c06e43418a0a037219dc50301b90cae27f80dc8653142406e417382e603720b1c16301b90c7e26d80dc862f127406e431189360372187c49901b90c3627c80dc82e305c406e430b88be0372184c4fb01b90c0627b80dc85d713f406e42e988560372170c42701b90b7e27080dc858f138c06e42c589ba0372161c42501b90aae25180dc855312ac06e42a78952037214fc4a701b90a6e25680dc852b11ac06e4291894a0372147c47301b90a3623080dc850b11a406e416d82da037213dc46701b909e623880dc8393072400b42778816103c29b40dd81ba25ba081c50b052a326a06ec2770cc2253c00e80dd12d22364168827881bb19844a7801d11b20374440883d05a2289c060878315cd0376330894f003a2364081824b01ba0124168892b0ec21e6441e8a1b01ba0bec00b815112d900a6061802881bb25c413d883d096a128406e8642844f089c141c16100f909ee322897084f330bc5d742779172205a138c5d9008909be02382f0844f086c1a983290401086e164835506b60a7404342198e661da45e140c98012031c0b081ac8037032405f801a83cf079c11381e8837f087c2e04009801206fa0a8c00902a104460048110814b00240524179801205e201ac0090069031e00480c681eb002407a42098012133a100c0090b79072600481c883eb002420841ef8012))) (q (ReplayFast.packedGroup 6 0x248c4c380f70a8606e40d78021005501de18c82fb03c100ae4228b07131e031412689630c66087c4bc800111c2207c06f802b00ee005c18c82fb148e078436b816d06720cec38e89a912ad01de13782f5053a10a40b485f90242055c2c380e48057000447081010056005c083807d021a01dc0f58259042e172203bc10700fa05441ab82ed169a0ab40c2402b8c4a0a8c18c82fb148e0ccc1734021805225e42a58923130e03dc2a181b9108a008403b898c8043263c0d7802106060c6400b800111c20bc40898107079900864bc859709160084059801680431894245800111c20ac40a882cf103e008431b80830f26258c3d0825d073a194a010c339062e0aa4015869504a6085c01040b392f2000447082fb00ce1e4c4d68a4703de0ce40158963018a037c40f407584a61a52033c6250b2e18f2032c311054e1a52014c987005206e407b81dd0a8606bc0e8810f00ce03bc00b898f000223842a1821f016601944ab80750a5a0dac532881f02560a8203ac21f0b3901961c08065071606aa032c30f07aa09341cf80cf046601d412c85e50bc6051c1948341052a0b1403283848167087c2ce852a80cf03dc4c781b900ce26b40e48a4680cf03dc4c783190546043c0e78625005211ec1ea81b90a2a24240ed81d70a861b0c4e3832b05f6072452386d10da61b743d38a4f05ce081408080b300ce08d42c6859b0132079439d854d07460134187820880cf0004470806702da2112059c0f7131e073c31282a3063206e42a189c706560bec1738101149e0814087802908f6000447081db03ae06d4059823500ce0bac0a740b38c4a24242a1858d016e166c295869f0e26288c32c80b3025e0412033c067108a0c5c09041c98542037c17b410f81ee263c0e78625005206e42a189c70656043c00b82fb108a07240f787930c7e125435541ef8f422cc415041c98a860c4a087c10f144614ac296858d06d62f4c32340298a8606e40d78029130e16ec52081c88053261c07b898f0052255c0e785430b7607bc0d4881f013202fc29480350a5507be0dc82a0839f263452e8986805303dc4c781b9005200044708543130e16ec0e78695097e0b0c2fc807d029e14a41fd834106520b7c23c80990de5073e1eb820b05c20132014c543037206bc4c380290b760726294838904a605fe126839f0465058e00e82f6823b007440e4103859e30bc37940f78372093a077c9c70655034614c80a9124a034426482d903f61cd439c875f0e3203bc225897a81df22bc58080aa81a315b44c440af887602a422780eb069608744c440a985b202a445585711462188c410846d01be256402484c914aa1cf436c8a470392211a054c1ef108d023e2e5808b8bee0454038c349015e0204054803982fe073a002c2d109160edc002815b15ca04741a182f30c1e18340b18173028e0c2418680bd035a0d4c1258049060609845738b2d0c62100c0c381a1034e03dc1c88071047e09142c68039102a200c40c880d08620a8c08140398072022c01b403990be215c43184310071022e56e80e70da2275448d4005819e0b441db83e906a60c0c06180cb144e087c0688c93089203bc045808f0c46183c0b9800904be092c1408071141e02f45968245030e00142df80e70ad61cfa1f4c2d10186289c0d6816302ba022e068844901150ede1688a2717d6049207fc28f01fe018c06e83b70c45079e1518319149d04ce0dc854900ae18c4151831915ba039c36886d5030e1b743368af502be0cac0f3813287bb125431b4399863a0be40b3882a86eb152c1b889a50ebe1ddc1ba437980ae152c1b887f707621c1c4d2875f0eee0f721bac3dd08790ace149832a82c312bc563414380fe05840a1806281e31cf433886d901e103b62a384c901be06e415c818105661cf433886bd01da064c60282f881e306e415c818106360c741ba80f080f312544d2875f13762c2403c839882fb189424a819102f9096e1aa835b15de050412d804484ab032c44e41498b22166411b403d8a1600f458f853704aa2a6c2ea81490ef2131c11b434585c20de20e1c46d038504fe243813f06890f4600383d0870309ec1c043e7853619121f1c1970c6e165411343df8a5a14bc11585c487bb180421a85c301ad0f660b6835a87a30be418243cd80fa0d5a1e1c35506a6058c03e433982da0a7c1e1432b879a2224306887f07a2222c195833911122d240d4804887a3209c04bc6431852025a195c32b09e62222195c88707a2212c444832b104e0f4e0b68b9e87a3221c444832b05a2092c1e983d110de09dc41343d391120ce45a48623194a09e443c43d186722224114856b194a21e2195c33901d60cac1e6c68b10f9013e2a48395037210c421e87270e5a1ccc3b482190e1610dc29d80e107560eb428985110836013c1be4339887e2002148c29106710f262d5855f04c601321e3c5f70bf216140a943c5898203721aec001152103e661884548157142c2a28b288117023c055808b06ba03e2010c151059a00841cf82e10bde17dc1a68c50804308cc01081ca86770d0419d82e108f10f0e13d82e106510ed61ea82c30682051427543b385860e3a1d7c14f06810ea617085ee874f033c0ad43a18c8a190c57580d8813b027427842b38c0a0acc22a409d813a13ba1cec5cb04650d461008350873705c41ac40ef8186) (q (ReplayFast.packedGroup 6 0x5640038063002e01dc0348925163221ac4c8831900c203541254069810e00243068069049501de4be897b0632018403b808785f6002203bc3a50c1a2572034c59700920c6403b806115c2246a031c15905b604e4063829d008d001e065800502b20b6c125860d004e182402f806312fa24743f288fd10c625742a481b909920e540e981fb0e721c2c38c80550a7614f428985110ba201a415e80e301c2084c10d800706d20dcc0274069801218cc05e80b30c8a069c321406382b2009c125805f0c1a1824031885f10da01a442b406380be26e4004860d01fe092a013c159051e0b6c0b8862302860d6a002c609004e0a3c082811705b60874311822902860e6c181806100c6021c4518897109a001430680ab113d018e013828f020a045c16d8171043a188c0a1839b00c6182417480dd0652120c30684ea80c701fc0a08062828705c403e85ed0286037208bc6090269009e1258609022e05d405d8027115a228c44b884d043a11bc232805f113e01a6264806882eb045c30480a700020d9a09cc3550506031a09ac35d014d045e08280490c1e18344518897113e035412a41058c1202ec0f680a70596000445640ff83222a5443d40f7837606cc42640f3816a2472064c821003a256205fc55f0ada218a05ac95d03be2062055c191152900e601c81f880bb118c198405385b60d42021c3c706b1005601288668013005416880c30012223435f801505a2030c64080098012014c024805d002a0b44021860d0092192c07580c30012092c15980f70ad602ac1a9860f025604e40a98ae70bee03ec214804702ea005c060802d17aa1e12055c0430092192c00a82d104960acc07b856b06a617e42f88139085209c40a94043802a0b4406182d3002a010c573405d80ba056a021c05302b6012400481870086017602e80288087010c029815b06e2005416880090186092c05587650cde2a0464f848b017e148a021c01505a2183c306824b15ce2eb445189bf00850056029815b002a20b4029815b002a014c0ad801d098a1ff2050c1a91075010e5d5804310c5014e0298ae7029a3192015c8ab00562082018c83301e61ff2015c965194a2492010c37100ae1ad435d89a50ebe0dd43bb8697147e2e0c5e28497159a0df2004c609000b00ac0ac81c905622b9c0218005001205c4064835504b60d6c09a8181028a03fa002c02b020a0564061835f000a0822004c10500560564004833115ce00c401481a10c8a1e2c1f38311016900260158159020a2b9c0218187022e092c28580490c1a07240618515030a07c41598197001200840028017035a18c4151815b032a028440a80e710bd0656406891b08620652082c02b02b2030c13c8ae7006227640ac8ae70086061c125828502b60a3c13c81c90c1a045c0828815036e217a0e4c1af02b106d613c8330835f183c01b41ad850a08220acc14d014d045e0a680a70056045c13c83310c4615944bb41178c1a00ac0ac811712ba218c48e81850c1e206412888a2830b0a3c0b8818503e1045e0158bac820b056c0a681050056045c1f281598086090c097835b028e2b1413281f28143056c541872d134e25cc05580290b1a061c15980f701420f0a08bc02b01863204307815b00562eb457381870496152465288a30a160dc40ac402b85ae00ac168811711aa0b44082411785a2319204bc98700922624421827f00bb261c02e88e91086183c45383db12ee190c2c68097004a219c3f689050c1a092c4b080ed16f6045a002c005065506ae10f83de8013002419540a181420caa064c0c90655069e10f81fe834332a4195419793fe0caa0abc21f02ad060e10f8182831f2da4195418597ea0caa0c0c1ad0655053e10f8ad4826b28a4195406d80da0caa098c20d065504be145832a80e7087c039412d84920caa095c5a3065503ee0d3832a808706841954029930e25544c481270256262c01482d101f6261c02189770c4a1254012886715ae18dc3cc87611256092a021c043108504ae3048986824f261c3048127114e183c4c34127930e00a442182d1055e061c012886707b60f64021897715ae09ac55f824a824b269464f405180a22e4207dcc2f0249034e0dc805703ee034c0af88cd031e060413a826d0cc604c40e640259086009416688df018a207400e80fa807b0e54218849506e2151421e87270e5a1cac39987690e16269c3cc81fb14a60eac4b9819707d600f2089c20f0655043e120832a820b0054416410185f618ac15181b914ea1b4436a86dd137619b4172863d044a088c0f140f797d60caa03dc07b04f902ce05988c081130204044817481cb20743228bf106220a9c2db40c3944e0caa05fcb17065502de2d7832a81670e844bd40838f4226b4265831d060e04b4093813480370b3c617801a801706e4125800a80bf02b44aa402b82d6000435c402993160004053402186060d4a005c02912f2261c07b80210656152c4918543037206bc0e883cf005602fc40f82a10016263c00b863106320a8c00088e105260ac40758aa30da61e9c04182330b96196426084c905c2053c06e8357068209ec5778c4500be0efa041c3930166030c4ab402b81ee06e40ee8021079e0cac015878d049a020c4b140b38862037c4778aa28107005c4c7800111c2289c167881f01be23ca015c0cd1089008601489790a96) (ReplayFast.packedGroup 6 0x204c142824b0c46157c40c80330a16122c0aa8008806300e40138005005a1ffc3048815000e012400783a30876092c01888190abe183c4018263009a16342cf85b708f6010c1b58be50a59010e0dc8549086220243d78caf072a10c43b482190a7614f42b38a5b01c614442e884970f321c24123403189262c92016c00517e6009e0a680a7008602b4067802d0c1a003c018824b0a8a01241d18005107630ec2e58047004e20942b6860f0115009e1d18026808f0534053860d0496003c1d180050532009c41240438496001c0188049005a189400784950012165c10840318496183c0248007005a003c31283a3029a029c0028031017e188c306834b019e0e8c41d8829104a0e5406f8299011606242e58c94806318340078005016a00b400783a3000a157c311834b019e00c2016c00f029a029c002802d015a1834142824b0c1e188c2af8043016a02fa021c14d014e00b40568609001e0e8c30682850c46157c01982ab061e122c2a1821d0c1e092c01c8049000e002428586250b2e0714033884d16ae1edc42f87930f3215dc1ca80df0e661da43b08b1f08b2115c28e80f7099a10e41b74033889a00cc1c783d50586069409d8328805b001c007814d014e00b4311828d008600242cb860f049625cc3ae80370e660e34601885f10760a641ec4043829a029c016824b0c1e188c146843b0092003c1d180050c1200dc02180b50062098c0268151002e2b9c29381328087003c1d1814d014e010c41f83d310c5010e225882501820664573402d801e053405380050abe15b4114802d10c6183405a8277107d00b60078371045215b42a18007029a029c004860d0b2e25cc3ae87650e661c34021885f104a300c13b802c8087015c1c683ad006e0e5413b883a8073001c0a680a7010e0f0c05e802b808e05cc088400f80920534053800f066211b402f81b500ba001c002860f00561ff4050803680570534053824b0c1e00240da80070c4a0cc4236805f092a01740a880c1002e02940438621019a29240e28039185e1e12007c005001e00ac48e855f0c1a188c4da834a8057001c0a680a70c12249c4198151002e021c00480c10496286c3cc87611256215c066806f0e7d003e3068833001e247406080cd185e1cfa007c51510660534053816d001e02b4142829f0652113401983b2801f092c285814d014e20cc0a88017000e18244938625000a09dc1e1804106060a8c0ca4007829a029c3048007036a003c492860d106605b414d8c290786325c1da8412801f001c0da814d014e0014021821d0c4608a4007886b0c1a183c015400f829a029c0218623045208740078515000e06d400280e50c1e1834148805f15160c8442f81b7113d010e0a680a7000e0a1402f828d036a0014021860f009e00ac125404f829a029c003800f0c1e0014072824b006e00240c881b68087092c0a680a7000e010c02783e71049013e003814d014e0a1402f828d001e0a6419083d91075010e42383d310d5003e00381b5000a1824125800f0abe183c3068623050a0f24021400f809e25ea003c00f000e2974027c83f185203643214039800a206447e824b00ba183c4ae88a30992037c0788af8800f0534053803900be001c125800510422434307860d1156259406f84c901a22954078886a8073003c12580050c1a00e44bd855f0c1e188c23680438056112c43540398c1a003c1258005008600e402786230662183c2af80f2809f003c4f0804f17121922027c46d001e010c01c860d0496001424f844701b2183c30e852901e500e643180bf0c8216ac046400f801e013c01c814d014e02b402189e11049010e0a680a704960014304856d043a0a64307846d13c2058403880430112099a01cc14d014e092c285860d0072003c003886b12ca15b414c860f0152132445589250a8a023c60e404f8072003c0a680a7009e21ac0578b18809f10ec0a680a7000a092c027821d0c1e0294306834a809f003c1e54039800a00e2007c005001e00e65c58820801f18340a680a7049600240078007007202b40d785470a16013c0a880170c622b7418c82a30da2012c3e686a70ebe0d841cb84331676052437f404f8f6620bc41d80ed09922f7201cc43b074e20cc2368330801f00141d1824b0c1a003c06780278c1e00c2007c00903220534053824b015a06dc0d740078c12003c4c840058c1204d4002855f0c1202ec16d809300be092c307862307920a3c0248263009a167c003802700fa048c01c886b11562c6449287f5121a2e4c2a481b909920e5423d81fb0e721c2c38c80550a7a17442e6821b048e0da41b6804e80731824002855f01760b6c1258623051e098c049804d0b1a0124306805f01d6189424a86370f261e7439987a10eae1dbc43d84950c4a13241d28a3309e2027412b8128804f001416d855f0176182412582630c460a3c30780270692020403f816f00a6044419e40278c1200142af80bb05b6092c1318093009a167c2fb815306a5001e14c8071008617dc10080fd1495001630480050562001c16e856d050e000405380bb043a0a64013824b051e014c10082990072010c02c834907ae054c08a4027800e08741478299017615b416e80050562009c1ac80fd038e292c0454027800e08741478299017615b416e8005056209a4045824a800f30640028609004e)))) (q (q (ReplayFast.packedGroup 6 0x26a44b1401f818a005a001c0030012191c0018009130e009402480d100ce007c04482b300fa008c036805506ae02a4088804500120ab45a681150262043a02ac30300aa005c151862b00121fc45a6817700ba06e453a80e90da21b5404887770e320d8a05ec2cd002902461b8812480930acc024408980da151c02e407d80060224004898c8007000c02e406b931a00144c4401f804a007c00a404394022d32001c0030085007e1668049052e07d407980a906a9000e0448047004a008c0368005016a26342cb807d12561d743b386bd135a151c0c880b90166034403381b9157e01441de819304d6007c00b806b0cc6000a03ec02500fa0052001c2a3062a000a024c35300920d6a03ec2cd053200441a98049822203ca021c049130d007e06b835705e20444177801f00fa08540a740258086009402380d88087010c044c0230c661914321808f021a02f4038c09702b5010e02181210379010e0218a3b0196010a033c8a9000a229a021c0d1037a03b4434806d02b6008c03388a9092a038c13981910b2e010c17e8a710f3e1bdc3648c47045e0c0c0fe82ef002d019e0238088807702444b1402380de008c01d80710199008e06682cd004500ee01180cd01c207d416681008047013c066802301a200da011c0e5019a014c036815b01da21a44c68047103e034c4b180df0862261c033801701420a8c3158023027a0c0c06a803b06ad019e06b806705e103b6002802881cb013c072800901a222a2072c0e3019a00240ad898d00aa005c151862b01a621a403689630862037c09e805c80ab035c02a40e380120bda06ec2bb0c06002c5f440cd808e033406cc1290115033602381bd023a022a058c30b01e101be037864480db01b44bc4085868200642fa408182ce01ec0f4403196222acc0cd803106c901ee066807a80cf03f402983cc80ab01540338181008a04441ab401f803e034c09f407d84de03f4022407180a60d52036c00512ed019e071806680ab039402a406781fa0bc202cc019037d015608982ee803b00740ad403b803e03b403e4019803201540028957008e04a200cc13700e200144c68123026a0064058813310d225e405288a90372024c060803b00a62e1a00cc05505c2048c00c85610bee0a7403e808501e6051406e830b00b1006609180b1026a0014052801910d2151c4bc401980320c0c03382b30201019e0158123016204d4038808080330c0c1a6834f00ce035c07980d902460b040588135080201c4040812b0126006403682ad031d0206002848b0101019e16782c100aa001409180b105c204d419f858d00e2019c43480a70272010448480b5018225e40dc89b311ee24ac2e882750eba1d9c4d686bd056a0aec0c982a5023d04e6002898c810302044544137826e01540ad4137826604d42c6848b000a25e4491897306e22cfa084c005021104d602e8055049a0162099c093017d041616681048253001405a801d11c1048e20085850245041614c810180a60d6a079c0e101b20112058c56f05c227b204dc0f30bed016603380a500560cfc023805880cf019c09483e1042e31440bc8147064a0ba4078809b01b9019e16782c1067e0166200800501260164095869480b310042458071000a024c02086950b3e26344bc801712c6028405a806706320a8c02c4081931a005c080886880ff020403f80f506fd026e167800508f20c0418681290b0a31440bc809b069a04142fb83b9016104a62008123800a024c34a410992121fc44bc892310d20de405a40a181422632043c289010d017e02f8bf1000a1a542d881090c91048600e808a823708e41d4405b87820eec02d83468233015c5e38a7c806704840194117855200ca036c06d0065045608d8032822305a4019410d896600ca085c4b10065042625a8032820f04340194105823200ca07fc109006503f6083803281ef042c01940f58c960cf2079c64b045903c632584ea803f196c00f40ed858e007a072c335003d038e19b801e81c30cbc00f40d9865a007a06bc327003d0356118801e81a7184c00f40d18c2a007a04acb450129033e00e86a2819b0c6c56940ab800a02aa064c02503b1031e115820a818b00241e740c1800a16d201fc561007d02fe00285ba817b001462a40bb9246001449040b98fe200143f640b5903e001440e40b39212001448240af8012255a056c16703c502ae24a803301722632054c15d0065029e185831f01b9029616081d501ea0f0a050c2fb002d02764cf80051246152c4bc4093862e00ca047c4a10065023619c80328117013c0ad40898192238a043c2590be101de00285f90bea08f412c407180be2fc40028c5505921a52037c29b006501a600088e0802b00544344063819a00ca030c0c100650056002801480bf30a4019405d849e007a02cc6730f25015614f803280a705b4019404f819e00ca023c0c5006500ae01583c280870bf416a403d8dce089a01cc057159a034a019c845000a210a018c19d05f100b63af89a50eee2b3406b402786520d0403e82df08f1003e1948341063e11e2003c2c3026d00163048007014e00044248007014e182400280cf02d5001e168860d000a009c404800f0746001c40a802d006210ec1a586230abe08a401e8818806300140138a3c805b009c002802d0ffe001c0248625001e0e8c30480390062) (q (ReplayFast.packedGroup 6 0xa8c00c80d312c6037c06782b88033001c00f80370002005c01e8015009e255c0298add0dae1c74010801900950086170832906820c2c011400180560ab4000400d808e261c045898d001a207c0108017014200bc3c989ad004d00be315803d092a18f42c6804a804f001c00f8037054600540dc8add0572037c012c0d312c500860218001800e00f403a8001055e1a5408382f104de035c191834d0852026a006c061130e0224009803d00b2008400681a2800f092c0278957010a001c00fc0431701003601d80fb0041001e02e807300de011c0348027000e01cc4c3802707aa013c03d804d0126007c034802f004a014c007807f0bd6178c1ab817f07aa09940e5800d0089009e01a807d115200bc00b83190546207c034804f12ae01cc4c3824d05c2258c60684c101260eba003c073009e261c03d808d009a00c404382c3000e0fec0a38026805f01dc019806900e6014c4c3804f00f602340368059005d01de01980348097018403b403580e6261c170804b01021a52019c069103e0f841ea804f12ae22a4039805301260314083803304de060c051808306d60d0401a82a0804b00940344091859e0154229405180a2063201ac43101be130407c89fa805f013c018804d006a00bc08b80f7006501ce001804f12ae01cc042c16311c101ce02e80731319010e0218b4c80e701cc042881e80e722a4027895703520a82022c073008a03fc019403f805e04b2000c03f0001001e0038000811b02fc000408997560002042c1030001006e00d8000810706ac0004081818e000203ec23b000101ee1158000809b0134000407982f6000203bc0db000101d663d800080db169c00040658332000202cc0990001015e554800080ab30bc000405194fe0002025c4bf000101263ac80008087067c000403d8ac2000201dc387000100c62948000805b14bc00040218a62000200fc0ef0001004e05b800080230e0c000400b8aca0006027815b00420024000898d0007017c4c3400180420024001800111c200b4008849500061894009863b0f2626b448480430fe2011c40f88a90062002c00f403180221254001862500da18ec3cf87930f3a1d5c02180830f321cac58486710f4226b44dd8001154e2c44222860506f60c1401d831b0732062c08f4013802600b6160802101862d32009c0110006011c40f87f11212010c24a8001004201b445480130a96024402b8379083e1b4434886b50f4a052c566807b173a0202009c0110fe22424023881f1152010c24a806d0026002c00f86d1134a2efc28c8444803f00840018165003d004e021801100060004010806d0062004c3a7875b0ea226b4338802c8063010c00880030002008403687ad0f4a19c436c802d934a1ddc018401380da00b42ca858f0086000c00881a9092a18940008021002600f44d289bb0eee2c245598b5507c6181411b81e506fa1b9c37f81b105fe0e5c17182070382012c389403d8006004401086d10d222c4420487d506360bfc5bb803c80771ad436880030022008404f807b015900b6021801100da01e436886910022000c31283dd0f321cac0218001004201b45e9837b00610046010804f015e011c0108009002222a40018001037a02944c340118042031440f8003000206f40298021002e0c64151805500920064060801105c20d04053803a8023015401080490182006400880510006013c00081bd00a6003c20c802c8093005c0088003000206f4010806d0566016417080490bf21dcc11c86d915b901660018001037a014c01082b306ae00440e882b100a200b420c85f50bf2016411e8117012601d202cc04f0006003c1a08059028a03c2016c81f1246015c0368371013a07443f8890902120ec424b870f0e0e19c40164059800600040de802105660d0403b82df01e9015609380508023000c00081bd00a60084434812f002101460108009131a0684032864480930b842fa85f90b9615f411c4043804200240018001037a005600a8025859a010a010c021009200940934021800a191c03680250092015403e8059017603ac21d808506e202e405980050b2e0294029810500ce00540c8809d00ae149401087db0eba1d9c3b2805104da1ccc338870d0762282420c8089089e2be423c83c48113046444a4085817202cc2cb854512e61d743b380a5020a26b433886bd00ce00e400a4059804a01f40028059011a255a02cc02505c201f402a80050092000c03680a500a6019c0828015010a08e4126896301be01641d784c115f21cf439a86710db21d7c04480dd056d022619f831b063a025202cc025000a01243198059022e024c03a811a810b01b40c8802505c201f402485970c66000c4d98abf0b9609ac2fa8357010a00640ab814501620ca203ec00500d2000a02ac00505ed0126035806f004b00940248633009e00a2024c0970115009600286470092000c012862500da165c1ee87990ec224ac02a858100cd0156001806d009200942cb862507ba1e643b0872b008e02d43c9879d0eae02ac584879f0d7a26b40c8869d06f602e40598a9f00aa2e0c04f83d080ab01b42cb80030c4a0f743c98047016a1e743ab879f010619c40c8869d06f60ddc3cc817d017202cc0058517135a0ad415c831b1622102408f82030d0901260018001037a005405e80050085009602f806a8047) (ReplayFast.packedGroup 3 0xca2009c047000e002c0088549067e01040dc80b514de004c00a8005057d005602a8b4c802702e4059800305a2261c02789570156004c15689a500a22efa009c0070a921b4434886b50071002600381b9002e028456e83190da21b5407386dd0cda079c110815e800700040048089130e013c00982b30005004605e806100ca0aba005c0010175000e01f802c800300043198003000a002c55e846d00e209e2006c6450c86023c02440038006000602380010016003413c8abc801b0004002865d0052002c002801108da01e402d83d507ae042c0e14001808e261c003800d103e005400f80370372013c4ab8001002e))) (q (ReplayFast.packedGroup 2 0x1c001800100d6017c064860d130d000e0238011002618cc00080bb00ce02d40018015001e002200ac0070002001430680c8801f001c05a800101763294319804f005200140158963055a013c0008063001e04dc02b400f8002014c027806300da001400a802d0bce003c046401580a6013c1a2834108b6) (q (ReplayFast.packedGroup 1 0x7405a4001837a0004307801f0003011c01b8001001a01aa000c0070016013c0088633000200a405a8005194a0092000c0030002024402f801a8003) (ReplayFast.packedGroup 0 0x238001009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h59 h60 h64 h74 h90 h94 h122 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3941,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1028,(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z321 71),Z4010,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,Z2299,Z3388⟩,⟨⟨Z599,Z4093,Z599,Z599⟩,(R (R Z1525 u14 14) u26 26),Z2483,Z3645⟩,⟨⟨(R u65 Z843 65),(R Z4159 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1750,(R u37 Z2716 37),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1077,(R Z2034 u56 56),(R u123 Z3088 123)⟩,⟨⟨(R u71 Z362 71),Z4043,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1233,Z2365,Z3467⟩,⟨⟨(R Z702 u94 94),(R Z4110 u56 56),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1580,(R Z2565 u58 58),Z3689⟩,⟨(R u90 Z901 90),Z1817,Z2781,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3975 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1123 u94 94),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4059,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u90 Z1421 90),Z2382,Z3524⟩,⟨⟨(R u71 Z748 71),(R Z4126 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1609,(R Z2643 u113 113),Z3739⟩,⟨Z940,Z1868,Z2801,Z3906⟩⟩,⟨⟨⟨Z189,Z3992,Z189,Z189⟩,(R u71 Z1169 71),Z2255,Z3319⟩,⟨⟨Z509,(R Z4076 u60 60),Z509,Z509⟩,Z1447,Z2415,Z3596⟩,⟨⟨Z790,(R Z4143 u56 56),Z790,Z790⟩,(R u37 (R u1 Z1672 1) 37),Z2685,Z3778⟩,⟨(R Z991 u28 28),(R u101 Z1901 101),Z2858,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z330 71),(R Z4014 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1217,(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨⟨Z629,(R Z4097 u60 60),Z629,Z629⟩,Z1557,(R Z2487 u128 128),Z3654⟩,⟨⟨Z865,(R Z4163 u56 56),Z865,Z865⟩,Z1755,(R u101 Z2742 101),Z3841⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3963 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1090,Z2056,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z367 71),(R Z4047 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1253 57),Z2369,Z3481⟩,⟨⟨(R u7 Z713 7),Z4114,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1584,(R (R Z2588 u113 113) u122 122),Z3708⟩,⟨(R u90 Z908 90),Z1831,Z2788,Z3884⟩⟩,⟨⟨⟨Z141,(R Z3979 u14 14),Z141,Z141⟩,(R Z1128 u94 94),(R u74 Z2156 74),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4063,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1426,Z2388,Z3534⟩,⟨⟨Z764,Z4130,Z764,Z764⟩,(R (R Z1631 u28 28) u64 64),Z2657,Z3754⟩,⟨Z958,(R u37 Z1875 37),Z2805,Z3912⟩⟩,⟨⟨⟨Z259,(R Z3996 u60 60),Z259,Z259⟩,(R u71 Z1175 71),Z2261,Z3327⟩,⟨⟨Z545,Z4080,Z545,Z545⟩,Z1471,Z2432,Z3612⟩,⟨⟨Z798,Z4147,Z798,Z798⟩,(R u101 (R u65 Z1698 65) 101),Z2689,Z3784⟩,⟨(R Z995 u28 28),(R u37 Z1907 37),Z2898,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z334,Z4035,Z334,Z334⟩,Z1222,Z2335,Z3433⟩,⟨⟨(R Z647 u69 69),Z4101,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1562,(R u57 Z2499 57),Z3661⟩,⟨⟨Z877,Z4167,Z877,Z877⟩,Z1763,Z2760,Z3868⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3967 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1100,(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,Z1341,Z2373,Z3506⟩,⟨⟨(R u7 Z722 7),Z4118,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1590,(R Z2593 u122 122),Z3715⟩,⟨Z919,(R Z1844 u44 44),Z2793,Z3896⟩⟩,⟨⟨⟨Z158,Z3984,Z158,Z158⟩,(R u7 Z1139 7),Z2188,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4068,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u90 Z1433 90),Z2401,Z3574⟩,⟨⟨Z776,Z4134,Z776,Z776⟩,(R Z1653 u94 94),Z2674,Z3759⟩,⟨Z970,(R u101 Z1889 101),Z2824,Z3916⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4001,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1187,Z2266,Z3339⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4085,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2458 u44 44) u64 64),Z3616⟩,⟨⟨Z803,Z4151,Z803,Z803⟩,Z1726,Z2693,Z3791⟩,⟨Z1008,(R u37 Z1913 37),(R Z2907 u128 128),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3954,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1067,Z2011,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u7 Z341 7),Z4039,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1226,Z2356,Z3439⟩,⟨⟨Z687,Z4105,Z687,Z687⟩,Z1566,Z2553,Z3668⟩,⟨(R u90 Z892 90),Z1788,Z2772,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3971 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1106,(R u57 Z2080 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z410 u10 10),Z4055,(R Z410 u10 10),(R Z410 u10 10)⟩,(R (R Z1365 u28 28) u59 59),Z2378,Z3512⟩,⟨⟨(R u71 Z739 71),Z4122,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1600,(R Z2616 u59 59),Z3721⟩,⟨Z926,Z1864,Z2797,Z3900⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,(R u71 Z1161 71),(R (R Z2195 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z497,Z4072,Z497,Z497⟩,Z1438,Z2408,Z3579⟩,⟨⟨(R Z780 u14 14),Z4138,(R Z780 u14 14),(R Z780 u14 14)⟩,(R Z1657 u128 128),Z2679,Z3763⟩,⟨Z976,(R u101 Z1895 101),Z2836,Z3921⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4005,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1199,Z2273,Z3382⟩,⟨⟨(R u74 Z587 74),Z4089,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1504,Z2474,Z3620⟩,⟨⟨(R u1 Z814 1),(R Z4155 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1730,(R u37 Z2703 37),Z3820⟩,⟨Z1021,(R u101 Z1934 101),(R Z2911 u128 128),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3943,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1030,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z322 71),Z4011,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1212,(R u101 Z2304 101),Z3390⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4094,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1553,(R Z2484 u128 128),Z3651⟩,⟨⟨(R u65 Z849 65),Z4160,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1752,(R u37 Z2719 37),Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3959,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1080,Z2049,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4044,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1248 57),Z2366,Z3469⟩,⟨⟨Z705,(R Z4111 u60 60),Z705,Z705⟩,Z1581,(R Z2566 u58 58),Z3690⟩,⟨(R u90 Z904 90),Z1818,Z2783,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3976 u14 14) u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1124 u94 94),(R (R Z2142 u10 10) u58 58),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4060,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u90 Z1422 90),Z2383,Z3527⟩,⟨⟨(R u71 Z749 71),(R Z4127 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1614,Z2647,Z3750⟩,⟨Z945,Z1869,Z2802,Z3907⟩⟩,⟨⟨⟨Z190,Z3993,Z190,Z190⟩,(R u71 Z1171 71),Z2257,Z3321⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,Z1449,Z2418,Z3599⟩,⟨⟨Z794,(R Z4144 u60 60),Z794,Z794⟩,(R u37 (R u1 Z1677 1) 37),Z2686,Z3780⟩,⟨(R Z992 u28 28),(R u101 (R Z1904 u69 69) 101),Z2888,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1971 7) 37),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z331 71),Z4015,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1219,Z2329,Z3427⟩,⟨⟨Z631,(R Z4098 u60 60),Z631,Z631⟩,Z1558,(R u57 Z2490 57),Z3656⟩,⟨⟨Z868,(R Z4164 u56 56),Z868,Z868⟩,Z1758,(R (R Z2748 u113 113) u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3964 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1091,Z2057,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z368 71),Z4048,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1254 57),Z2370,Z3488⟩,⟨⟨(R u7 Z714 7),Z4115,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1585,(R (R Z2589 u113 113) u122 122),Z3710⟩,⟨(R u90 Z910 90),(R Z1839 u44 44),Z2790,Z3885⟩⟩,⟨⟨⟨Z155,Z3980,Z155,Z155⟩,(R u7 Z1132 7),(R u74 Z2158 74),Z3211⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4064,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1430,Z2392,Z3545⟩,⟨⟨Z765,Z4131,Z765,Z765⟩,(R (R Z1632 u28 28) u64 64),Z2663,Z3756⟩,⟨Z964,(R u37 Z1876 37),Z2806,Z3913⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3997,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1182,Z2262,Z3328⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,Z1473,Z2434,Z3613⟩,⟨⟨Z799,Z4148,Z799,Z799⟩,Z1712,Z2690,Z3786⟩,⟨(R Z996 u28 28),(R u37 Z1908 37),Z2901,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,(R u101 (R u71 Z1997 71) 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u7 Z335 7),Z4036,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1223,Z2340,Z3434⟩,⟨⟨Z682,Z4102,Z682,Z682⟩,Z1563,(R u57 Z2503 57),Z3663⟩,⟨Z880,Z1765,Z2762,Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3968 u14 14),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1101,(R u57 Z2070 57),Z3158⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,Z1353,Z2374,Z3508⟩,⟨⟨(R u7 Z723 7),Z4119,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1591,Z2594,Z3716⟩,⟨Z921,Z1859,Z2794,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z159,Z3985,Z159,Z159⟩,(R u7 Z1145 7),(R (R Z2191 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u74 Z488 74),Z4069,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u90 Z1434 90),Z2404,Z3575⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,(R (R Z1654 u94 94) u128 128),Z2675,Z3760⟩,⟨Z971,(R u101 Z1890 101),(R Z2829 u56 56),Z3918⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4002,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1193,Z2268,Z3341⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4086,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2460 u44 44) u64 64),Z3617⟩,⟨⟨Z804,Z4152,Z804,Z804⟩,Z1727,Z2696,Z3792⟩,⟨Z1017,Z1931,Z2908,(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1072 u69 69),Z2022,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u7 Z342 7),Z4040,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1227,Z2358,Z3443⟩,⟨⟨(R u74 Z689 74),Z4106,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1571,Z2560,Z3670⟩,⟨(R u90 Z895 90),Z1791,Z2773,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3972 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1109,Z2117,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4056,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1366 u28 28) u59 59),Z2379,Z3514⟩,⟨⟨(R u71 Z740 71),Z4123,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1604,(R Z2618 u59 59),Z3722⟩,⟨Z932,Z1865,Z2798,Z3901⟩⟩,⟨⟨⟨Z186,Z3989,Z186,Z186⟩,(R u71 Z1163 71),(R u123 Z2202 123),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,Z1439,Z2409,Z3589⟩,⟨⟨(R Z782 u14 14),Z4139,(R Z782 u14 14),(R Z782 u14 14)⟩,(R (R Z1658 u94 94) u128 128),Z2680,Z3764⟩,⟨Z977,(R u101 Z1896 101),Z2837,Z3922⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4007,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1205 u56 56),Z2276,Z3384⟩,⟨⟨Z589,Z4090,Z589,Z589⟩,Z1509,Z2476,Z3632⟩,⟨⟨(R u1 Z823 1),Z4156,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1732,(R u37 Z2706 37),Z3823⟩,⟨Z1022,(R u101 Z1936 101),(R u57 Z2923 57),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3944,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1032,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z327 71),Z4012,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1213,(R u101 Z2311 101),Z3401⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z4095 u56 56),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1554,(R Z2485 u128 128),Z3652⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4161,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1753,(R u101 Z2729 101),Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3960 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1083,Z2051,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z365 71),Z4045,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1250 57),Z2367,Z3477⟩,⟨⟨(R u7 Z707 7),Z4112,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1582,(R Z2567 u58 58),Z3696⟩,⟨(R u90 Z905 90),Z1819,Z2784,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3977 u14 14) u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1126 u94 94),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4061 u56 56),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u90 Z1424 90),Z2385,Z3528⟩,⟨⟨(R u71 Z751 71),Z4128,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1628 u28 28) u64 64),Z2650,Z3752⟩,⟨Z947,Z1870,Z2803,Z3908⟩⟩,⟨⟨⟨Z191,Z3994,Z191,Z191⟩,(R u71 Z1172 71),Z2259,Z3322⟩,⟨⟨Z515,Z4078,Z515,Z515⟩,Z1469,Z2424,Z3602⟩,⟨⟨Z796,Z4145,Z796,Z796⟩,(R u37 (R u1 Z1678 1) 37),Z2687,Z3782⟩,⟨Z993,Z1905,Z2889,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1050,(R u37 (R u7 Z1973 7) 37),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z332 71),Z4016,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1220,Z2330,Z3430⟩,⟨⟨Z635,Z4099,Z635,Z635⟩,Z1559,(R u57 Z2493 57),Z3658⟩,⟨⟨Z871,(R Z4165 u60 60),Z871,Z871⟩,Z1760,Z2753,Z3861⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3965 u14 14),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1097,Z2059,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z369 71),Z4049,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u90 (R u74 Z1328 74) 90),Z2371,Z3500⟩,⟨⟨(R u7 Z716 7),Z4116,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1588,(R (R Z2591 u113 113) u122 122),Z3712⟩,⟨Z913,(R Z1842 u44 44),Z2791,Z3886⟩⟩,⟨⟨⟨Z156,Z3982,Z156,Z156⟩,(R u7 Z1135 7),(R (R Z2164 u105 105) u122 122),Z3225⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4066,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u90 Z1431 90),Z2394,Z3550⟩,⟨⟨Z768,Z4132,Z768,Z768⟩,Z1637,(R (R Z2668 u56 56) u60 60),Z3757⟩,⟨Z968,(R u37 Z1885 37),Z2817,Z3914⟩⟩,⟨⟨⟨Z287,Z3998,Z287,Z287⟩,Z1183,Z2263,Z3335⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4083,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1487,Z2435,Z3614⟩,⟨⟨Z800,(R Z4149 u56 56),Z800,Z800⟩,Z1723,Z2691,Z3787⟩,⟨Z997,(R u37 Z1910 37),Z2904,(R Z3931 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1060,(R u101 (R u71 Z1999 71) 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u7 Z339 7),Z4037,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1224,Z2341,Z3436⟩,⟨⟨(R u74 Z683 74),Z4103,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1564,Z2541,Z3665⟩,⟨(R Z889 u26 26),Z1773,Z2770,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3969 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1102,(R u57 Z2074 57),Z3178⟩,⟨⟨(R u1 Z398 1),Z4053,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1363 u28 28) u59 59),Z2375,Z3509⟩,⟨⟨Z728,Z4120,Z728,Z728⟩,Z1594,Z2613,Z3718⟩,⟨Z922,Z1862,Z2795,(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z160,Z3986,Z160,Z160⟩,(R u7 Z1148 7),(R (R Z2193 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,(R u90 Z1435 90),Z2406,Z3577⟩,⟨⟨Z778,(R Z4136 u56 56),Z778,Z778⟩,(R (R Z1655 u94 94) u128 128),Z2676,Z3761⟩,⟨Z973,(R u101 Z1891 101),(R Z2830 u56 56),Z3919⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4003,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1194,Z2269,Z3372⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4087,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2461 u44 44) u64 64),Z3618⟩,⟨⟨Z806,Z4153,Z806,Z806⟩,Z1728,Z2697,Z3795⟩,⟨Z1018,(R u101 Z1932 101),(R Z2909 u128 128),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3956 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1075 u69 69),Z2026,(R u123 Z3086 123)⟩,⟨⟨(R u7 Z343 7),Z4041,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1228,Z2359,Z3446⟩,⟨⟨(R u74 Z691 74),Z4108,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1572,(R Z2562 u58 58),Z3672⟩,⟨Z897,Z1799,(R Z2776 u56 56),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3973 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1115,(R (R Z2138 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨(R u74 Z467 74),Z4057,(R u74 Z467 74),(R u74 Z467 74)⟩,(R Z1367 u59 59),Z2380,Z3515⟩,⟨⟨(R u71 Z745 71),(R Z4124 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1605,(R Z2619 u59 59),Z3724⟩,⟨Z935,Z1866,Z2799,Z3902⟩⟩,⟨⟨⟨Z187,Z3990,Z187,Z187⟩,(R u71 Z1165 71),(R Z2218 u105 105),Z3317⟩,⟨⟨Z500,Z4074,Z500,Z500⟩,Z1440,Z2412,Z3591⟩,⟨⟨Z787,Z4141,Z787,Z787⟩,Z1659,Z2681,Z3775⟩,⟨Z980,(R u101 Z1898 101),Z2839,Z3923⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4008,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1206 u56 56),(R u37 Z2278 37),Z3385⟩,⟨⟨Z590,Z4091,Z590,Z590⟩,Z1515,Z2479,Z3635⟩,⟨⟨Z833,Z4157,Z833,Z833⟩,Z1735,(R u37 Z2710 37),Z3824⟩,⟨Z1023,(R u101 Z1937 101),(R u57 Z2924 57),(R Z3939 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z328 71),(R Z4013 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1215,(R u101 Z2317 101),Z3424⟩,⟨⟨Z628,(R Z4096 u56 56),Z628,Z628⟩,Z1556,(R Z2486 u128 128),Z3653⟩,⟨⟨Z864,(R (R Z4162 u56 56) u60 60),Z864,Z864⟩,Z1754,(R u101 Z2736 101),Z3837⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3961 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1087,Z2054,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z366 71),(R Z4046 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1251 57),Z2368,Z3479⟩,⟨⟨(R u7 Z710 7),Z4113,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1583,Z2586,Z3707⟩,⟨(R u90 Z907 90),Z1830,Z2786,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3978 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1127 u94 94),Z2154,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u74 Z479 74),(R Z4062 u60 60),(R u74 Z479 74),(R u74 Z479 74)⟩,Z1425,Z2386,Z3531⟩,⟨⟨Z758,Z4129,Z758,Z758⟩,(R (R Z1629 u28 28) u64 64),Z2651,Z3753⟩,⟨Z950,(R u37 Z1874 37),Z2804,Z3910⟩⟩,⟨⟨⟨Z247,(R Z3995 u56 56),Z247,Z247⟩,(R u71 Z1174 71),Z2260,Z3324⟩,⟨⟨Z519,Z4079,Z519,Z519⟩,Z1470,Z2430,Z3604⟩,⟨⟨Z797,Z4146,Z797,Z797⟩,(R u101 (R u65 Z1692 65) 101),Z2688,Z3783⟩,⟨(R Z994 u28 28),(R u37 Z1906 37),Z2897,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4034,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1221,Z2332,Z3432⟩,⟨⟨Z644,Z4100,Z644,Z644⟩,Z1560,(R u57 Z2497 57),Z3660⟩,⟨⟨Z876,(R Z4166 u60 60),Z876,Z876⟩,Z1761,Z2758,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3966 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1098,Z2061,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z370 71),Z4050,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2372,Z3501⟩,⟨⟨(R u7 Z720 7),Z4117,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1589,(R (R Z2592 u113 113) u122 122),Z3713⟩,⟨Z917,(R Z1843 u44 44),Z2792,Z3895⟩⟩,⟨⟨⟨Z157,Z3983,Z157,Z157⟩,(R u7 Z1137 7),Z2170,Z3231⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4067,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u90 Z1432 90),Z2395,Z3572⟩,⟨⟨Z775,Z4133,Z775,Z775⟩,Z1638,(R (R Z2673 u56 56) u60 60),Z3758⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),Z2821,Z3915⟩⟩,⟨⟨⟨Z293,Z4000,Z293,Z293⟩,Z1184,Z2265,Z3337⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4084,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2456 u44 44) u64 64),Z3615⟩,⟨⟨Z801,(R Z4150 u60 60),Z801,Z801⟩,Z1724,Z2692,Z3789⟩,⟨Z1001,(R u37 Z1911 37),(R Z2906 u128 128),(R Z3932 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,(R u101 (R u71 Z2000 71) 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z340 7),Z4038,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1225,Z2346,Z3437⟩,⟨⟨(R u74 Z685 74),Z4104,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1565,Z2544,Z3666⟩,⟨Z891,Z1787,Z2771,Z3875⟩⟩,⟨⟨⟨Z88,(R Z3970 u14 14),Z88,Z88⟩,Z1105,(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z401 1),Z4054,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1364 u28 28) u59 59),Z2377,Z3510⟩,⟨⟨(R u71 Z733 71),Z4121,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1595,(R Z2615 u59 59),Z3719⟩,⟨Z924,Z1863,Z2796,Z3899⟩⟩,⟨⟨⟨Z161,Z3987,Z161,Z161⟩,(R u7 Z1149 7),(R (R Z2194 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,(R u90 Z1436 90),Z2407,Z3578⟩,⟨⟨(R Z779 u14 14),(R Z4137 u60 60),(R Z779 u14 14),(R Z779 u14 14)⟩,(R (R Z1656 u94 94) u128 128),Z2678,Z3762⟩,⟨Z974,(R u101 Z1892 101),Z2833,Z3920⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4004,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1196,Z2271,Z3380⟩,⟨⟨(R u74 Z583 74),Z4088,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1502,Z2472,Z3619⟩,⟨⟨Z811,(R Z4154 u56 56),Z811,Z811⟩,Z1729,Z2700,Z3816⟩,⟨Z1020,(R u101 Z1933 101),(R Z2910 u128 128),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3957 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,Z2029,(R u123 Z3087 123)⟩,⟨⟨(R u7 Z344 7),Z4042,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1229,Z2361,Z3449⟩,⟨⟨(R u74 Z696 74),Z4109,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1579,(R Z2563 u58 58),Z3675⟩,⟨(R u90 Z899 90),Z1813,Z2780,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3974 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1121,(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4058,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R Z1388 u89 89),Z2381,Z3519⟩,⟨⟨(R u71 Z746 71),(R Z4125 u56 56),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1606,(R Z2620 u59 59),Z3733⟩,⟨Z938,Z1867,Z2800,Z3905⟩⟩,⟨⟨⟨Z188,Z3991,Z188,Z188⟩,(R u71 Z1167 71),Z2254,Z3318⟩,⟨⟨Z503,(R Z4075 u56 56),Z503,Z503⟩,Z1445,Z2414,Z3593⟩,⟨⟨Z788,Z4142,Z788,Z788⟩,(R u37 (R u1 Z1666 1) 37),Z2684,Z3776⟩,⟨Z982,(R u101 Z1899 101),Z2855,Z3924⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4009,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,(R u37 Z2291 37),Z3386⟩,⟨⟨Z597,Z4092,Z597,Z597⟩,(R (R Z1521 u14 14) u26 26),(R Z2482 u128 128),Z3644⟩,⟨⟨(R u65 Z840 65),(R Z4158 u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1749,(R u37 Z2712 37),Z3825⟩,⟨Z1025,(R u101 Z1938 101),(R u57 Z2925 57),Z3940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
