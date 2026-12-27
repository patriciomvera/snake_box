import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2465584 : Store4 := (node (node (node (node (node (lf 141841429446662) (lf 11585104751532957909018) (lf 1603340847750594596) (lf 3178841)) (node (lf 1252030385236402182) (lf 55530505183301) (lf 139104396091621) (lf 12885426183)) (node (lf 2751766563) (lf 647239) (lf 16980599003) (lf 13087637548)) (node (lf 4228243499) (lf 1810525) (lf 3178789) (lf 16107044931))) (node (node (lf 73735) (lf 138551351550138) (lf 16040911047) (lf 3424615)) (node (lf 119857371898002) (lf 8486466157489704943750) (lf 69826572574767) (lf 15301927012)) (node (lf 30239724216359) (lf 101553310987325458780586000) (lf 139105000063164) (lf 12214460470)) (node (lf 62126769446959) (lf 1135028616763703500) (lf 3309873) (lf 15033172047))) (node (node (lf 3020038157) (lf 69823216705567) (lf 1080990369708572840) (lf 3539313)) (node (lf 14966595743) (lf 1695949) (lf 13577312605488510795824) (lf 13423018056)) (node (lf 1333091880732508168) (lf 8043744303020015894674) (lf 140204511576254) (lf 14228602938)) (node (lf 8855301943827497287824) (lf 8265145767599913156766) (lf 3277119) (lf 16913170556))) (node (node (lf 2214731785) (lf 175926223028272) (lf 59930565189677) (lf 3383707)) (node (lf 123705863905425) (lf 5167947789) (lf 2056419) (lf 13087604776)) (node (lf 1053944579064430763) (lf 12617996333166656798742) (lf 3227913) (lf 126456722931776)) (node (lf 1396146124410372118) (lf 1859683) (lf 3457353) (lf 139653278580836)))) (node (node (node (lf 1597573) (lf 105015911276699) (lf 15906676963) (lf 3408225)) (node (lf 118208171548823) (lf 125908377215173) (lf 132507057627309) (lf 1597575)) (node (lf 55528357437477) (lf 1695943) (lf 17114816699) (lf 117659287601196)) (node (lf 16040468655) (lf 68725987057741) (lf 3375401) (lf 17046683715))) (node (node (lf 1122439) (lf 35738356244527) (lf 1974503) (lf 3309933)) (node (lf 761889) (lf 44535120453641) (lf 110621361578709332567638062) (lf 16107233392)) (node (lf 56628540203047) (lf 123709085524113) (lf 2089087) (lf 123157516910646)) (node (lf 62126769446957) (lf 53332690034719) (lf 3473717) (lf 15436734566))) (node (node (lf 112159850864772) (lf 96114251522628260181950494) (lf 7315742763) (lf 3252619)) (node (lf 14966579351) (lf 1794255) (lf 16175194349) (lf 14362542166)) (node (lf 32438613270563) (lf 14295908548) (lf 3195139) (lf 131953878499386)) (node (lf 483379) (lf 12986944728738600517712) (lf 3440961) (lf 126458199326806))) (node (node (lf 9731940489) (lf 12953575613) (lf 68727060930637) (lf 3506559)) (node (lf 6644080675) (lf 100344827939109294114897932) (lf 1728691) (lf 14228455464)) (node (lf 11068532859376786243596) (lf 118211594469526) (lf 3244303) (lf 13422362691)) (node (lf 12819292311) (lf 7181492323) (lf 3244363) (lf 138554572243056)))) (node (node (node (lf 1597587) (lf 9224227824150619963546) (lf 15369543845) (lf 3539297)) (node (lf 7896026205551422750854) (lf 125908377182341) (lf 139104127393965) (lf 1695879)) (node (lf 125905692565667) (lf 53331750395977) (lf 68727732019293) (lf 131952938975276)) (node (lf 12819226791) (lf 123709890978005) (lf 3522857) (lf 123158724870216))) (node (node (lf 1122313) (lf 35738356211743) (lf 1974501) (lf 3309935)) (node (lf 4228128799) (lf 48933703852041) (lf 140203907735727) (lf 17046757502)) (node (lf 127004935774371) (lf 8855446076609906966672) (lf 1720444884832075838) (lf 138550679928886)) (node (lf 62125695639569) (lf 69825364451415) (lf 3408183) (lf 16913129596))) (node (node (lf 1433745) (lf 140200551866551) (lf 15906726059) (lf 3375485)) (node (lf 6509830175) (lf 1925339) (lf 1085498367919390896) (lf 16107372656)) (node (lf 102816082665643) (lf 52232775720983) (lf 3260675) (lf 13087801408)) (node (lf 12550856883) (lf 12986944728738332016672) (lf 3547567) (lf 125359358771296))) (node (node (lf 14027071633) (lf 581699) (lf 68726792429613) (lf 11274616839)) (node (lf 12013838499) (lf 14832738501) (lf 8389615723) (lf 126455112319016)) (node (lf 8707655931444491223180) (lf 6376104027) (lf 3490065) (lf 14362001475)) (node (lf 1499289) (lf 15369789603) (lf 3178833) (lf 1499289)))) (node (node (node (lf 13221601413) (lf 139101174472891) (lf 1612349146651181126) (lf 3457381)) (node (lf 6107389979) (lf 98530627489893313900199942) (lf 62129856929895) (lf 14362402902)) (node (lf 1026915284316102788) (lf 62128917192777) (lf 1711436586065690716) (lf 105565330604086)) (node (lf 1450033) (lf 139103322218709) (lf 3391789) (lf 138551887888456))) (node (node (lf 110511187435657) (lf 34638576148527) (lf 15369576617) (lf 3441009)) (node (lf 4228112407) (lf 110514274869385) (lf 8855513644349823500462) (lf 12483493946)) (node (lf 1384489) (lf 14698586323) (lf 140204578693311) (lf 13087752250)) (node (lf 132503030849709) (lf 140202833862871) (lf 3522871) (lf 15034122336))) (node (node (lf 1695919) (lf 140200551833759) (lf 1941613) (lf 3473789)) (node (lf 6510092321) (lf 6241787981) (lf 811091) (lf 100066832859176)) (node (lf 129205167038635) (lf 52232641372183) (lf 3449251) (lf 14228652096)) (node (lf 20669939748) (lf 123709958095056) (lf 3342663) (lf 139653010145376))) (node (node (lf 12013723795) (lf 1630403) (lf 132507057873069) (lf 12214255623)) (node (lf 15235113123) (lf 14832738445) (lf 8523833435) (lf 100067101294636)) (node (lf 3288719399) (lf 16846135515) (lf 3195163) (lf 15301640259)) (node (lf 105565331456152) (lf 8634112179769926238370) (lf 3424599) (lf 105565331456152))))) (node (node (node (node (lf 1106053) (lf 11585104751532957843482) (lf 1603336999258325028) (lf 3359067)) (node (lf 1252047977422446598) (lf 1459208065542299714) (lf 132507057823917) (lf 12886007872)) (node (lf 55528088969251) (lf 778319) (lf 16980598971) (lf 109962706092076)) (node (lf 7449468971) (lf 68725987057755) (lf 3211559) (lf 16107724912))) (node (node (lf 188423) (lf 138551351550124) (lf 1071983720075411622) (lf 3457383)) (node (lf 270363) (lf 1646665) (lf 69826438324327) (lf 15435874311)) (node (lf 56628003282983) (lf 123709085556937) (lf 139104999932092) (lf 13893025846)) (node (lf 35737416605737) (lf 1826911) (lf 3375413) (lf 15301640271))) (node (node (lf 5167521805) (lf 69823216672815) (lf 1925227) (lf 3359091)) (node (lf 10671579287) (lf 1679555) (lf 13577312605488510795824) (lf 1245263)) (node (lf 1333091880732491784) (lf 121510330785989) (lf 140203706269886) (lf 123157785346106)) (node (lf 8855301943827363070096) (lf 9371954918371161129118) (lf 3350935) (lf 17047388286))) (node (node (lf 3288473609) (lf 175926223028256) (lf 68727060930661) (lf 3408255)) (node (lf 123708011454609) (lf 7315628109) (lf 2056403) (lf 109962437656616)) (node (lf 1417261) (lf 122609976631495) (lf 3326221) (lf 131954281152576)) (node (lf 1396149973036613654) (lf 6913040483) (lf 3490121) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 7010609527555859234970) (lf 15369789637) (lf 3440993)) (node (lf 118209782161559) (lf 117111478853765) (lf 139104127590605) (lf 13422362631)) (node (lf 6778331173) (lf 1827023) (lf 16846250171) (lf 123156845821996)) (node (lf 11745452199) (lf 6510321741) (lf 3408169) (lf 17047249022))) (node (node (lf 1237127) (lf 35738356244511) (lf 1892553) (lf 3211631)) (node (lf 1279072873855795212) (lf 48933166964745) (lf 110621361574202983892762670) (lf 16912449543)) (node (lf 88858040197222780681601030) (lf 132506252353681) (lf 69827243663455) (lf 125356540198966)) (node (lf 62125695672337) (lf 69825498701911) (lf 3506485) (lf 16107044943))) (node (node (lf 9961593105864873607174) (lf 106115691405495) (lf 7449960491) (lf 3449251)) (node (lf 14966841503) (lf 1925327) (lf 16175194321) (lf 15033630816)) (node (lf 58827831877675) (lf 120960574963908) (lf 3219847) (lf 138550948364346)) (node (lf 417827) (lf 106389051217826615441096736) (lf 3473729) (lf 131955757547606))) (node (node (lf 10805715085) (lf 12953559201) (lf 68727060930605) (lf 3539327)) (node (lf 87650737709102135901454371) (lf 14027432133) (lf 137454121795762) (lf 117659019165736)) (node (lf 103915460059301) (lf 122060220711062) (lf 3260687) (lf 13423370312)) (node (lf 855784546461073558) (lf 6913024035) (lf 3293515) (lf 139654083887216)))) (node (node (node (lf 1597603) (lf 9224218816401005428890) (lf 1062975421309026468) (lf 3375461)) (node (lf 87971199107208) (lf 8412634141899923931268) (lf 8855504637150434525356) (lf 1736711)) (node (lf 125905692565637) (lf 62127843418185) (lf 1711436586065690716) (lf 138550008840236)) (node (lf 16040452263) (lf 139103322218715) (lf 3195179) (lf 125357748158536))) (node (node (lf 40134926016521) (lf 69823350956087) (lf 16175112393) (lf 3342703)) (node (lf 2080595991) (lf 12101460473106039095364) (lf 140203773485287) (lf 11275534376)) (node (lf 6715398561535624495238) (lf 1728595) (lf 1720444884831944766) (lf 139650191573046)) (node (lf 62126769446929) (lf 52232909938719) (lf 3424567) (lf 17046683727))) (node (node (lf 1302663) (lf 140200551866543) (lf 16040943843) (lf 3391869)) (node (lf 53330676293663) (lf 1053962173398220994) (lf 1007715) (lf 16912679036)) (node (lf 129204361732267) (lf 48934106488855) (lf 3293443) (lf 109964048269376)) (node (lf 12550824099) (lf 12986944727638820388896) (lf 3178821) (lf 126458870415456))) (node (node (lf 14027202705) (lf 680003) (lf 59930162339885) (lf 11275395112)) (node (lf 15235063971) (lf 15906480325) (lf 8389615707) (lf 131952670539816)) (node (lf 8707709974640019669132) (lf 104576584825608357357961242) (lf 3211543) (lf 14362894422)) (node (lf 1581225) (lf 15772475619) (lf 3342673) (lf 1581225)))) (node (node (node (lf 13221798021) (lf 139100906021037) (lf 1612349146651181094) (lf 3539301)) (node (lf 1270064576834289691) (lf 127008023060679) (lf 69826572574827) (lf 15033171975)) (node (lf 1368103) (lf 53331750363153) (lf 208915598770268) (lf 12214362166)) (node (lf 62125695688749) (lf 139103322218701) (lf 3440941) (lf 139651399532616))) (node (node (lf 7379454313395251101828) (lf 34638576148511) (lf 1974473) (lf 3457393)) (node (lf 6375596055) (lf 13490495625) (lf 1974385) (lf 12886147136)) (node (lf 26940786663461) (lf 14295916691) (lf 140203773386943) (lf 109963645616186)) (node (lf 106114751766673) (lf 140202833862815) (lf 3359035) (lf 15302557796))) (node (node (lf 927837191354318982) (lf 7084410014100092207262) (lf 62129722712165) (lf 3506557)) (node (lf 53330676293649) (lf 7315529805) (lf 811059) (lf 102265856147496)) (node (lf 129205167022243) (lf 12617996333166656897094) (lf 3482023) (lf 117660629778496)) (node (lf 1499191) (lf 123709958095008) (lf 3375433) (lf 126459138850916))) (node (node (lf 945853788618670227) (lf 1728707) (lf 139104127639781) (lf 12214919222)) (node (lf 8338730055520019054755) (lf 15906480269) (lf 8523833403) (lf 102266124582956)) (node (lf 4228259887) (lf 14967070931) (lf 3490077) (lf 15302418532)) (node (lf 1531963) (lf 1876069) (lf 3473751) (lf 1531963))))) (node (node (node (node (lf 1204357) (lf 11585104749883086422042) (lf 13134568224772871192612) (lf 3318163)) (node (lf 87421443301523) (lf 1459221259950268482) (lf 139104396091597) (lf 1597447)) (node (lf 6778298403) (lf 909391) (lf 17114816747) (lf 13892943916)) (node (lf 7449468967) (lf 6510321755) (lf 3227943) (lf 16912449603))) (node (node (lf 319495) (lf 1564735) (lf 1892581) (lf 3506535)) (node (lf 2214813709) (lf 40136939708425) (lf 69826438291503) (lf 15436144742)) (node (lf 56628540153895) (lf 132506252353741) (lf 1139548160517701820) (lf 14228570166)) (node (lf 26941055115281) (lf 53332690034775) (lf 3391797) (lf 15302516836))) (node (node (lf 5167751181) (lf 69823216672799) (lf 7449976939) (lf 3424627)) (node (lf 12819095707) (lf 1794253) (lf 1657386792661942320) (lf 1695896)) (node (lf 1400875) (lf 120960574963908) (lf 1148555359906676926) (lf 125356808634426)) (node (lf 1466419) (lf 9371950412022486253726) (lf 3375425) (lf 123159664394326))) (node (node (lf 3288604689) (lf 1441187619047604256) (lf 62129722662989) (lf 3441023)) (node (lf 1335331) (lf 6241755149) (lf 2056371) (lf 11274936360)) (node (lf 11068262641749675245580) (lf 122060220809414) (lf 3162383) (lf 138551351017536)) (node (lf 11437260579116744491030) (lf 7181475939) (lf 3539273) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 9224227824150620029098) (lf 15906676933) (lf 3490145)) (node (lf 118209782210711) (lf 125908377247941) (lf 139104127590573) (lf 13422878792)) (node (lf 6778363941) (lf 1958095) (lf 16846119099) (lf 125355869110316)) (node (lf 12819226795) (lf 8389402717) (lf 3424553) (lf 13422420040))) (node (node (lf 1368199) (lf 69823350956091) (lf 1892521) (lf 3244399)) (node (lf 2214846491) (lf 44535120437257) (lf 140203907735787) (lf 16912539772)) (node (lf 88859811084653856798556166) (lf 8265082710607389065360) (lf 69827243663423) (lf 126456051843126)) (node (lf 35737416572945) (lf 53332690001951) (lf 3522869) (lf 16107823216))) (node (node (lf 1187975) (lf 140200686117051) (lf 16040960235) (lf 3187075)) (node (lf 1318945) (lf 1794243) (lf 16175194289) (lf 15302066276)) (node (lf 10994736874783114616866) (lf 14765695172) (lf 3227907) (lf 139650460008506)) (node (lf 3959873587) (lf 12986944728738600517664) (lf 3506497) (lf 138552827412566))) (node (node (lf 11879456905) (lf 869299194305052832) (lf 62129722466349) (lf 1245191)) (node (lf 11208532131) (lf 14832771277) (lf 2056315) (lf 123156577386536)) (node (lf 6936768500368374268044) (lf 53332287348809) (lf 3293455) (lf 1736771)) (node (lf 1581239) (lf 15504023779) (lf 3342667) (lf 139654889193596)))) (node (node (node (lf 873787397950718084) (lf 9224227823600260169882) (lf 1892455) (lf 3391845)) (node (lf 1269787) (lf 1630279) (lf 9298226494919463764140) (lf 1736839)) (node (lf 1026915284316102818) (lf 62128917192781) (lf 208915598884972) (lf 139649520484396)) (node (lf 16040583343) (lf 139103053766869) (lf 3244331) (lf 126457259802696))) (node (node (lf 1188989885118226438) (lf 69823350956079) (lf 1876169) (lf 3375473)) (node (lf 4228112411) (lf 12101460473106039095304) (lf 140203773485231) (lf 11543969836)) (node (lf 8486285992611741450374) (lf 6107619411) (lf 1720444884026638398) (lf 105565599039546)) (node (lf 91882494649641645491191824) (lf 123710025195735) (lf 3473719) (lf 17047347326))) (node (node (lf 1433735) (lf 140200551866527) (lf 16040943787) (lf 3416479)) (node (lf 4362346513) (lf 1679437) (lf 1007699) (lf 17046896766)) (node (lf 102815948431523) (lf 52232641470487) (lf 3326211) (lf 12885549120)) (node (lf 12550824083) (lf 123710025212113) (lf 3227973) (lf 131956428636256))) (node (node (lf 7674638256168252833928) (lf 811075) (lf 110016382146554406048989228) (lf 11543085063)) (node (lf 11476983971) (lf 13758931085) (lf 8389615675) (lf 138549740404776)) (node (lf 8707709976289488437388) (lf 14967087323) (lf 3227927) (lf 15033172035)) (node (lf 1581209) (lf 15504007331) (lf 3359063) (lf 1581209)))) (node (node (node (lf 882795696314450053) (lf 139101174472877) (lf 1612345298024710182) (lf 3359079)) (node (lf 102815008776339) (lf 7896134315035445444742) (lf 69826572574823) (lf 15033491552)) (node (lf 30239321546787) (lf 62127843385361) (lf 139104127525053) (lf 13087719478)) (node (lf 35737416622121) (lf 139103053717709) (lf 3457325) (lf 1736783))) (node (node (lf 7379454317793297612932) (lf 69823216705591) (lf 1974441) (lf 3482023)) (node (lf 6375858207) (lf 936859236700815496) (lf 1657386792662171728) (lf 1245251)) (node (lf 1333091880732508196) (lf 14698602707) (lf 140204511707358) (lf 12482895930)) (node (lf 132503030833297) (lf 140202699612375) (lf 3391803) (lf 15436775526))) (node (node (lf 1187857) (lf 1581121) (lf 68727060930667) (lf 3539325)) (node (lf 123705863954585) (lf 6241755205) (lf 679987) (lf 105564391079976)) (node (lf 837765199746654370) (lf 12617996333166656897046) (lf 3514795) (lf 123158187999296)) (node (lf 1396149973036711974) (lf 123709957996704) (lf 3408201) (lf 131956697071716))) (node (node (lf 1237015) (lf 1859779) (lf 130307900350637) (lf 12482723847)) (node (lf 1351717) (lf 8707854109071898083468) (lf 17114833147) (lf 105564659515436)) (node (lf 7449485359) (lf 14967070875) (lf 3522845) (lf 15435874371)) (node (lf 11584834533905444192282) (lf 59930162520133) (lf 3490135) (lf 11584834533905444192282))))) (node (node (node (node (lf 1335429) (lf 105016045559979) (lf 1603340847750348836) (lf 3375457)) (node (lf 118207768879251) (lf 117111747322053) (lf 139104396091565) (lf 1105987)) (node (lf 3020234789) (lf 1712335) (lf 17114816731) (lf 14228488236)) (node (lf 12819243183) (lf 8389369947) (lf 3309863) (lf 16913031292))) (node (node (lf 581639) (lf 35738356244535) (lf 15504023753) (lf 3539303)) (node (lf 270349) (lf 48933703852103) (lf 110620845065368920025317422) (lf 16107044871)) (node (lf 56628540137507) (lf 132506252353737) (lf 139104060407996) (lf 117659958689846)) (node (lf 62125695672361) (lf 69825498701915) (lf 3424565) (lf 15435874383))) (node (node (lf 1207006484530069517) (lf 96114251527134608856825886) (lf 7315742819) (lf 3539315)) (node (lf 14966579355) (lf 1925325) (lf 1657386792527724592) (lf 1736856)) (node (lf 32438747504683) (lf 14765695186) (lf 3162371) (lf 126456320278586)) (node (lf 450611) (lf 1843297) (lf 3408193) (lf 125358687682646))) (node (node (lf 82209907429036952849055752) (lf 175926222913568) (lf 62129722662957) (lf 3473791)) (node (lf 2617548835) (lf 7315496973) (lf 1859795) (lf 13892911144)) (node (lf 11068532859376786292772) (lf 122060220809366) (lf 3211535) (lf 139650862661696)) (node (lf 12819292327) (lf 6778806307) (lf 3195211) (lf 139653412798566)))) (node (node (node (lf 1335443) (lf 9224227824150620029082) (lf 15906676901) (lf 3514795)) (node (lf 6715326495144419672198) (lf 117111747289221) (lf 130307497500845) (lf 1105999)) (node (lf 10773348923201055662114) (lf 1712209) (lf 2072701) (lf 126455380754476)) (node (lf 16040452267) (lf 8389369933) (lf 3457321) (lf 14228717640))) (node (node (lf 1630343) (lf 35738356211759) (lf 15503794345) (lf 3285391)) (node (lf 2214846487) (lf 48933166948361) (lf 140203907735783) (lf 17046683655)) (node (lf 88859811120685952352403462) (lf 8855378520966094717072) (lf 1720444884832075870) (lf 131953610063926)) (node (lf 62126769446953) (lf 69825498701855) (lf 3359031) (lf 16912449615))) (node (node (lf 1302673) (lf 140200686117047) (lf 15906726115) (lf 3219847)) (node (lf 4362346527) (lf 1925315) (lf 16175177937) (lf 15436284006)) (node (lf 10994736881380318601250) (lf 1761367) (lf 3252619) (lf 12885450816)) (node (lf 3959840803) (lf 12986944728738600452128) (lf 3522881) (lf 139652339056726))) (node (node (lf 11879587985) (lf 565315) (lf 68726792429645) (lf 1245319)) (node (lf 11476967587) (lf 15906513101) (lf 8523849851) (lf 125355600674856)) (node (lf 8707709976289488486564) (lf 189121973370952) (lf 3326223) (lf 1736899)) (node (lf 1499305) (lf 15772459235) (lf 3457357) (lf 1499305)))) (node (node (node (lf 13221568645) (lf 106115557187757) (lf 61029808365607) (lf 3424613)) (node (lf 3959676955) (lf 56630687899719) (lf 1957999) (lf 14362001415)) (node (lf 1026913085091496068) (lf 53331750395921) (lf 208915598884956) (lf 102266795671606)) (node (lf 8781505959783715651750) (lf 123709890928845) (lf 3309867) (lf 131954818023496))) (node (node (lf 110510650499205) (lf 69823350956063) (lf 1876137) (lf 3408241)) (node (lf 6375596059) (lf 13490512069) (lf 140203773452463) (lf 12215058486)) (node (lf 8486322024707362447494) (lf 14430150867) (lf 140204578824383) (lf 12482797626)) (node (lf 106114751783085) (lf 140202833862875) (lf 3506487) (lf 14363033686))) (node (node (lf 1695903) (lf 140200551833775) (lf 9224444023324234498218) (lf 3441021)) (node (lf 6509830161) (lf 5436448837) (lf 1007667) (lf 94569274638376)) (node (lf 129204227498147) (lf 47834326425623) (lf 3350935) (lf 13893107776)) (node (lf 837769598262853778) (lf 123710025212065) (lf 3211591) (lf 138553498501216))) (node (node (lf 10403111059) (lf 1614019) (lf 139104396091627) (lf 11543830572)) (node (lf 12013887651) (lf 15906611405) (lf 8523833451) (lf 139649252048936)) (node (lf 1433647) (lf 14832853203) (lf 3277079) (lf 15033983072)) (node (lf 1384601) (lf 15772442787) (lf 3408215) (lf 1384601)))) (node (node (node (lf 1105927) (lf 105565801365676) (lf 1612349146650951718) (lf 3408231)) (node (lf 120409073868947) (lf 8486430125394151096454) (lf 62129856897071) (lf 15301640199)) (node (lf 56627600613411) (lf 62128917192721) (lf 139105000063196) (lf 109963377180726)) (node (lf 62125695688745) (lf 1135030266232520908) (lf 3522861) (lf 1736911))) (node (node (lf 7379454317793767399558) (lf 69823216705583) (lf 1646761) (lf 3506545)) (node (lf 12819112095) (lf 12175328519692063703106) (lf 1657386792662171696) (lf 1597592)) (node (lf 1333088032240467976) (lf 14430134419) (lf 140204511707326) (lf 13893058618)) (node (lf 8855301943827497320616) (lf 140202699579551) (lf 3440955) (lf 16107864176))) (node (node (lf 5435957261) (lf 1441187619047604256) (lf 68726792478821) (lf 3359103)) (node (lf 123708011454623) (lf 7315497029) (lf 1666398938913718322) (lf 11274838056)) (node (lf 1053937981860438178) (lf 12617969311018801217558) (lf 3547567) (lf 125357211287616)) (node (lf 1396149973036711958) (lf 123709823778976) (lf 3424585) (lf 138553766936676))) (node (node (lf 47832447049751) (lf 1613893) (lf 139104127639725) (lf 12483354682)) (node (lf 24741763391523) (lf 663631) (lf 16980599019) (lf 11543273516)) (node (lf 3154468903) (lf 9224371956933029675162) (lf 3359011) (lf 15436636262)) (node (lf 11585104751532957909034) (lf 1603340847750594628) (lf 3539287) (lf 11585104751532957909034))))))
set_option maxRecDepth 524288 in
private def p2465584 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22760e6889c825f0094097412b804a04aa040c023010104b6012812c89530c1425444a7860a129a255c30509550a161378284806b008401a4299804e0a62190c2ff0641020e01180828a8b09442a2403b805200ea01fc029007d0cbe183832e865b0c1c1964331860e0cc2048c02b0121023e015808e826f00b409b4135805a04d225cc30d097104ce016813287870c2c1e1434184f60d02149c27705250fe613e83f8878b0c2c1e243c186160f02150c27905410a7613c829c853f09e414f403d805200f20afc18f02bd24e618784c486530ca402d4937893a24d61f1841a8423084402545458a1215120b7c15702dd24ce24b841a90f7204420345bb8cc216ea037c06f10f519361f880fa8adf136c20045478002043c2a3864d0b0106f6330856e837306f40dc805a92630554106492f8a160832496c15701f5179e15f84a70bce193c315437986f20dd42a0492b89ce138c22b492983a2142c0ac820c924f12b429f49258d66042c366492385da0bdc2684921892e108a48fc4b30a7d2476185830707b9246e092849d083d170627785168ad7067c0d88247848e170402542118c5e15aa105c21109ca082a48cc10b0e19245e0e388ca922b12b4489c47909a1244604383668b4f13bc2d3437786ee0dd41b2490f91d615640ec490d821a041c377490b838e20b212bc25704b2016a1d0c2c7074122a618c84c68b4f169c4548516921301f41d1836682bf11540af4907866a0e941ad45d389de14ca141c2830ba6241632685470001175632485d48ac319242b0486f87ea13aa2fcc86f0bf122f6271827b0a4614841bb88bc9207187432849018c3a162247fc4f511fb0e3428b45ed8bda0afa47dc337069123e640b826291ef042c0a148f587c6230c46a84008c2b195430a48f388b21492478c1c703c123be19b834691db0c6c15a48eb89ae136c28c858f8c3210022bec57d0b1d23a628a88e79092131a0ddc297083906de0dd81b700b521fe289861990fe1862472c4630a29159e2b3804a91770a5c447c3e30831202627e87b509fe1e2c3e18809111e138c45d48e389fa1f0c27f878b0f6a2024470c4e3068d237e0fb86d491bb138c1ef82eb068917c62e485b31195156e2ad858e8acb012c2f8864d0ac9236e043807a8a9f153c0a1458d8c96163246cc1cd044e049446588610281153e2a7858c91af0c641e945e98bd20afa46ac8750b15234e10e852691a30a3420948cf824208e40ee480789c20fbc403851e8ab3169c2d485590ab6195c30c851909a610020b9c21b02b205ca466c1c91059190e06e8642919704940ee48c9835211ac463c4f5044e145441082608ca7008c01281e08c2b185432988c58802134c28a48c3824a04f2432c4d710c9030e27582150672030c05048c1824a04fa45fc395116917d61cc834c823319842fa4115822a001c08c48bd85ee11441694249809609242e0c56b0c5e170245dc28d06890ed61da833d06c922e61db853c916f08cc13048b586720d12459c5af0ca122c619583dc915f12741d58534915b0f8c20047f98ff20772217c2a1085e0a72455c4ef0a2922a63258656914f08cc24e87f6914b13ec0ff48a389ae14ca450c4d309ae227e20188139026076244ec23d03bd226e26b85169133127425e457b8bce0afa2aec55d0af5225e129825500b522561dc8540912705541094449875614ca0b2c16502d211240a7489189ce0d1a191c32307bd223e27f850105a52236433826691170bcc178851e911313f428f4887844e097a442c5090429220e14d8368910313d428b487f8c7a196243ec813080521ee0c380bf00b515f62ad85a88abf157c2be459d8c7a167243cc4c7080e21de31b88758caa1852439c4870a4121c619c834690df1564305486d89ce0d22435c40307c61d822bcc64f0af1166632a859890d3123429048678b4a171a2c9c64f0b251dbe3b780148e731a543cf805a864f0c9c1ef46178c96185a33fc7390cfe0052432c83504c1218e113881a90c316bc2c4485f818e028242ec04b057e159c32785e690b709fc1a4485987320d1a42bc82104cd21561e688538b9a1836307860c90a310441a4484f879a213632986550c11212e19b83689093207c31b48358a62197e41a865e8c43192c31045b98abe16e2423c6610cbd2116310864b0cc9210e1a184ea90830cdc1b3483f8cca16ce32585b2907b199432585f890770ce42754839861e130241bc125083520d633085c48b5b157c2d64833866e0d92418c33b068d190e070805a8adf190c26f45578096155c2b7482f871a0f32416c10703b120ae08681d89053037c071805a904f071c0ee482582160762411c7fd0cad20862e3881f8caa194a40ec6130c3b198430e481b83462066092825f03ba205e2e285af8cc216ba2a7c64b0b911536000854f0a9920561f18401102716a4408c63d0c31203e0e481d8901b071c0ec480b8dc607dc36045cf8abe173a404c395073a0b4a127c24f04a2087a403c39307360b4a402c0d904c5200e027805104b520061cc851e87430b441d047ff8b92071c0ec87fd8ab2169a3fdc2bf0bda155600085570aa9169632a85a48ff304a4093854b8096159c2a4c54b0a920002167c2cf00291fde092841b0feb136c0ee47f38252127c20d435d80fe0eb4118835d09ba077a3f8c31507160f4a3f7c1a904c1) (ReplayFast.packedGroup 6 0x1bec3a289df12cb14041ca85228df71bec0d789bd0e8e10ac39d8319098e190431b85ad10ea259426d882c93eb07c435c49f38832189431085e30cca0d6c26a89b293e307d435c49ed8216100a4f5c1950971278e4f589ed13c6277c206851d116a1d024f6c74113da27be0fb86b893db27ac3a284590db61ae40f887170216071c0ec85a91022101c13f85f493d71d041cc88e10a3d27a606083c493cf07dc36d869d821604940e381dd0d3a07624edc1bd0b4517c60d782330be222da3bdc9e50ef611fc4ed49e58a42149c27f89db8e7e0e544ed49e38e7e278c28084ff13be1ddc1cd852693c7148c290839313bd27860888113059d277e39f847b09161dda4eec61d0839153e2a7826693b70e743bb49d9814208524ebc23113aa205c41349d58462274e069826293a315fc2e5493183a624c24e7c1c70466077a4e6c1251196272e20f89c98ae216d24e3c4e9068d271603c809086530f6c1ef83bb0651270e32a82f111c1270619a87fa8117022c42549bf82b603ea1d9c5e90766154a4dec109034e119c47a49bb877220ca42bc8570a3526e625a853e909322ac42484be936f04940a049b59022196428a49b3875614ba25ec515109212f2411c4630216145441181d89363208c44049af88e225922b2c2ff0d1615924adc1cd047a232c41f895a935b08ec11c8552815b08ac056826282fb06140be813c815b02b410048cf839a233a4d5c4d9083926a625685050a79269e0ce823504c126962c985668c5304042a445a1839a232a23ac23d0a6106d62d081b4857f11d415f862893471a9c3c0885c8ca7194c33c410387ce040a4d0c0ff023a04f24cfc12103b926761f884128897112c0a6499b8c5612aa2b2c565064126663d880130012004431e4997845a1e7e0d782608c971e7c325477f8a0213fc36280090efd1206240851e929326444a44995928e12143b14993890e12444c749918902122c4c7c7ad00260024008801492931f743d28485002600244a4497d890e25f24c6c71109021c32324c6490df9262e112853e9313069c0d786fc930f1a242f44103820610023bfc6c509fe14043bf4985863e13124c1c0d707a525562638955063e159a4c0c22d0f0525fe17f8305098925f624687dc84fb09ec13e84ea84530674114826092f70c14181852e92f309cc13a81bc92ab131c25f831512a925de3738009002600442f54975845a256a4afc95f098925ce2bf85a892e31274297445b88b60f94200464b8012192a4a3c757128d24660838918811b02341b4496f8b8a211c29a496d8ae216a24b5c235046e154a2eec40310ea17724b4c8110801259e27d822d08912596084840092c71c8c0098009002218ba4b0c877097d023604683c306c9257e306863e92bb13ec224495b89f6254a41ec52f107a0d6a43cc1a708ce0c6443c495989f608b44abc2610cbe254a4aac49b0af5254e24e853092a304944a7c3e308391dde0048776929b0e9c1d7885c81d705241f580ea834b0694020816892971c1438884850f0f00243c34949802217f24a3c01300220024311478b8b221792324c5230a02149c248847f0eae1e2c0098648928b048425081dd107e14c24a1c0330a951dee39f877a9283171c49fc5a5105924f60258631094d1dee3c5877a92770c5442e48858896218e000859702991e2e291852709fe140424880088f0f004400985d08f07068c130477f8026004431d477b8a46149c27f850109221dde00980110cfd192e009864a8ee7051c2a5476f834e131a3b5c1a9098d1d4608481428e3b1b9436f854a8e030cac1ef46e18342117442e46bf89660fcc22b469d8b4a16c234ac3ef09d51a460e8825111091a260e5854c8d0b0bdc33bc2f30695027637784630de502160ea833b010a027403d46618a3614541c3838f09e217a232ac4e30691193e0e381de8c970044307458184ee0d2a024c0190091043e482854d0b0217a4237810e82ab1d5c0ac80090eae05540ac86498022188a323c1cd10c5005635480148c8b1a74322463d8d5a18f231dc66f0c7518be33d862e8c471a0c311460f8d2a1dba302c6990c1d180e35286048bfb1a8430145ef8d6217f22f5c6730bdd174633b85ea885f1a342e84309861210ba169c69105a5170e00f85c284f300bc13c42a186120a8214ec30905390a7e184829e85330c04138829885a71a24169401380260b4a004c00905a5004600882d2802b1e0c00a46458eee005231ec787002918ee35f80148c5f1c7400a46238ea20052307c773002918163bf80148c071dec00a45fd8f1600522f7c6e1002917ae38080148ba31dac00a45c38d0a0052166c2cd002909e613c801484f709ec00a42c38586005213bc277002909f613e80148ac7170c2b142bf8c0a0afa025c6050095000630280008aa318bc2a845858c9216122bac6490ae915ee327857a8b2317442c8459f8ba2167a2b4c64b0ad1177e32585de8b7b19542de40678c1e019a2f1c60f0bf9178630785e285d318f4174457f8c7a18ea2b8c63d0c4515b631e85e086e719841b940eb8cc203aa26fc64709bd15a632284de86e7180c1b942e98bde0ba215fc5eb057d03ae2bf80ea80cf15c4033404b8ada012a2a9c569009500062a980008aa31544000456b835e15aa2f3c3050bcd23761cb88dc900f09f4403417388fe05ca217c279085d)) (q (ReplayFast.packedGroup 6 0x2a02543c29d08452a163ae87630ea61d9c18d87609507124423f80129503123c0094a7f8f461de439587db06e21d7a53ec463080d24a6112892894f7098453cc8670df529de27e8a758a420bdc29148ed806623b2539c23d03b929c61ca839d12c529be1e1804f018200ec04945838a92160c0974a6d893a2582535c04b0c61249e282892694d30754317492f88a224ba488c33f1221299e3f082330e55299623783890a35298e080854c94c3089411385410a120ff2526c8a31195023e19b88330192290c002808e945f042c1f181c7024a07842d885b510ea156c2b88a1b945e100a4ccc48908f226624c9c8e310f30e5428f4777821221e20e1c3f7132506fe28485050a0e1dda028c1bf00a2070a370c1b30dc1285e1378a4c92770c1450b491d85fe24ea1d2c3030749152e012854a87670c0c1d94329923a0ca24a6c30312990a0e1378282938309cc4e049a38f56268a38ec6710e3926fe0cf8a1a81d7073c075416f88fa05ba4c9c1d3137d236e19f88da9297252c4c8c47f1325263623d899092fb25f44c646bf8a0a1afa3c3c7050f0d1dde39f877680930bd40244309805e0c22150c02f05410a7e017829e82df04440b7478b835e04f215ac8c10f160ad252fc291069129761b688d694b711fc2904a59852e0db452bc319056526ae2be88c28e7704f42c585a503b10d7e0f0873b0b6a0d7c2b889aa8c5318a40ec48f991f2209a52ac46314410bae175832e94a711ec290489988ce136443b8898853b00bc14e44d9821a119c456431b893a136206dc31b01b60f4a528c31b07a1293e1f181ba949b0a043fd4a4b8756112426a835a8a5f13bc2974a49903a10623a4c50904a214fa0f2c74903c9275e24b89d6948f0a5c3644a458a7e14f406583c08c330d241a3827f07020ffc30c851a94870d241a382f105252136426851a9483115410a44a5846a12942984a3f88c621224f3c46313ce118c4564a3d861a0c2c29e4a3b876e141c2a049f3800a003c08b484f871a213a41ec5a5103e076426b851889b30a5c1b683ab13e6134c26c883c90b30cdc42c4191831a064407d4a398026004400482d303ae09f251bc4f108be145251ac385074e0f32511c31907911cde1c387369137076426b81cb1136153428a8387071e288a519c1050a9128c60ec8a2d89b6100a515c1050a9927d6243821e93df26ac1ad44c38936130a4f3c6191155152e090811d0a9525a6064808e8e9709fc1a247499392107239dc5ff0bf616e42b881e109b6107236dc3371066212c06483470be30dd41e1455187720daa1b8c125046613bc0e388270be214442d8865d0cd6169428a85170a62174c37d882d05c6128c1b882be8a23071c2e785ad0b72144413043fd87fa1cec2a884350e89154636d83fd0e7615443a584630e911b6e1fe873b0db61d2621d87488db727bc36d89f50e2e15443a581c713ce1d1408586fb104616a4269896893cf0ff421a873a87fb1ae41fe81f70db517e627989070bf2145a47ec4ef11f91cf61c1873789e6145a33ec5170a2a0b8c1c185e88a23077409d81d887fb27d438b86b9038e07d439a867d0e6e1cf41fe8745084a1d1c0928511020210c43a481af13ce17142e485af0b1a232c0a0822f0462250a4f3c6b903ea1cd41fe874508621d240d7826713ea1c5c1308231045e10943a38511020219f439b873d0a9203542b348e9898e239c474864107060e2427885cf145514464fa8717038e07d439a81d90b52156c092813d035e10c43a443fd93ea1c5c0e385510e96042c37d85a30b521ff430e855b1022195c3a08a2d0a22156423183fd0e92279c517c12511820a9420e4511945a09fc2a8874b07020d141998a2f080214440de4a2f8aa21d2c26983fd0a2928b62a8874b080e100c23183e313ce1d22515c26104ce275411780db10b928a60d680db04cd277632884d913b9219611985f1093a06bc43245f9903e17da1d6c5f907910e961d683a510b9289e0d388e6944b15bc0ec48e791ce146a511c45f0bd128860858407114226d250fc2890699287611a823710b9286e24f84c49433117450c46e183421b8442e8a1989e2145250bc4a109362172427c84f0a2d28562d681d88bf317e41ad45758aea0202509c10b0279284624e888e941f042c20348bb893a22ea506c3a31065282e18c83d09413254c2698418940f0a5c20f4a0189ee2802502c61d0bb5257e18f80db0366257c1e84a03866e0d12500c4f910b927fe1f984ea93fb0e541a349fb89f214ba4fcc28b069124ee18f893a93ef0d6c26c84188aa3154435c49f18c3a1062499c10b115915462a887491266279e2148746926715443a489f10e6a07dc0f886db0e2e0494218874507c6279c37d82250466168c3a688e30c3a24cc29f45518aa227bc36d49e581b20f3a4f1c8170c9d277e29e853f074608941e8885304c9275e1d1853c8aa315443a048a786321312446c467097d15464f8873513ea1c5c0d789e30e8615443a286fb0ef7036444646fb838e20922a8c9f10e6a27d438b81af13c61d0c33e87370df612340e380d904ce17142e385c90b5e18742d2858d03b2040421287470d72154409288a7119615dc0a089d703c21d344048225010600c403e851f069e024c2a0839501820f0237dc6fb13e2087a37dc9f50e2e27c439a89e30e861d043bd89e508b2) (ReplayFast.packedGroup 6 0x218c0ff4af3922e12742d986650a6904be23384d9025d2bc6092893495630e545584aef824a293a0f1c023004a078a575c1f10e490d2e280828d06950a4e00c8292928320b437e478392821e0a572c54b03b929362d7884714992ab6119822d0e2d2a76521801b0691292e14b836d01b206bc18c82670b92172c2e685df0afe183447688a7098e26fc50587f1088a0e9251ac5030dce086c248847f0a460e5455649ed893a2a724edc4590dcd0eb60e483ac8f63135c26987b093a7240420f49af8fbe1e8c34f87790b3125a61f98aea9147098c2e285c7108e169445181d892b32b2c55f4869835e2562433c9ff068e1c161ca89688cd3086c28188688b3323f411ac5790cb905962ca85a50b32068c0838aed105a08d44b581cb008205922fbc7e50bee197447e45f78b5a173c351877d0f4e15d22bcc5cf0b5a15d6164855f934e2b8c1318ae504cd10ce3b184330ebd128e1f189ae86c30f8c4f6404386da010a16cc1cb05be0a0a11bc10b101d035e28184ea813706b42a9408190ce1c12021c0d907560a5c021866b0cd2173c2f1860d04c6274c1b080d70ae9010e06c83ab052e17dc1b0890706b6292c26a8237046a26cc04084a30ae615dc2bc857b0422026c1c5804305b202ac2af86108bef03641d585ff0232173c303826313a628d406b82d9046a217450084a31365160613d85808a57134c295841a875b276c40743118bf20d6c1d685f706320c4440f85170a3613c415f46e78a061b9a576c1a304c217142e388470b4a228c4164aeb82b2115a2bac57512d500e60148038909f03644274ae98346099a573c0a3040129464d2814c81af035c5284ae5835a25aa571c0cf01aa154a4e9c23713a52b860d1830a95bf19ac33185ad10ea28c256ec99710cf219c4074adb845a197e402865f12cd2606083880f10ce26024ffc4ff13fd2b661ce8ad095af08744344ad18012004c568491f8a0a141c009446d8a0a247a022c46d008a05a256ac2910226104a569c0cb04b52b46008863a959f08bc0d08260959b002400880130bf92b2e32085cf061518c60008630959313f429f4ac78d2a0a32562c5050a0e2b0e14686549583214c133405788fe015a01cc03900b52afe0d788a6957b10b421f829e957713fc280828c947328e432e4ab989fa14f2184c30908452ade25983f308452ad623d84129567141434a4ab1873a2ab20f5c25103a207aa191c39706452a0e1cd8a82955f002400880130c092ab600880090026191202bc057002200242fe428d85220a341698aa58022004c13b4aa38022004c004860295230e74541c48b1111231646281d8950314240e884ea932b1d8c23b899494e712c402d4a3d88fe25da48cc27f123128e62d6882c930707a44254969873a251a46ec8dd12ed24661c0834c91ab01f4425408f866e023c1b448cd921a246436b48bd8746282a44bc381079d20a627383430825201e4b4836480af015c54147b580ae2a023d6c0571471002602b80088023015c00841b780ae06da009c057002501be02b806e84af015c12b47a980ae225a0dcc05703711e9602b88bc8eaf015c403464380ae190a391c0571051016e02b805a851f0a3c1a645a78b4e07621e8c8d508050b661e682d907a11c16116826280b3016413246e784361482362c21b0a4515862c2896a892b0a5c52b430d863e260a185c0d904cd0c1e14b835a80af1b1402b81f70dcd0b2e2f482c994c60b0634481d8833311a41c7851a825f284c081812e826703d409940578d8a015c0fa875680ef245c41f88ae80b32744262405780ae1c8c0f886c480af01640d7825d03b6015c11980770f52109453d87a480ef219402c405780ae1ed202cc307061a1eb403b82c10f4a2a943ab86c503ee07c4373872300b2042c3d484d10332015c54887b480b310a43d6405780b2015c185830d0a8628f4284825a858310c43d6424b844e201201ac0350ac2154a0dfc12503c505860e68a72826b041c09e40778f5a01dc21887a480ef2ab40b084590f5a0b2c16083fb037e1c1424a842915461ea409c89330c36173c2d688cd07fa01dc112824b0f061d5a03bc1d10a060b2402c8057042a028403b800f026a07aa551c4290e461ea44ccc1c7153d06fe55687ad059226444cc8aa308b206fa4dac10b027d06fe4da82c10f6a28f40df842915421ea24dac4ef13692ab63d6843d0dcd2aa60e3823303b92a9e1f181c9021a1ec6409840082c31eb416482cb028a05844a58949087a1b9c22c84290f5224cc30d87b10eae2a960fa86c48f63167c08481a302cd05863d682cb0582058421884948a8b068c0838166890722dc41088aa82c31ec43d684830f4a058455284590a8a2a9c373872315521974555c5ad0df52aa6373851509ae2a7a553c43d0f591516185830d0a8a1ed427787a5087a1b9c4dac9b512652a963d68aa388521ea239fc58f0a29058602c82cb02c2120c3d284290f52116421e873f0dce2a860e48a9f8216204c4994a9d8352258254dc1c715331364086881292c3119c4b084d894db29b44564a9782161f6a462c5a90ffa204432b88c4906b13bc41a879e952308cc5484a958b5e211c4e78a93921214ca548c8c310c2245a30ac79f0c2a171a51fc49d147d2a3e1b8872e951b0af421582a091a3044424788d095171bb40d787d4951313bc2244a8188fa))) (q (q (ReplayFast.packedGroup 6 0x19c0f887190eca071c212875f02160e342d3876480ef178c2b8808480cf015c36e81f10e321d8409280170eca25bc0e38077018a1d6c033834904fe05943af83ab0eca13bc3a78755068e0d241c08289132e1d4c0b1836d052e17044ee8310818b01dc0f88719038e1d841a480c504fe1d7c08583e3113d0316477834905120a7c4198369019217c203bc76503e21c643b083370eb6019c06280770ebd03161998765038e1a043a78755021608b42d18651113501de19b875b086210d45424067951220fc48b401780ce005c02b86dd03e21c644b781c700ee08f439a81550a060a6c132875f068e0d244338395073a03144a3426594be0fb40dfc62303aa13aa0aac0570dba07c438c8761024a25bc00b806700ee071c3ad834904fe05543af816582160f8c20186130b5e187411681e106ae25420aac3490ec20a243a9831b02a901de38c86dd00ee071c3ad83470692219c0b28395073a09fc3af89470216031439a8adf12b9031606b81d504ca188a03bc75b07561d840928077122e16c42da85b710ea15c42f180850ea60d24219827f06c102161b6829713dd019e4b78057002e07c40428719047a1cd411281c70672138c274875b0dba06fc3af810b05721d842148763018a0d3413f82e70436019c37e85a908ce21ea173c52505e624bc4a340c58e32071c36e8381018a16ac30682e708561d4a173c3ab06da288a15cc23d0e6a071c2718333045a168c3098067018a23cc499422d87c618740de852d15e106fe3ad8155097610d42128a84810b07c402b80170eb60eac36e871912de05943af80850e6a2574555866a82cb1b74116871882ab10c43b14085838e0ce4271810b010a1d840b285a30c26019c062834d0a4e09fc22c8406818b019c19d833909c613a41ce882d0dfa0554062416589ce16bc42388270a6a046c24b8164810b071c2958a4d132a168c0338520802f25bc02b81f10e32071c00b823d0e6a0cdc36e88ef06920e541ce894701ae06fc3af82650c4602141e1891084cb042c13f89f9003600643a981730dfa20b43bb85a90ec62044214886a837f0cdc52f8289037e188a00bc0570dba07c44b783370e32005c39a84fb0182168c37d875f045b10943b084310a561d8a0dfc08714de2442060c5af108e2a4c327401791de0e541ce894703e20cdc38c80170b46035c0e3882d00ce030437e40d787ee035a060c4ff069221cc3b1852b0ec2219c0ea82e70c45005e19b834903e21c642d781bf0c9e1d8403e886705360d9c0ea83c30c46030400b809280cf086c4a0405783e2015c03342138ca2145a02bc05703e2166411981f100ae166440285c50b8e16bc2d286fb122e26bc21285f682cb10ac543405783e2015c033c6d912de0ae437583ab0db208cc33886df0dca036440288f90b8a171c2e685af108e169430689cf089214d403f84f709f2061440680e70a9a1c742f4838b062e0f3a02bc06712de059402b83fd09f608cc288866b12ce14c406c894511f21f2c09284290f91015e28181c7046608b406c880511f214442e285c7004a048409286110cd616bc2d289cf0df6084c1a38381072a0e742138265091a015a213c3af0756020c3b886290ae509962998535079e0f3427b84f9092e0c14132807f06da129c3b4877d084e1de2132caaf12d21f22109c21b0a0613a419c833b0f4a031610680c5042508b60e382330f06201438480d90b8a0eac52688a30e1e1094466416580ce07c439383ab04ca2ab406c844b0b8e172c2e6857f0c1a126c39684290e5e06bc2d280d9155a140c11687210e3619e4164896b02ca0c7c37c83cf04360e041c2838b0a4a17a422c84c289371c9c1d58aad01b2112c2e5857f0b8e1694281822d0e421c6c33c82c912d605940d686f9043621cc397849d1309112e2818ae904ce1be40d7821b10e61cba132c72707562bb437c82650e5a1c9c1d580d909490996132865f07f9099628183ab043621cc39780d904c906fe2d78a4d121206fa1fac2331529019e0f8896f00ce0ae6119833701b2098c2e285af139e01f41b4836711de0d241ba83c3009e03040498017057200ea173c019003605ca14dc3f501ad019e06c87210e3619e419b85790c36019c556829b0e56042c173872d08521cbc0d782670b8e169447781d914e207144ff42e782160f8c42d840285370cdc52f829b14e223ba14dc50307de1a5406b8a6880cf19e4390871b0af2190406c82630b8e17342d282c908961cb4214872f035e12941d183a7075e20cc14d871f114e0c6424d84a112aa17a42a982e70066019a252c8a302161094395444b8e3619e413185c70b4a0b242ca85c50b761c842bc866b066e10542f383a31066244414f89f90c5e039448e80d707fa13ec0e4898103fe14c4252844a81af074c06b491d87ee29c41a345e795da228c29982650df2042c27d897d0dce0ff2253c91d094e179c31983170aad166633c871b0e421664398496f92de1d624cbc7650dfa28e428b452b8a562bca4b7c96f0dd124ee49d8a010a6125be5758233100a171c2d285c50b5e245c37d87bd084a1eea062c0c5014109960d7849d12de0992295c52b132e135c4654997893a254c29588450fed199611985110cd6174a295c5b30cca16d42b881250a56254a4a2c4fb0466071c3c1899715ba251424d85c5020216bc2dd897903c6) (ReplayFast.packedGroup 6 0x25dc40883390e961012095c25d0a52005c16583ab02160f8c34e873102560e641fe834709f60ccc1d643ab8d3a1cba165c233155a1cbc095c7310a060e644008347090a11dc19c8962814f0974021806703e214a400b89ed014e1b9433886df0dea1b6436b823309f20ff44ba82b90cd5029e4f6810b035e219456e8a6d0e621be44ed83fc80cf010c0fb80430102019c377812b0fb6029c21487dc814f1e8c3bc869f0a5206bc0f8872b14ce199405388b7090620d43e385c7088a11a41d882c18b4a0b2a095c6ef04ba10540f88a7e80cf010c160812b085207c4378872d0d461e9c033412b87561b9433886df0de60274455865d03e204ac15c43ab8216163c3d586a700ce0dc60f8872e8583010c04081f106e202a636c8233014e1bac16085c50ca2098c05485c086e3010c0f883e302160c0c1d5837104de0d521d5c043010207c411a83ab068d08d633c871b060613bc11a43ab8cf21c6c181810b09bd020602181f10e4a020421287bd03ee1ba421888650f7d02060f887250f7602041a9c1f70dd1020611986fb0b461ff42d785c9122e1ef4214879f0f7d019e27782330df6019c28885a30cba19ac2d78a370942193a021c0430d6610dc040421388621b42032c5c500c9020604086d300861acc3668213085a1b3a109c6c703de1adc11986c30d7a084c36583f50d920eac1a986d101b22b6c45186b9021a14d435a43538756071c119849d115e19ac33385b90ae2193c508807f06a6257c0f143f58a522af436d42138d8e07bc35b8233073217c442c86c9087e10f436086d113da14ac35a84fb04361ae2040c0430d66020421b86cc814f13bc19b88ef07ea0e04109408180861acc04084bd011b10f4368408183de1aca021c25d027219dc36981f9008610c436884090d96020421286ce810306bc24e8acb114e1daa021c4090d9604e436386cd124a010c21486d1035e2b7435c81d101020e741ca8ad113fe036419b82670d9217dc1d586b51146086c49440818d9a04e4492804308521b440d784090d961b1c36186bd0cda03642bc82670c36171c2d2834d03b209fc51640438d9a04e449284090d96076c36386c30d7a19b429486cf07c6029c1ca80d90af2020430d86270c8224cc20182df0aea1b4421d86c1053e010c04686c88aeb127449b8abf023e0a0a053c0a70d8d102636383990aea10c421286d10d9e21a435c81d10a06147c204848b08f620ec56845758d8e0e642f881390d861af433686cd124a029c36784290da215e456e861b0c821ae410d86b50bee04be097857d0ae9029e3668139124a17c436186bd0cda0d1c271851f08b224cc550861b0d72173c2d6859f04361ad416481a3034a05a44b580a704bd023619b808c8cef19dc212867708621b4438e876b886a1b0238ec6cf09de1b0c35e866d0896127418ec1af1092117423485790c8219742628737063a287233bc6c70cee04e436186bd0cda1b34492858f0da210a436783e3068e137e19984ef0af2186c32e84df08021cdc51b846f130d19de27786c30d7a19b411ac381046a145a2c7c4ef1046118c26d858f1155197e0ad81c30c2b115c0c981368bf3238440045f7835e179c21586c08be3148c29384e30cee1dfa095c5290466299c36c812b085a1cb22f3c4670212171c2e485cb10ea16342bf840702860ab4263431b8d920c6c36045d3804e009420e45a78012004c13e4599821618522c2c2ed05de149a062c0c51275078e0f187f887070e0c2fc4561821623d22afc4fd0a450bd61f888d085270e64558418b85ea0a4a099c18b026515560508a40864312fc26282db0641152e0d980d581aa099a29ac4870dcd113e22783f8897b13bc23188ab0ca2211c4bd865d0cda1af435b82330573173c2d6826104c606cc0d082b88257127423184ef1156279c51f84bd0ca206cc0d082ff0c3a211c49b8531004a039c119812a8a5b1f94241872c8a57254c42288ba89f3140c10d86e709f211fc291839312ed149636687dd0fb607c4432872a825f068c083813d004a22dc4bf89a70abe161409744f98736124429344c3846629ea250c6fb0b4616bc5548121046629ec2998531035a02ec49e430386061282253c7f508391296137827507fd128633287208937009c010802513a60502095c5610255112e0d7895688930e6c28f443383522232213c27104ea106220bc11f0aa90fb6248894687171244292436185ba0b8c20342e794c6203200bc1f1002e1f6417381f70e661bdc1b087eb085210ec21887e7053e1e6c3f08367945e1bec03e85a31096187457787ce86c31bdc3998767038e06bc06c82670b8e169437d87e106c210d43cd4361835e036413385c50b5e1e2435782a3084a1f9c14f81251496078446a87ce86ab21f44064317824a1e2a188c0330a95026e2e785ad04ce0b2404d42e7802e1f0a160c4ef046616bc42382c10c9e0d542e942c1838e08cc2d78847037a2aa420b853080cb09841318acf00ca0ae606781648537127430e8847141109961f78ab4845b0ce44fe401783ee005a0b2c5670aa628cc160415588ce0c643b540c5860a0c0c29a4085893a2582033c1af08c6120a00bc0170eba1bb40f8872900ce1f4c39486ed0eba10a45458233084a29ec3e8406784661a6c3ba87a1122e16c42d785a50b8a15d202bc4310fa9005e02b86dd002e)) (q (ReplayFast.packedGroup 6 0x251a23ac4fb08e91d5e38c869d0ebd1d0e247847d128d0d7e14b835e8e77102c146840d0a0a12d429f818d08ad1c7609289cd083e189c2dc859103c204f403f856a8bc307ac1f686dd0ec61c64218842908761d7c3b0875302161bec1f185a30b5218742ad881114350fb60fb86ba827f293c480813e848b11fc1f6417d852e04940e3835f03b201fc2d185ab0b5218742f0855b083a107c476817d07d217da121c297024a071c0ec85a30b5216bc30e855b11961074460824504860fac4a1471787c6292449946db802e1aea362c46b0a3519f6278845f0a2519de284820d075614fa299c2070a45126628186c4846b145428b82e3046a0afa120c1070467071c092873a816f090410080b70a65030e06189eb1475081e1ca8ad882d707bc296415d893208ca0adc5071171045e39b826104c6033c37040ef839220aa061c3b71571006e3b384fd027203f4290899311120e744a3801b0dfa26240778761022a030c09e858b0b4a1aec0f8890b0e3103be35f846d01de03ce103818d02b9030e1f784fd0236049438c80f309d20cec10f824f018614fc0ad815e81e72a0410f401b93261d9c444839d128e1a0c00d875f13c20cec428401b8ece264c444839d128e03cc27e852102d61afc3b0821b0e6a072409c80fd07f6045c0ec801b0b46187433b84970cd519de495834881e713f4290816b0d7e1d8410d8735039203f408880f30ebe115c24b81d90b461874335caf10ccf1c640f5c1f10d75030e0f58251018514c603189b4847f08fc0ff81830a611996247847d0021194e291852114ea0e5423d89468bff118c46245f9858a0b4424940ff834e03fa2d0c2270b410dfe283837e817702ec32745f7860a29ac25440f9801e03e410ac31d04290ec627e821b076117d610d86e70a460e544c845f18bfe189c4fb45e783aa09da2d3c4f507f9163e1c688d68af3089c47f8821100915d621d8431011f10a414f808e8a5b10fc21b8abd011d13ce2f484f30cf914ae086880c8a4b278c13144f989960f621e2c991129611dc388437b86f60f1226fc9d104c1130e0ce8260897b215413144a1852e27c2224c4850891126e2d7861d0fed0ec612881d10761120e541847b0f5911760e381c90e2d11564c6894908ee1f72225c0bf04b5102621f81f8880b232c4e4895087eb0e6c248888887cb1d0c1138728876314fc291837914ea1484226834a875711540c784b886970b4c00885a681ff042409e40eb81fe047c07543278a8214fc1dd8a72863b0df442f41cf839e052445243038016000c31d428189c613fc1a54235888a08ce1f4841882570a042378a2081530a441a64081835a0352033c01b04ed010e02181f700ce020402180a903e204ac21286f0825710c412e8529002e04ac21a84250f4e1df439687e30f2a08cc0d788b710b217142e487c90b5e1634413864f00fe0c440a180fd020e1c3c24688010eae2aec209412b825610943f1412b835e04ac1818381046a22dc41085c0825704ac181c4250fc904ae0958425060606bc351877d0e5a14b433288b708ba11a41d8829b8582171a095c8ef084a1f22054c0430102019c294825d002e02a40f8843510b210c409586d90dc61bac3798233052e0a6c2e282630fde033436b848d100213fc28088dc82570fec18e872f0466245c2d885a502550c76432886907fa140c400848b08f608b44b140a98086019c05486f503e21cc443284310fd102a60218081063a07c4054431d8086019c0f8831d08620c0c3c08a8e863b0c0c277849d035e2194225849b0e3610d418e871e825f0ce4146834c81670d1420584ea814f068c083813d0b12162c30e85a5083a136c0ec40678086029c03381f70ddd019e0538043010214a412e801700ce1f7c0f88a670e560e6405987db085210ac3ee81af0f3e17142e585af0afe209c08d88e1073220041a3845909ce0cdc25f829d124102ce0218081014e14a412e801700ce1f7c0f8872b038e299c1cc841510ca245c29285b10b7a02cc1fe84fb040204bc24385f8825f071c38680a3103504ae0e38399105a25f42fc40b38a06200423b822d1291029e02181f700860204033852904ba005c05381f101661bd436c86f1046610a4379812b073208b42fa88e1111628f4400412b8dae23343ff87ee816704ac085852904ba005c09783fd155a13ec0e4880f0b4616bc2dd8653040207fc1fa84290fca1cb41cc88270c9e02cc08e810b101e168c2d788cf08521e9c3fe85c90b52156c0e4897907560f9416588870286033418883270f290fd60e4810b101e168c2dd81ff040216bc32985a90ab625e43f487ab0e5e1f8c1cc88270c9e233c215811d01661e5c1d583e50622050c165c1a3035a2942097c10b0a52097400b82cb08521f943d3877d0e5a140c42c8233038e1bec40087c90b4616a422c84870b5e1674097870e8597042c3f487ab0f021cbc1cc85030466071c37d88010a460d1c2d185a908b2086c19b85af0b3a1c443e5812f8c9e069403f8ae48257042c12e8529002e2b741fe81af098606bc390871b0cf21cb439883990a0610ac291871f043615e437c861b0c82179c09740a780ce010c040852904ba005c1f181f1014e04ac37986f50db20e6416583f5100227d429143f5873223821d5c3ad06660d1a165c39909f2140c4668801101a116424284770b52) (q (ReplayFast.packedGroup 6 0xca62a68ae281871ef415587d307321b3c0618503008607dc3f380ed10020ca41a38441067211241ff432985561f4c2188a8307cd030e1da816304ba1b3c15587d3008607c43f388e303ee0ca423980c3043e1012061c0c3088111ce10f852081870aac3e9847b0186120a1dac0430fce0aac3e9870f0b3211cc23f8491076911ce02187e709fa0aac23987d28b33010c3f384fd05561f4c387848708e720043de42ab8d9e0aac30a4451844a29ea155c6cf0b320f1c23980170a1211443f184090de21d840d782ab0702160406c85c70b9617342d2857f0c1a1bec3ed84350f2a0c6445389d7079d166620486f10d9e0aac1c084510fc61d1c2db87e5110219742e7862f0b32194e113879e8c5f1b3c30ac1f10e5916de3a386cf0b320f1c36781c908121bc415584510fc6097402181af002e238c2f3872d044e098453d85c50b961f6c2d7857f03be01f43de8395086a0a7c3ca884b0b6e2afa2f3c1f10d9d16de24b8a448adf20ac08684670add16660fa87608b2f087452d42ab8d9e0f1c3de88ef069a23841a384e9067207d400b85970fca222c28f8a45089a0aaa2cbc1f50ec207c439687bd068e0ce4274834d04fe2384448883108a21f8c3d3877d0d4607dc37881af14aa1f6c50f80a9051a1e54301831911d21164235870f0222055c30a892c8b2b2b0446b458f81b2163a2c0c1af061515662358a268a1b140c10c852288a31144251c76108e707d4367445391d61564416445188a210c43ed445188121bc421d879501b21e9c3be810b0d9e07c4396880d0b521ff42ad85c908a21c3c0d188f7027a097c118831088a3010c3f387bd08121bc4085843b0f2a1b3c0f8872d101a1ff42e484bb100a042c40687fd0cae17243d3877d0d4608c411782270e8e14242fa87e5146e1cdc095808110b910260fb86ce880b11242af852107260ffe23b8aa287cf11ec1dac0c315450d0e04c8372867f1d84284833d80861f9a191c50d0a162a8a132c345133a099419c8322865307d40f8876100861f9c01b87bc854316b4164428b88c60ffa143c33d06ca0ed41de8016810f0cfc043836884d30e3436240f181e2128a127c4fb0402229404b87728387245c459888082ff0a5c20240f188e221fa03bc5b500ee16da06aca4f103a22b202fc40108b613041f3805f00cf26940a7406583c2077405c80828073286439b819910ba1b8406a4037887603b40328037086a10ac204817f049e0a840338a3b050e141415b853f0a82190c22983bb065200e41ea8093057a2714421403781da019421f8435085600dc033c6a90d421ab433d86730d4a118c4cc4037947607d42158435087e0a1c28282b7112a14fc2a08723026e125c22983bb0652016c1c083d5006e09fc145834309d6019c07881c30bcd03c621f892507ea168c2d4861d102211443668a7d08060f8c3f1406793e603c40334037885614fc1d5849706922a34274833b006e09a413e83fd01f603f41fa85a30ffa187432b888108a31f7c39886f515e21f921fac45d03b10a1e143834d0caa0d241cb84e906950a1e145828715490ade28289b884d313ac19d89d88367142433b853f0a8207541d5831d041504c60ea80a10415019621a80ed026205fc2158131049e089403287df0e621bd434e87e480cb089413486d90dd619cc37786710de61b9436f86dd0de202740e3806503be01fc0f1805d03661ea446383fc80cb16c42d785a500c909a613482b70fba1cac3ed83cb8f3e0aee40b8916856f0adc397869d0fc50ade231859884d31d5c3b0424f93760cdc15b834882630894126843f085610d40fa845d02621cbc395872d0db21cc42318a9e82631acc367869d0d9903b64718399079621641168347069a13a419d8287055603b4400852307ea113429e853f0776093c048826907320d341458289068e0cec15d81308613046c41342bb801a0e641a68289068e13a4448840902fe0aec04981150322190a0bfc1f7081104c62c080150ba217f413c862f005a2adc54d860281db238c4008399069a0a2c1a3833b0bde0f2c3f588e3050e13a41558443051209fc199889110b2116423f8451089a04c43b3871501ca1f843c486af02fe03b43f3417f821a06a426c86130c3618742d6859f02ce03bc0008597029e127c0bf893482631c543f0827f11c6148c10c810d0e9a072407687e707c6136430988a1037903b638a87e1021a03b407d811b0262101c37b861b0b2203fa076c11501da0c22191c48b05c109a61358269064614fc22682e087eb0e641fa847f05c1091612286fc87970e644718801089211dc11682e185a6004c00480110b010aae116834a850311cc0b482e1080d053646287b109b61cfa091c49f0246107a06bc125052e01fc20f8a630c4e154c2c88089806606c40a0401b80360e64140851f0ca6122c3bb401b886a109414f8761086e1b743a985e10eba1b6c2948ac51522194c0f58719024a1ddc00d89931112251c1c088291566099413f87a506d20d9439d83a300fa0fbc22186dd0e32049418c86830d021d543a781f9038e297c043808903c2188c02d85b10b6a16dc07280d701ee01742d285bd0ab615c43068735043e115c0b18497083e106c26982c90b2a26b40ff8201029a028c0cf83cb055605023d2c75d0eb60db414b8a45092e107c5028a568eef11ec206851d116a) (ReplayFast.packedGroup 6 0xffc09288d91196123401885b10b6a16bc44489930b7a156c2b885c505261e2c44383ef01fa03342098829158e024c03c81d702ae115c24b841b09a62b9a0bec15b03ee1bb40f8872903ea1d7434d87750f4203b43eb837f146a10d41f2815f8d3a1f420adc43b0fa903b61078231045e026c32e8a190e6e066414d8038813716b404d82c915c5018e0fb86d0806b04940e381e1122e02e446189b502f6018c01a40d78ec607d436840c3873a0e544c7400380062782037c00304f9016e00181b680b3000c13b4055800609ea026c003058500be001806e805b000c12b402b80061ea2014c0030371007e001805a802f0bcc1a64015800618ec12e82c3059a0b3c29480170c1e0f1c006c29305c1002e40383688007002c001800d0c7607dc0068003001618ec0058003001a00b40fa8623003e10bc2f5815b02be0134017802906fe10d421d85fd002a0cc41f1810b057a0c5c13f83d0803f002c0068003003e18ec006800b0006010c0fa8622803f002c006800300aa005406182ab005618142f5802d0c8a057c00f82c5086217f4085817c80ab0034005800300b218f4076805480b30034005800300b2015602a862280b30034001800b005a191418c80c3055617ac0af8043035e035c2f788e313be125c55f80590c7e298430688bc805700bc015884a85570034001800b005a1914017802b055503b60068003001600b432283190bd6030c0af802f005606bc06b82670b92172c2c6857f157e131c2228463082a04944df808901da0aae1b6884b0c0903b606b82670b9a18340068003001600b4322802f0d0e007c2ca838914160e8c41983a50c09035e0068003001600b406c8644805b0034001800b005a07dc31d402d801a000c005802d00ab07d431d4053834e0902016c003001a002c2f5802d085e10ec00a837f000600340058623008617ac016842f086a17f402a8053009a035c31e80ed0e71035e0d7815f08c61582016c15f001a002c0018623008617bc1558605088200540168415052e04940e3831d0796089406b853f03c2125c4e540d7863a057c0e3829700860034001800b0bde1a1c347801f044a089c117853f092e035c38e402d801a002c001862308820a8c0ad804d065e010c2f782ab0c0a0154029802f005a0b2c21482d3076e0f641c887388883003400580030c46010c2f782ab0c0a10c416282cb0bf910561f986a0875710541d5442d882a197a215c415089d00de236803688532adc01b44258d7e00da211c86f006d10864418036881312dc01b4405896600da1ffc41508810fe6210803687e7109401b43e7885a00da1bfc42b006d04de20a8136867f105425c433d884600da193c4af006d0c8e20a83f886070fcc01b429f882a0a7a162c429006d056e00680030016183c0ad82f305ee0d320adc303058a1aa40af81c70646056c3568327084a1a82193c10b0bfd056e00680030016056c31180430bde13f428f839d0c1d0c8e16286a9001a002c001815b0c4600dc18e8055058e12e402185ef02be262c1e5431d801a000c00580430bde057c284867f0577089c15d8652858b0b14358804302b61a0a162c2c502b707d40ad42c5858a10ec34642c5887a10a401b8673063a0b1421886a0858b003400580030c460b14307815f00a600bc015884b038e1a641e08a6102fd0c76155869908621a84214803708761a3416583038ce607dc33742cb82be2bbc5558626855700bc015855082bf003418181f10cf5056e006830281870034001800b0c1d00de25184090de2056c3ed80c30fca00dc3a387a70efa1a8c2f384310e5a1f8c113820e82b70fec06187e5006e1d1c27a81c90d9e1e9c35184090de208dc54b814d0b461ff422f85af0b7617240f880ad04521cb41138a7b104e07fc08e82ca816711c4229403782b600dc3968251067900de0ad822504ba030c01b82230fca1e9c3be86a50d46010c3f382550f5202cc0af87e281670aac3e986cf01c21a940dc832b01661c0448a853b076e248c551415b8d9e0aac3e986a502b6010c3f38509064e28ec29f80e1095a1c0455183970f790b0618e869082b71f8c31780c30fca1e9c3be86a302b6057e0af820f8a221e7c32e85c704131cdc50c81990581056e06187e50f4e1df4351815b0b8e169440f8737143206642f482c902bf1024378415b845e08c406187e50f4e1df435180390cba16b420486f1059202042a94037806e1ef2050c5090a7e1504050815f041a082c0ea831c8143003c0e9831d041d00de01b870f0142056c02187e71062142429f8541063a082c10780f702bd06ce08684710299056e05082ab0fa60e041cb839106462a8c06187e50d9e010c0f881f70fce1cb4378853f038e20b425687fd0fc6195c36240a180861f9c128872d038e1b3c112878303ee1bc201bc25d006e0aac3e987bd072e0cfc147815b058a010c3f3883104aa180c05081d31125056e3de825d05561f4c1cb833f12620a3c418860281670384458403786461b3c15587d300861f9c3de81f103ee1cb401b86f102b611040d9839106720edc1bf8a3b041202ca0d9c7e3035e0c8c36782ab0fa61a94551847d02b20fbc22b8497096a190c0d982250a7614441ee86411271056e15587d306461a940ad8aa3095a26a429f83bb0f5206e4195891282b70e440ad83b709f10ed62d688750add))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5454883f3086a1c0c18c840f11120e0406c8581103217341ec8a60881f11ec20688bf0f0d09960fb86d70412133c259830901ea02a4206840f04ca17421b1c6b502fa1ad40f886f903ee1b5c37f867500861c5402b870d07e610d409282bb0796017c38183fd044a08bc11885090a7e125c1b183df0e120a5c20f86270c3e173c40f803886c72afc32085cf14c612ba0bec1f50df903de104834681eb147407a85a910221c3422c8a0f04fe0d3438340f58e1a1bec37c81f10d6903ce28e84ff05a200dc20284250a7a032c07980f7001e108c07a842906c615141048340808301040e6817c885710ac2754567853a0cf2219c467115a21dc21945578132025c1dc420389b6134c10041fd83fa135c1014553830a12a22a8c7bf0f761f04231838d0a3515161ba82d28a630cdc21742b385be0b6c15945118e6e0f5206ec0e101ba007a02ac33b00a9112e1ef853d00e2112c16744f982c6087a279c53d0a82112e016802b032a112a072c51b02c20e042a680e5068e20c40548054817f02fc00f445588aa14ac1e244cf841220c225cc033035a23da25bc1ad136d0dee3f688e3041212dc1bd84cf0a3d073e0a6845f0b4a207c0ec8689039d0dee3f682a311c61f0c10484b70a3e0d1c1778337065e013c1bd8070896f08241a382cb059a0ce419b89e8837707d436a40e9871a213441740e781d2039c0dd44b38412147a257c9d51452078c0ce822f04c1013602685a08947128c3e088e3095d128e3e184a30e821424257c7250f86056c34e84971315128e02b810b0d260724241872502b61bec34e8125153e11142d4823b0472156c2fb85311185120e0f886c688e7298c0f1446d895a26a413e842086f30de432544538586093c325444f827a2404527444981320f52220c25904fa1502217c27706c9108601484d0882b037c071801e87cb089434e43df84ee150202fc05f10190b8e1718445057d0f762ea824887b7095c15e896287b30e8c30683ce87af006c3ac43978a9a078a1c8c80900860e441cb875884871b0433686bd0d6e090c36441cf839e13ca04dc1cf013505f60e7817c806b073c01a4329839e0ca2121c1cf048508d60e782348073073c01c4117839e045a1eac1cf0ff50ae60e782b88623073c1884165839e05921e8c1cf15c50f1e0e78a168787073c44d43c1839e2702123c1cf048d0eee0e789ac8773073c42e42bf839e0afa1dbc1cf0af50e7e0e785ec8737073c2ab4211839e08421ccc1cf0acd012e0e7804a8493073c2f441e3839e154a087c1cf021d05860e7866081f7073c2b54095839e092203dc1cf03c501362d885a5101d00562dd85af113a08f40b0807d040207fc08d8095028a03ec03d804c8013251c0088013001200521cbc391072707d4363439189fe14045614331877a1b22196c25705950cae1318257059901c6167807105990c9e13b89a8864b214c125431d84ee14f2184c2090a4502ce08380b2847f13ec11f40b789f602da182c3c7073d0c061e3832c85ff0f1c1e142d3878e0f02018c3dd00610b3e1ed8030859b0f6401842cb87be00c2070c0e10061038e071803081bb037401840df81be00c2161c39300610af61c8803085570cac018429b87ae00c2149c3d5006109f61dd803084f70edc0184277877200c2131c3250061095e1cb8030849f0e6c0184209873200c20f0c8590061073e36181cf04121ebc0f083f30f4507860f086e5039e0b1402b87aa841307d43aa81f10e42071c0f086e5039e0c141bf82c50f1a1eac0d783f30f46042c3ce820912b200c2104c1e10dca06bc02187b309fa0c1417f880103b211642d4857f098107861f381cf8d86073c0fb86e4839f1b0c182830105fe073c3aa81f10e42049420f86270c3a16b431a86fb0f4610c43d581af0989073e0fa86c282b71bec4b68af081db0f9c16283f30dee1fac02b87e0819f0cdc03c8421148500c60678031058a1f52067c0310faa10c40e786ed0fa2033c3c8829f0216078439481c7145e01f40768aef142a189a076c7b910961f12067c03102b5015e231810b029900c60188056813703b42e38229019e026c32e8038806300c40f0872881db207c1044031839e1bb401887a10eea1a6c076422b8c6212a2107c497067907860f886ca839f07dc36541b9864e14f20dbc74b080d05f60e7824e819f08ac067826282bf063412d411d88f62222057c1a7026902961128308806300c43dc4067820e242c02fc57d062d00c6018804300af1d740fa86ca80631f5c36587d903ea07dc0f8875d0dda1ca40e380310e16068c08380a503f6017c3ea8057058a1f444d5882a80bf041c0e3869b0f42019c1128231045e2b2424b805f0fa20fcc092878b127e162a02fc107034620ac23385a90b3a20442bf854500be05a2033c1070346071c34d87a102be0fcc3e8882b08ce168c2d487fd0b5e156c2ce88110b92209c32789a10a8a069422d825f024202bc03340a5820e068c39481c707fa0f9408e815f07e61f4411b84670b4616a43fe87b10b7616742e4820102d20294443415f824a232c430878a806307c439481f70dda07d43ae8a3507ca00c408ec7d500ae057c16240318fb205f40f881f50eba28d41f283fd0e5207dc376869b0eea1e840d7803107e61f4411b85a30ffa16bc2e48827119e221c08e8328806306bc25d81c711c6) (ReplayFast.packedGroup 6 0x13b4271866d0d7a07cc3598109003a06da047c0c501e6010427e86d507221b34363810d03e610ec359808f04860b12062c77f092213fc1e688d2808307b402040bf843a165c2994041808202fc16286d0817f1aec02188e30daa01040f786b3002a0dfc05bc6c101330c640d780d90b02172c2e6857f0c1a2afc454849708b214f428f80718746225a020c04103da1aea020c0710d9a010c47186d5008207bc359809904a21d242a08497095a1b1c21d82070d82147c22c84850e2e2b4414b8330813301c436681ef0d66010c471825d00821ae455084590a42147c10f80430daa108c20d8ac880e310c4020c04103da1aec02186d50da207bc35986cd124a01c4079846708662a8424b874907f901c60f686bb00861b5436881ef0d6606bc00a83b10d721dec11b40418ed607b435d80430daa1b440f786b3035e0054151829f00822b2424b8958808300540f686bb0086238c36a81ef0d6606bc112825903d2098426785cb0afe229c24b853d0a8a212c363403f89421b2201bc4670edd00760e686130c3616ec423859f040202dc11f8041013203140d58168802b005435d80430daa238c00e80f306b2147c23f849115a209ec2a0853d059e01c40ca80be803b005435d804311c61b54363820909660074548811d081a22fc568401d802a1aec02188e30d8e12cc10481630daa06e436685f9003a0dfc1f38347066e0a740fc803715a2222c1a6401d83721b4400e81ef15361ada00ec0150d76010c36388e30966116410481b90d661aec02188e30daa1b440fc8aa115320d1c1fe81c5067609443a485410756085200ac35903da1adc169837f042609ac1f381c70d9a14342af85270a461ae436a84e109ca138c276877f0b0a0bec1798491059603cc08a80e301de00fc2d1801d00290b4e109826b0d9a07b435b81b90da20d6428685270a461ae43bf81cd09221142135c2d907b20c1a109c21d01e607b410c86b90d6e06e436881f30d66041c0d3805306fe0fcc36086cd08ce03bc2d4855b102215fc05788f708020b4c08d82ad0d8e0f8413f84c10412280c20341b983721b5402186bb06b2084c10c86b903da07cc13586b70d6608f416282cb0d3a098c366877f0901084e1ac8527090a1dfc10941b9887213f40dc4439890a11dc568822d0d8d108e27e8487084606e2183c2c3060d108e24384fd0a52222421d82c5053e1b1c103899313060d8a20dc4ad079b081c363435984121b1a183c24f15a10a9e2428ad084270c2436341b989661b1a046c463011902ce1d180430daa03640f786b70af229841fe88050a4a14242e283590a7a06e430e8497111d02b61c680d904ba1acc10986d1016602b20e7c38d01b2073a109c1af0632118c473413b8276084a0e7c84f079a13543038119060d04ee16d86c70d7603640d78267071a173430680ad0ed60a8c1b683190d920f3c1d18833053e0fca06dc66d0d7a118c28d88570cba06bc35981ef02ca1ada059c0430daa143c33686bd087610c421e86c1058a1b34359836d053e0f8c364833710660efc1de83a3068e0c14085812b01660bdc17681cf01e6187c3048421079e125c1538418815b1aec09d86d1015a036a09dc6bb01b219b435e813b0cba196c2e7860d0b1e1b0413381af0d6607bc35b816508721b3209dc6bb071a146c23186cd01b204ec16dc4370d6504ee0d785950ed502b6112838d01b2010c36a866d0d7a10c421e82c50d9a1acc1f180ad0746213c1e684ed0c0e1844304853f0c3a173c2d6881f092e106c133813b078502b602186d5087a1acc112838d0cda1af42a084ed0a12145c05686b881b70e3406c86bd100a12f42e285c70b9a0e8c30e881f0c1a146c1e982db0ba21b4421d84310d820b1436680db053e19f44198a47084517461c6851b0b1e118c36084350d9916de3ef84370de9112e13b844a8b330e74444457d89fe1134290457b85862b322b9c7e100861d7a2b7c11101e515ae4d8880e8ac71dec406451d86721d0c414449b8b120502187c5410a7a29840ca849701ba00c418784c5093618d2214c5af0c3a107c20e849713161fd20f3c27b057a01c40168540806f00dc0f38428842f085c07944df871a2792267c88908b2137c454446d88f211b2023c0470ac60e7a257c45908ce12a637380f285732b3c15c85c488a32a6407943dd843a03ca142c26f07ba0a12212c54d00fe078a004c4b309fe140400488e2874f0e9c4fd442387c6174c4a78419030a253425485f70c560ea41db4363895a0d8c4d440658c5215cc032408b81161aea207c95d0eb5101e14e820e87b313fc529437d88ce0b4e0868406818f0df406382d281830cdc06042b98c3a16bc3f98129045e1fd20efc23103bd05962d685cf0572152c567823102c9074e1f881d309d50d8e29f80cb05a50d561d1830685b30e442914265903e066439b82c914320922072c81f01c908a61ce851e815b0724328865d0b76173c2d680ad0452020416481e282fb076451882d9144903d609288f081e71c1c35a80f30e220b14218817d0e1a0f8c0f886f903ee1b5c0218715119a056c34e8355092e089413f86550a7d03ce35a81f10df207dc36b84bb06c61c4c0fa86fd1312010c38a88e304ca0f6438688cd01e6116407a88f514ee124c228803681e7238c38a85211112264c1ce878700be03ca1ecc1c70086)) (q (ReplayFast.packedGroup 6 0x1ba429487bb007a128c162403d83e200b601686c6805f041c0ec87fd0b922b82016c02f03de00b421d80090976012c2f086c1060a1b4c05686cc805f10ec36080090aea1b241b684bb0096178406c802d0da60c1436680ad01660234074402d8d8e08b4363802d054e00ba016c02d07fa1b1c27e8009095a0d8c3a485748063010435b402d808200b2017c52913261664568402d80121b1c218857508460b14366820711121164553821c801310ec00484310d9a012c0188139001207e4162803d04a20ff4550802d002a11c4369402d809600c400482c5007a04e40fc825904a20ff401682ab0d8e2a8422c83d9080e00bc29d81e706562b4201ec03d001200fe21886cc807b249c004803107c6042c01783df0a7e150424b84b104f609f400f82ab00de2b4401e83fd046e2a842d184590c3a106414b87b704ae00fa01ec927009600c4004802f07be14fc2a0813903f2074401e804b006204e400481f903a2249c017854107f613ac07c8322807b09ec13e806f0962007c155849700620024017810b02720d2c26684c9007e0a6c12b82f900ea0d04002803c807f0f8c165806b05fa09fc201803f0c2501be00486c0805f042c1f1829f09c613b42848507085e0ff411b8aa1075a168c2d4861d10221b0408583e308060b7c0178aaf0f6e095c1a3402f87c6174c14b8a4f0832047c22283c0801300c425d804b0bc207c4162829f00de002401783e30216033427184ed09fa142421783fd009a2a841d687270e3619e4398845f08de0cd406a8417073d0336493853f0a82125c258827b04fa037400f82ab059603340ad8962819b095c0ad8724805f00244938431005e14fc2a084b104f603745668263022a0b2a017c1f108621cac0e38009124e00c4162806f053e12ec02585e109c61424283842f07fa2b343e38227009a098c14b8107139a087c24b854304fa101a004c2c5086207c401882250012141428385390a6e0334566826302fe0b340178922819b03bc34e82cd04c6258a004c22500620b14037843103e2012c11580cd058e04a434e81530012135c22e802b01c20aac165838101e21cc4104872480132a7c22c84710e6200243924153806207c421882c500de089411580cd025226a413e84ad07b2088c1558293003e054c4958347035904a64d4827d064e12b43e3872b052e071c0928917085216d42d18571083a0f8441683d904460aac0948456845709ec29e84b101ba0b3c15e87bb035b14a425140cd844a0b1421881f10062033413189630d3a2b32066c2c5086207c401884bb009617840bf80cd01ba00bc0ca825309a20ff422e84590f5a2a7c10f86470e5505fe11282cb01de2b3408ac2570f7503be34e83db0e4901be162843103e200c425d804b0bc21a2c38f8793006b042c026803507fa125c28483e50a7d00c640582c5053e03bc0d681f103ee05fc36c86e9086214c43758031124e01bc29f8541045612c413d80dd065a25da037c507138625da018c06f006214142838539065625da018c1150456091c29e803109620372123c27b0a7625dc12b8685059600bc268422b8996098c29e827b12ed045636f84bb088626a408a83d905260d1a037c6df0976139c27484e306720cec123827d0a7601bc4bb8443022a0f6411182ab125604a60a9801e822b0a5c1f185290a56168c30e84290832049c094822a80df098c12b828f059601bc06e802f0322134408a821e848f0ce427184e913520cac1a541ad887a1aca0bfc1f708621bba0bdc431087a1bba077c66d03ee19c206ac29702160f8c527844f01aa04fc313861f0c4a06b40ce846f08be16b443a85e303b2100c26e8689055e0ecc1ad404b8876012c0fa86c08097012c218843880970e4c21982c50216097429484bb03ea11440e38125145e008c3648aef02fe113c09f807f0c4e05ec01985ad048e03bc025445183ea07b435b439383da07d41c9443383e610ca1c9c575072510e60fa86cc886707d4359442385a214141b1442180c61bca20dc3f702ae115a1c8c2bb0e490c1609d86d281b7036406d418f85a61c120c6c8ef060a0bc41a441898a0a2b0a0b6c18d0a7e06240c7816c831b06340c3816c837313fc1c840f3837203ca088c11101e5031606280f2817f02fc07944138a3a03ca0b1c1630bf1101e21080f287170e2c07943d988da03ca1e6cad501e50ec629a80f28723165c0794359893203ca198c74301e50cbe33280f283d307a407943078bea03ca050c16301410bee33480f285eb1ed4079416f82de03ca179c2f501e501460b180508007000c07942ed82c6262202dc05b01e500a601480f285b32454079417382e603ca0a9c15301e505660ac80f282af055c07942d388fe03ca135c47d01e5090e0b1849282e305c4079423f892203ca08ac163022905d60ba80f2844711e4079421f891203ca10ec48701e5086e24680f2842b086c0794113822603ca109c163044507a61fb892c838b00c416782ed065d06e61c88ad682a3054407941b7820a218a05dc0bd017505b60b680f2836b00543694065838e01920d5c0b908e505a62a683ba822303142098ad50222038e02a8348818b11f4247898e806b2bc408586270b72164401a408f821600d2025c04b0369007627f808f0da21b1c10383910d9a0314079846709fa1b5402086b70a061ae411e877f05aa) (q (ReplayFast.packedGroup 6 0x28dc532804681df1b1c3dd80ef0f1e04d600387bf03ee0dfc0f886e90e4a042c02f40ef800e1b1c0218045054604d409c87c109fa054c22c851f02b603bc0fb83ff0809056e021804509fa001c0ad87be82a7010c02284fd0546001c3df815b027f125c00387bf0f76010c02281f10e4a07dc37483ff035e1bec20484050b520374077857f10720b2a09cc0070f7e1b1c09c87ba826b04d400387bf0d8e1eec0a9813f02c3001c3df8043008a1db427e81f1063a1c940fb87b7038e1ba40d786fb0b4616a42d7855b003e209c18888f682a7001c3df8043008a1b1c0a987c109fa056e04c835282a7001c3df87bb00ae1ba40f780070a1e1c943df87bb0eda1a4c2a881650cb904d636380070f7e1eec09a813f8f8204e602b8352826b08940218045026a0ff41138aea826b2b2410a83590afa29dc1bc413384ee0112094c55f0ae5049e0c8825a823f13d40e48568822f09ac1e641158266115a087c4b3091611ec00640f9857a21c2078c1ff0402051c2ab40ef8412114a076c1a305da1d8a074c007084102ee02185e1063202ec06bc1f10e31035610488e1096502ee05d8036819b1cd406085a30df5030611e84fb108e030420740bb92e6242a059c00701ad020e02b86dc80ff041c18c8381061603642e285c90b9a153c2d7858d0c1a02bc1e780bb062101ae20688be808b1b5404181f70dee01ac00387eb008a071c3c486af00fe16042e285c70b9216bc2d2858d03b2040421a854907e61e6c0928917057202241188398810701ac00387eb008a1f840fb86f700fe29e42c0407f83ea1d9a03ac3d104cd01be2e48657159e066401c8231022d01ae03588df0ded01ae3e1806b000e1fac02287890d5e1b540fa876701da0ae41e582310096171c040803903c60a8432e406b80d606ec3b3406b8fda238c25980070fd60114035843707e6086c03386f680d71fb447184b3000e1fac02287e100d61bdc0fb83e7045a2a6c11f82d315a101ae3f688e30966116402281c706f62a7c1bf879a80c3194432e85af0b5a0192022c0450e65012e2d28264808b07c436a403f834e041c022403d846e0ff201ac3cd00a900660ca80dc800f006401f80190976001c36a80430bc207cc35982c507c6042c0f686b7024a1bec2d185a90c3a156c408843b083a26d420182a50d8100662188018805b04941f9401983ee10ec00c40298df61ff42e485a90ab6168c2d7882704be048447b80610731007e03f81de803307d400c8007097617842b980430dee1f0c02180070f360b1414f83668033001c25d81f50bc2010c0f887328013041c0264007805a10ec00484bb0096178401e81f108620b1414f803502f61cac3c9869f038e00641fe82270b42007c3e38075000e249a00fc5b50ae215b42d885bd024a14a41b6829706be01dc476841f083a01fc0374007805a00f40f880190096200c01a843b058a0a7c2188009066e021c41983bf00ea290c29d8539003e0b1c00381870602075c21584d0803300f401682c5006a05ec21881f10e5604940e3843b0f260a7c00484bb009617842848083119616d42ad80b304aa01dc3e3833700ea2a745218349003201ac014822302b205c203bc5b50ae20a5c03b89d7083d02ce01e802d058a00d40bd843103e21cac0e380831196049421d8793053e002402589270a8201d41d180770f8d020e01e802d058a00d40bd843103e21cac09287790d3e10ec3c9829f001212ec02585e1044a29841178231124e14fc1d1849700ea1f1c1b682970be210a42d685db11da0b9c0f14075866e0a1c477834905e22b3201ac02d058a07c40fb843b0976012c2f080750d161c7c01a86e280eb00f401682c507c610ec14f81f1001212ec02585e100ea02cc08580830e4e0cdc14388ef069209fc178840312c6186c49385cf0b5a08941fa80d9031a097c0d183b0810702cc08582c50976012c2f08a2f009a008c1fe85090d3a089411782310a7e020c24b857715e208443138591097102ce21d802d058a0a7c21881f103ee002402586d90dd60cdc419828711de212c54e8a4306920efc03e801905e225dc49382250c9e16c42d2852b00520b641118171060205644014075807a00b416281f103ee00241a7836d052e108c03a8a4f0c4e187c31285ad103e178c48380d50dbe19c436c80cd0a5602cc40686f5020a28ac087816081ab00b41628075149e187c43a86270b5a0f8c0f884bb00961784085844f027e08dc20181a300420ff413783b115560354398407580120d3c211836d005a0b140f88075019a0494074845908be1cc4538888881d3042c14b88ad153e1c5c30984dd08ba125c08c850906aa14f2066c02d058a10c40f881f70db203344868461102a14aa066c02d03ee07c436c81c7058a0f8c05986f508be28dc2788651037a0ccc30c4075805a07dc0f882c5015a02340128009069e108c14b836d07c610c403a810b121a02cc37a8383019a0ce44bb82d507a90336486810b021e1862059c21d045a16644bb4075805a07dc0f882c5015a023400484bb0a5201d2056c6df024a1c6a03ac025052e0f8c2a680750c5a22b4309861d015901d6012829706da0f8c2a680750c5a241c2fd8571015b154c20c408d824e047c36c407587aa0f1c2ee82b2807b00b40fb803c80df13b41f481ff030617da01ec431007901ae0d18134807b) (ReplayFast.packedGroup 6 0x184430481af034216bc08c85cf103e19c436c86df06ba00e2008c00901b2003c02083fb0f321f3437a836d035e16042ca85cf070a00441f9401383e201aa008c297035e0db42f286270c8212540ae88a905be0a12007c3f3000e01ac02184350f2e01043f48421035a05fc00483fb001e07c439781c7024a00bc03080270e7a189c00885a70025009e2d685b900c900460e3802f0022004e28b851507120b8c15f8447106d00460228509024a071c26984f1106e125c29f82250056232c47c805d0b5e034c2e284c30bed003e0218045000e0db414b838300220ff4284800e8023001c210817f039213d401780110c4e197411a4011800e10842dc85a106e1003e1b6800f0a820e8c0e7400f88420894128872f024a01dc48b40098022010c02280090a1210d41f9829f0082001c12e800f0f9614c41ef831d0896094c1d0833e801f003c021804500d60fcc0f8800700221cbc09281c7086a1e5c0d6817f0012142414b80a7085216242d182c901de03e40628013004e16d42b8841d083e0f8424b8111051a056422b4013806612da008c00f008601140048509086a01ac1f9829f03e201040d7801300221e143cc8731024a03bc29887cd052e10a42c485a30b8a022418b8101038e06bc16480270b6a15c409181e3065208c412f402782c2007c0f14011808601140f88509035e004c0fd81f7002206bc138827304ea1da438d80ad083a0f2c18784290c4a08941d182770b1218d42f1853f0ee2050424b835b05621312009c0270042009433c8429093500460d78043008a012c2e3861f0b1618dc3cf854b04ce0894058853f07be125c25f84c508d2004409282b9083e0504154856480231c7c04a8727052e048a007c0090086011403581f70082001c1fd825d0b6e108436f8671001e06a423582130142089413080ef01ca171a007c06b03ee07c436c81c7000e10841fd80410b6e19c436f800f03b21ff4037400f80d6010c02281f703e21b6421a86e3000e10841fd80410b6e0fcc14f86710dbe01bc31080ef0a62151c07386ea801301ac1f981f703e2010400383fb07fa117400485b708421b7c33886d9119201bc3fe85b3101e04d404685468013010c022806b03e2010421a83f301de0a7c298845d07fa001c007817f0fd206b43cb872f0f9613d4004804d044e168414b8101139a16c42de807f03fd003e03581f107fa0fcc00782bb0e35003e03581f100820fcc1fe800f00ce1cc433c809a801f03bc0078411022615bc071400f80820974021804500d603bc110800f01c2037407c818909e605b414d80490699003e0218045086a001c007804f04fa0712007c04100d6010c022843503e207dc1f980ef04ba001c110805904ae0af414f8531001e004427384e300aa045c3d6401184ba001c021804500d607c40fb8041086a0fcc077829f0a62088402c82bd04ae003c1fe8a5f00260cbc00885050d2a2714049803b00da01a40ba40138b86026c31e400f801e0fc448f82f5002602440ab845702de024c25a815a80b320c405482cf059609ec13e8099068a0a34175805900e605ba04cc0a909ce13a40978055024e0adc0ab81370c9901fe0c1888480d710dc35986bd00821b4c00386d10cda054c02180450a1201ac003825d086e0fcc077817b03f206540e882510e922b1c2a083ab06760b02035c0410da6097409d404181de010c02284fd000e043c020821b016e0bec28f843503e20fcc1fe80d9070201ac03f8227024a23e203fc4fd00fe1cba035c0d903ee07c436c832501310106021806b008601140208a91023a0b82020c043008a043c0038041084206a41c080d90616173430682db07e602660038421086a07dc371829f063229741e78a0d0dd501060038107034601040f883f3013208cc39740998086011402083f303e210d408784fd00ce01fe04c871e808306f40d18043008a043c54880070da21af4020843515a21adc360807f023906f6021806b80d6264a087c4fd096601ac08741bb800e1e5a0d6c0070d4d0656022850904ba0d341a480f903f2095c274833b04a211043a4855515a1064613d804482f7079c0fc40b7845a02dc568823f045102de0bd80b707f9061e00386d0816f0b4c02180450966036400386d10082147c35b83810496171c2e685a50c1a02dc36686fb0d6614b43648a5d087e1b0205bc0070da210dc21a80b70d6505fe003878082f708540b88ad105a612a20b8c39d07150586117899e82b701b40e04023804600944788678826b089c0ee40ef8d8e001c3df80ef03ee07c41f986e90e4a056c1fe813500ce0bea09ac043008a056c1fe8509026a03bc0fb86e907e607c43928125000e1efc0d784350f1e1db434987c107960c3c11282770a7e1edc24b8297083e012c30f415b81de07c400387bf03ee1ba41c883f2826b03bc21a8134827f160402585c6826b1e3c09f81350dd2001c3df8043008a1f0427e8098827f001c3df81350dd2010c022876d0d2604fc284815381360ff209fc78f026a1ba400387bf008601143b686930b02171c02580990f8104d60fb86c681df03bc00387bf026a1eec54d813989061c9209ac6c70f76001c3df8139026a0dfc3c78043008a03bc233813f159208940b04135800e1efc07787bb0d8e04d43c781550c820ed431b41398f76001c3df87c100ae0f9c37440478e6e)))) (q (q (ReplayFast.packedGroup 6 0x10e43af8071000e1f7402188e30d9a07dc0f886ef121a1cac0e3882d00be01042d1837f0e8a16bc013811b00d213e4048404188721d7c02186cd03e21cac0e3807103ee243400380510dde1f740d488e3105a017c2d4837f0ab61674057811b00d2024c28f84590486059c1778145059603740268041032d01c621c875f0086238c36680070fba023406c81f103ee1cac3778581035e17142e585cd0b5e15fc306808b0e8a16841bf8793063222a44538459092e147c038804481171eec21c875f0086238c10a84a914ea022a046c4390ebe023407740938586093c566409188721d7c02188e3025229d42bd408d88721d7c02188e309660b4c11f80f91599022e16989651599021e01d8062810700ec032407f8a0221e2039c02f009a01ca03bc04f0072045419e407382a20832030c7fd0c2e289202ac133008900d60998832805716c430f84a6803704cc42040138216204c50740038026000c1f940138bc2006c3b280770ebd000e00d8765001e178400180130a16238401c8735070212742e08651108e11d4333400380fe1d7c00d8765001e1784001834d069221b41c08339128e095c17b802b0ea610dc18c86dd0ab20bcc01a4003800601fc3af800f0bc21d3c340827f05120a343a9829f10e203e41c08375063220cc3ad829714b20db42ed85df00e61874305815d061a0e941e440138d7607dc0f886dd000e1c6404186dd0e32049403f875f08860b4400d8765001e1d3c3408331002610d43a9805509d2271c1c080870c46106c04884970a2e1944030861d140d021e00789c707020a7c38c86dd0006006c3b285e10e9e1a040ea80870e6a1d6c27a895b038615ac44082250202194403283d507820e8c1a1405580260fbc045856f00aa13aa045c0130116015434a408b83d2106c0c98136810703b4120402b80fe10d43af400387da1b74015809300361d942f08469012a0b94473851b0cae177c0cf81b10ca216bc32e85ad01061784001807f0ebe003c21a8753053e2964045875a81071b743a786810e32071c09288f1104e06ac0ec402b8bc21b7403f875f0e9e1a0421a8753010600ac328865d0b5e18742d685910d7607c438c812511e2209c03081d9011202e414b8a630246078a015c1eb00361d942f08469012a0b9428c84f50e6a134c00784ed00fe1d7c21a87530dba0b5438c808d01f2102c1488411081a251c0158055037d02562f080930006006c3b28469012a0ba432c851a812b006c1c78764812701fc3af85e1062610d43a94083838e199a001c07f0ebe09fc16e808309b6134c00d87650bc211a416a800f069a0d2419c89470006146432e85ad03b2041c21b86dc80070cec00140838d76020c06b409180361d9427684f503a61cd2046c12500fe1d7c00d8765001e0d341a483370eb60a5c20e86270c3e16b441e890b01fa104a041c5e10d76006c3b2846905ba07dc36e82d70106146c09285e100361d9400786810ca2195c32c85af0c3a15fc07a8917083a131c03e80b9052a03ec425811f06ae1d6a041c4ef093a144c48188368007000c209407f8bc2006c3b2807787da020a039c49f0bb6177c30e8639083e05e4262401b801e01cc00d80770ebd01ce0f5800f00fe0784046839500e60914048407380e60dfc3a983e70dba0f5c3af80bb0d750246007808d0e0a01fc19b83e70dba0dfc1eb875f012200f41a48a9d031605ca048c00f00e601fc0f087190b4603042548734811b003c477807f8e320dfc3a9800f07ce1b741eb875f0bc2001c14e807f045a035422c8245121603b42d4855b102215fc07b80af0ea20df4273811b055a083c260407f86fe1d4c00783e70dba0f5c3af80730d7602ec116824509520332039c66700e60f5c3af4073838e0fb436e88e3001e1784003874f0d0201cc085837f0ea6024418485230a4201fc18c870508b203b44158443089a1ec42d185a900c616ec2ad859d102215fc11289a1015e0a040d28167098203c4090808d029d024600783ed0dba01cc1bf822d0ea6076c4718091042a091428f87050606013c022806308ae032c0af40918216178437d85a91022116c2bf859d0ab6001c233837d01da268427c80af0286059c0fd8121055a053c260808d8b26266a03fc8e3001e19240c7852080ef01cc1f686dc80e717841f1810b00e621d420085a5095e00f2039c5b10bc201cc24b849d11c6018c11289170ccd01ce30f866a80cf0da4064806680db125c031406b86d60e8c099849d0a5d01a6181804f008a0cf4099829c80cf14a417f40458a7a0112032c5410089018e29f804480bb150c022405984fa0112027c40500890136129804480930ef402240418812011201dc24d008900e62828044805f1424022402d821a06da015c3f70859001600280ce804f073409a401387de045a008c00700c5003e0778758801301ac0fb843500260104008834f004e1aac3c287310dea003c00485810b8e16942e285af005a0192013c06b0022004c00780410012010c022802f004e1b642bc83fd01de142419b8a5f03a617ac0c681d5013e236a013c009001e0c641c6806b008209742c085c70b9a207c30680ef1102145c26f833707fa13b40c683a314be074c143891104f10046009800f001200440158027005f1a2c3b4813f0dc500ae37587710d2e04fa013c38d01b20db452e85950c0e) (ReplayFast.packedGroup 6 0x10ca00ac1f50d6d003e000801303ea061c020800f00ae06d2009c043000500361bb806706c9001600780050082015c00680010086000c0fa81b4801b00340008043000607d401886d2801b0014020800f0212119c00a800f001a1a2c00940158632006401b400f8002010c2198002801b00040218003000a010400684ef001d00360008043000607d40da837f0002010400283e3093a0a8c233810d09b222640428613063e0c540cd861d108e174c5088427074e003414c87b11365004e0208005034e0424233890b038e018400985a90b36156c01f89a10505003e08688e50cba16b40f681f3101a015c36c400d8bae17641db839b09ee0ebc4b840058002010c0594001801e0104000800500b5000600a800d0002005e0fa86d2801b003400088e3000a02fa00ac0050d8d00460178086801b00440068041001e0054002818708ce069c369838d11ce0c641bf86c0802b00140078041021a00440c38467034e01843d8859b02ce00541fe803d039205240a385a30b5225e42ad80ff004a005c2c140158002001c4718219002a021a00bc467021a242c2d4855b01fe04840d389a1038e01842cd81a5006a08ec1cb4011800a003402080170022061a00bc00f000a01040c389bd0061003e002800f0d65004626c86170cae09a4369400f83e60002002c1f50003000c0028001001a01040868011030e06a40f785630d6d0016001800511c6004405b800e800b0014369801183ee0002002c00100220104006800100060e340fb80da8003001435986dd001a01040748001021a119c00b86e302aa00660308638802f03a41bf81f115361b62000c0050dba003400b88e301b21acc020800f03e21b640748021042a0ff411388f90a4a1b7c33881650c22071c003824b0b8a171c2d785bb0b4a203c082822d120a000430085870032147c1c0839d12ee110c01183ff05720a8c01681fd08921fc41b7801f06a201ec18f83ce804704b4027802302ee2b4c0224019847e0062010c1710a42259400c40058006001400680d9008200840c3817f0212068c00381f10e5e14ac2d487fd0ab6172446188f7027a097c1bf8231062206ea002c017001e000c47180b7002e003c471800d00820084183803d0b4616bc00388e30052147c1ce807f060e0ff44c781f10e5e1684013837f0606013c08d804700ee13ac20d829d000a075a014c21d05a60f1406188708043042c06c81af0b02153c2e385c90b96173401085a510ea1634030857f0c1a28c4412845b02fa284c232826f03961a241ea84b9157e0abc50581850752078a00bc0170006003437a86b30ce21b7c020800701d202741c6851b0cba05940f886d8802f000c00b8028808f139c19b856680530104006802903e21b4a014c7310df61ff42e480070b021fa200bc0030082015c0d6817f001a00a41c6810b029a117c23780170ca219742e785ad1452201418588250592067426b84dd03c6092405a80bd06e5005e085814d08de117c06c838d0e7a0f0c2d587fd0aba17245148805061606741dc80b5008e02aa00ac52114ea1134121400d802e003400a405194ea1eb2006c1f50019005e00681f3002d00d6233810900c21ec42df859b03fe00fc0a580f0805306cc02040238072013c0314017801a07d40da8017001a01040f681f50d6e061c3598925038e118c48789190025005e3e08139002e1ba200dc02f0105005e00387bf03b6010437d85a30b5e008c2d488110216118c48784a508b6040c1b0838707a9003600b800d003607bc35b401b802e003c006816b002e000c0068041036a1af433681870d9210fc23183e70d820f8c14b814d020a01bc0b286170c421974145815d0e6e0f1a00bc1f7001b0104006801b00521bd447180070842003c10484b30d6607c400b86d904862a6c295844d06fe168c03180590b5e0292014c0410366006e00686dd000e03a4359800f03e21b6400d86f511c612cc169823f045a25da00dc0410ce21b7c04e806f00c20594082865d03322864288401985a625da006c041001a016c0da400d805205fc007801b0006010400387e911c60824259800d03e211640b181a300321cbc22a87cb038e15842d185a906fe16bc2ad8035037500a60018041001e006c014400d91c612cc22c805105a608fc1fe800d039222fc13f801280a300bc10a8308806b007c02e4029805207c40d7810b0e62238c259845900c2172431c879f00a212fa014c1af0216076c02f86fb038e29ec2d185a90ffa08bc11885af0ab620442bf85c9004604f40a1845b01020e6c2f986330956131419082ad114225e4188401b801e000c0208057000e042c0f8872f101a168c2d7861d00521f2c099803500360a5403e89510c9e0fe402a4029821620342d4855b0b4616bc0d680290376023c1bf4029821620342d185af038e007c2d4855b097200a202ec10b11ee0c4409e4029821620343fe8657035a05fc39b8a370256268c1db822f033a00a202ac22500b90066471813300aa0b3c00c806480b7015c0c34059807201a2028c22500d9010602081f70d99010621c804103e21b32020c75f0dde01043ef87790d3e1cac02881af00de012c3fe85c705922b3c03a4051800e1f72026c06504da016402d40418d9a01040f8872a8083071c21c875f0082001c3ee807103521b3418585c70b4a07dc41686ee8083)) (q (ReplayFast.packedGroup 4 0x85c008801b003a037c1d58191026201ca004c1ed03ea10cc0028009000e004c36886d300321af433686c10d921adc18c836d004a0ff410c800a801307b40fa801503e6001c00986d10d66003c00f83fd08ba23fc27a865112f21b0418c866d0d920db4004401f842e002a00ac1ed000b07d400286c6801f1acc01386b68017005c00680070076004400f801a800b005c0068013053e20cc19b88fb0092002c002800e801b07d400b818700420034009829f03da07cc0da86bd0cda0054359804b0b62187c33180f5123601f414b806b0d91003636380170026001c14f800d06361b42013c053002d009600b8297020e072409282b5004602bc1af80330b1203ac2124023802e08e424f89cc8043004c360401f818e0eac105401d882a000a005c36900f2002a004c4f503920e3447f804b0ad6194430481010b760c341e9854d0146034410282010302078a001c02f0076085c02640018002000a002c039000900060048000803303cc000401787e60002009c4350001003e5638000800b0a34000c005000207b4009400d866e00344774005800a1b1c00081f5002500160008013002a00040098005001e07d400b83dd12ca06e400c801d00a100660028001002607d428180be802f000400b8012801f01040008013001e23f432e85ad0df6) (q (ReplayFast.packedGroup 2 0x7b400481f5036a005c0f9801303ea001c00286d10d661b0436482970d7a19b435b8027024a000c1fe800b0b4616a42d2861d0ab600ac20e808907d605a2005c017052e071c0118125101e0b24080862900160224025858a8017005c1cc83bb084a025c01581e50b7a080a001c01700120034003803b0006) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465584 : (runProg 6 (evenMask 217) (s2465584,get4 s2465584 0) p2465584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h10 h14 h26 h28 h30 h52 h58 h59 h60 h64 h108 h122 h123 h124 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465584 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R Z1470 u30 30),(R (R Z2563 u52 52) u58 58),Z3725⟩,⟨(R (R Z514 u9 9) u12 12),Z1724,Z2790,Z3909⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1971 7) 37),(R u121 Z3137 121),Z4004⟩,⟨(R u7 Z1143 7),Z2329,Z3488,Z4095⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1549 u78 78) u90 90),(R u116 Z2626 116),Z3787⟩,⟨(R (R Z647 u69 69) u78 78),Z1817,Z2815,Z3928⟩,⟨Z922,Z2033,(R (R Z3206 u122 122) u128 128),Z4039⟩,⟨Z1191,(R Z2380 u78 78),Z3550,Z4118⟩⟩,⟨⟨(R u14 Z261 14),Z1569,(R u116 Z2696 116),Z3832⟩,⟨(R u71 Z740 71),(R u101 Z1889 101),(R Z2882 u52 52),(R Z3948 u12 12)⟩,⟨(R (R Z995 u28 28) u52 52),Z2112,(R (R Z3260 u123 123) u128 128),(R Z4056 u42 42)⟩,⟨Z1233,Z2430,Z3610,(R Z4138 u42 42)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2760,Z3881⟩,⟨Z802,(R u37 Z1912 37),(R u121 Z2939 121),Z3986⟩,⟨(R Z1073 u69 69),(R Z2195 u59 59),Z3353,Z4074⟩,⟨(R (R Z1365 u28 28) u59 59),Z2488,Z3656,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1485,(R u116 Z2568 116),Z3759⟩,⟨Z526,Z1752,Z2795,Z3914⟩,⟨Z877,(R u101 (R u71 Z1997 71) 101),(R u121 Z3144 121),Z4009⟩,⟨(R u71 Z1165 71),Z2343,Z3508,Z4101⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1555,(R u124 (R u116 Z2678 116) 124),Z3816⟩,⟨(R u14 (R u10 Z665 10) 14),Z1825,Z2830,Z3932⟩,⟨Z935,Z2055,Z3211,Z4043⟩,⟨Z1197,Z2386,Z3568,Z4123⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1579,(R u37 Z2710 37),Z3854⟩,⟨(R u71 Z749 71),(R u101 Z1895 101),(R u116 Z2886 116),(R Z3952 u12 12)⟩,⟨Z1028,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3319,Z4061⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2456 u64 64),Z3616,Z4142⟩⟩,⟨⟨(R u71 Z361 71),(R u92 Z1633 92),Z2767,Z3885⟩,⟨(R u1 Z821 1),Z1931,(R u121 Z2944 121),(R Z3990 u42 42)⟩,⟨(R Z1102 u30 30),(R (R Z2220 u108 108) u123 123),Z3385,Z4079⟩,⟨(R u92 Z1373 92),(R u57 Z2499 57),Z3665,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1497,(R u116 Z2583 116),Z3764⟩,⟨Z545,Z1758,Z2799,Z3920⟩,⟨Z897,Z2022,Z3166,Z4013⟩,⟨(R u71 Z1172 71),Z2356,Z3515,Z4107⟩⟩,⟨⟨Z141,Z1559,(R u124 (R u116 Z2684 116) 124),Z3824⟩,⟨(R u7 Z713 7),Z1836,Z2841,Z3938⟩,⟨Z947,Z2061,(R (R Z3233 u59 59) u64 64),Z4048⟩,⟨Z1201,Z2394,Z3574,Z4129⟩⟩,⟨⟨(R u71 Z321 71),Z1592,(R u101 Z2736 101),Z3873⟩,⟨(R u14 Z762 14),(R u101 Z1901 101),(R Z2909 u128 128),(R Z3956 u12 12)⟩,⟨Z1051,Z2177,Z3323,Z4066⟩,⟨(R u121 Z1274 121),(R Z2460 u64 64),Z3620,Z4147⟩⟩,⟨⟨(R u71 Z369 71),(R u37 (R u1 Z1672 1) 37),Z2771,Z3899⟩,⟨(R u65 Z845 65),(R u101 Z1936 101),(R u57 Z3110 57),Z3994⟩,⟨Z1125,(R u37 Z2278 37),Z3397,Z4087⟩,⟨(R u124 (R u92 Z1430 92) 124),(R u121 Z2523 121),Z3689,(R u124 (R u92 Z1430 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1530,(R (R Z2615 u52 52) u59 59),Z3780⟩,⟨(R u14 Z609 14),Z1787,Z2807,Z3924⟩,⟨(R Z916 u90 90),Z2028,(R (R Z3183 u30 30) u58 58),Z4035⟩,⟨Z1182,Z2367,Z3528,Z4112⟩⟩,⟨⟨Z185,Z1564,(R u116 Z2689 116),Z3828⟩,⟨(R u7 Z722 7),Z1848,Z2855,(R Z3944 u12 12)⟩,⟨Z970,(R u121 Z2096 121),Z3253,Z4052⟩,⟨Z1212,Z2414,Z3579,(R Z4133 u42 42)⟩⟩,⟨⟨(R u71 Z332 71),Z1598,Z2753,Z3877⟩,⟨(R u14 Z774 14),(R u37 Z1907 37),(R u57 Z2926 57),Z3982⟩,⟨Z1058,Z2188,Z3333,(R Z4070 u42 42)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z2482 u108 108) u128 128),Z3651,Z4152⟩⟩,⟨⟨(R u65 Z427 65),(R u101 (R u65 Z1698 65) 101),Z2783,Z3905⟩,⟨(R u65 Z856 65),(R u101 Z1940 101),(R u57 Z3117 57),Z4000⟩,⟨(R u7 Z1135 7),(R u101 Z2310 101),Z3443,Z4091⟩,⟨(R u92 (R Z1441 u90 90) 92),Z2537,Z3719,(R u92 (R Z1441 u90 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1471 u30 30),(R (R Z2565 u52 52) u58 58),Z3733⟩,⟨(R (R Z515 u9 9) u12 12),(R (R Z1734 u2 2) u42 42),Z2792,Z3910⟩,⟨Z868,(R u37 (R u7 Z1973 7) 37),(R u121 Z3138 121),Z4005⟩,⟨(R u7 Z1145 7),Z2332,Z3500,Z4096⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1552 u78 78) u90 90),(R Z2646 u123 123),Z3789⟩,⟨(R u14 (R u10 Z653 10) 14),Z1818,Z2817,Z3929⟩,⟨Z924,Z2048,(R (R Z3207 u122 122) u128 128),Z4040⟩,⟨Z1193,Z2382,Z3563,Z4120⟩⟩,⟨⟨(R u14 Z262 14),Z1571,Z2700,Z3833⟩,⟨(R u71 Z742 71),(R u101 Z1890 101),(R Z2883 u64 64),(R Z3949 u12 12)⟩,⟨(R (R Z996 u28 28) u52 52),Z2148,(R (R Z3262 u123 123) u128 128),Z4058⟩,⟨Z1234,Z2432,Z3613,(R Z4139 u42 42)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2764,Z3882⟩,⟨Z804,(R u37 Z1913 37),(R u121 Z2940 121),Z3987⟩,⟨Z1076,Z2207,Z3380,Z4075⟩,⟨(R (R Z1366 u28 28) u59 59),(R u57 Z2490 57),Z3658,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1494,(R u116 Z2570 116),Z3760⟩,⟨Z529,Z1753,Z2796,Z3915⟩,⟨(R u26 Z879 26),(R u101 (R u71 Z1999 71) 101),(R u121 Z3149 121),Z4010⟩,⟨(R u71 Z1167 71),(R u14 Z2344 14),Z3509,Z4102⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1556,(R u124 (R u116 Z2681 116) 124),Z3820⟩,⟨(R (R u14 Z676 14) u30 30),Z1827,Z2832,Z3935⟩,⟨Z938,Z2057,Z3225,Z4044⟩,⟨Z1198,Z2388,Z3569,Z4124⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1580,(R u37 Z2716 37),Z3861⟩,⟨(R u71 Z751 71),(R u101 Z1896 101),(R u116 Z2891 116),(R Z3953 u12 12)⟩,⟨Z1032,(R (R Z2168 u74 74) u122 122),Z3320,Z4063⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2457,Z3617,Z4143⟩⟩,⟨⟨(R u71 Z362 71),(R u92 Z1644 92),Z2768,Z3886⟩,⟨Z833,(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3991⟩,⟨Z1107,(R (R Z2221 u108 108) u123 123),Z3386,Z4080⟩,⟨(R Z1393 u123 123),(R u57 Z2503 57),Z3668,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1498,(R Z2592 u122 122),Z3775⟩,⟨(R (R Z594 u74 74) u108 108),Z1761,Z2802,(R Z3921 u42 42)⟩,⟨Z909,Z2023,(R (R Z3179 u58 58) u64 64),Z4015⟩,⟨(R u71 Z1174 71),Z2358,Z3519,Z4108⟩⟩,⟨⟨Z160,Z1560,(R u116 Z2685 116),Z3825⟩,⟨(R u7 Z716 7),(R Z1839 u52 52),Z2843,(R Z3940 u12 12)⟩,⟨Z964,Z2064,(R (R Z3234 u59 59) u64 64),Z4049⟩,⟨Z1202,Z2395,Z3575,Z4130⟩⟩,⟨⟨(R u71 Z327 71),Z1594,(R u101 Z2738 101),Z3874⟩,⟨Z768,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),(R Z3958 u12 12)⟩,⟨Z1053,Z2179,Z3325,Z4067⟩,⟨(R u121 Z1279 121),(R Z2461 u64 64),Z3632,Z4148⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u1 Z1677 1) 37),Z2772,Z3900⟩,⟨(R u65 Z847 65),(R u101 Z1937 101),(R u57 Z3111 57),Z3995⟩,⟨Z1127,Z2299,Z3424,Z4088⟩,⟨(R u124 (R u92 Z1438 92) 124),(R u121 Z2525 121),Z3696,(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1535,(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨(R (R Z625 u5 5) u9 9),Z1799,Z2808,Z3925⟩,⟨Z917,Z2029,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4036⟩,⟨Z1186,Z2369,Z3530,Z4113⟩⟩,⟨⟨Z190,Z1565,(R u124 (R u116 Z2690 116) 124),Z3829⟩,⟨(R u7 Z723 7),(R u116 Z1860 116),Z2859,(R Z3945 u12 12)⟩,⟨Z971,(R u121 Z2100 121),Z3257,Z4053⟩,⟨Z1222,Z2418,Z3589,(R Z4134 u42 42)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1600,Z2754,Z3878⟩,⟨Z778,(R u37 Z1908 37),(R u57 Z2927 57),Z3983⟩,⟨Z1067,(R Z2191 u59 59),Z3335,Z4071⟩,⟨Z1341,(R (R Z2484 u108 108) u128 128),Z3652,Z4153⟩⟩,⟨⟨(R Z436 u74 74),(R u101 (R u65 Z1703 65) 101),Z2784,Z3906⟩,⟨Z859,(R u101 Z1941 101),(R u57 Z3118 57),Z4001⟩,⟨(R u7 Z1137 7),(R u101 Z2313 101),Z3456,Z4092⟩,⟨Z1447,Z2541,Z3721,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1472 u30 30),(R Z2566 u58 58),Z3756⟩,⟨Z520,(R (R Z1737 u2 2) u42 42),Z2793,Z3912⟩,⟨(R u26 Z873 26),(R u37 (R u7 Z1974 7) 37),(R u121 Z3142 121),Z4007⟩,⟨(R u7 Z1148 7),(R u14 Z2333 14),Z3501,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1553,(R u124 (R u116 Z2675 116) 124),Z3791⟩,⟨(R u14 Z654 14),Z1822,Z2824,Z3930⟩,⟨Z926,Z2051,(R Z3209 u122 122),(R Z4041 u42 42)⟩,⟨Z1194,Z2383,Z3564,Z4121⟩⟩,⟨⟨(R u14 Z267 14),Z1572,(R u37 Z2703 37),Z3837⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),(R (R Z2884 u52 52) u64 64),(R Z3950 u12 12)⟩,⟨Z1023,(R (R Z2164 u108 108) u122 122),(R Z3263 u123 123),Z4059⟩,⟨Z1235,Z2434,Z3614,Z4140⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1631 u28 28) u64 64),Z2765,Z3883⟩,⟨Z811,(R u37 Z1914 37),(R u121 Z2941 121),Z3988⟩,⟨(R Z1097 u30 30),(R (R Z2217 u108 108) u123 123),Z3382,Z4077⟩,⟨(R Z1367 u59 59),(R u57 Z2493 57),Z3660,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1495,(R u116 Z2579 116),Z3762⟩,⟨Z538,Z1755,Z2797,Z3916⟩,⟨(R u26 Z882 26),(R u101 (R u71 Z2000 71) 101),(R u121 Z3150 121),Z4011⟩,⟨(R u71 Z1169 71),(R u14 Z2345 14),Z3510,Z4103⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1557,(R u124 (R u116 Z2682 116) 124),Z3821⟩,⟨(R u7 Z707 7),Z1831,Z2834,Z3936⟩,⟨Z940,Z2059,Z3226,Z4045⟩,⟨Z1199,Z2389,Z3570,Z4125⟩⟩,⟨⟨(R u71 Z319 71),Z1583,(R u101 Z2729 101),Z3866⟩,⟨Z758,(R u101 Z1898 101),(R u116 Z2892 116),(R Z3954 u12 12)⟩,⟨(R Z1046 u5 5),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3321,Z4064⟩,⟨(R u57 Z1248 57),(R Z2458 u64 64),Z3618,Z4145⟩⟩,⟨⟨(R u71 Z366 71),(R Z1656 u128 128),Z2769,(R Z3895 u12 12)⟩,⟨(R u65 Z840 65),(R u101 Z1933 101),Z3105,Z3992⟩,⟨Z1123,Z2228,Z3388,(R Z4085 u42 42)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R u121 Z2516 121),Z3670,Z4167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1499,Z2594,Z3776⟩,⟨Z599,Z1765,Z2804,(R Z3922 u42 42)⟩,⟨(R Z912 u90 90),Z2025,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4016⟩,⟨(R u71 Z1175 71),Z2361,Z3521,Z4109⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),Z1562,(R u124 (R u116 Z2687 116) 124),Z3826⟩,⟨(R u7 Z719 7),(R Z1843 u52 52),Z2847,(R Z3941 u12 12)⟩,⟨Z966,(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64),Z4050⟩,⟨Z1206,Z2409,Z3577,Z4131⟩⟩,⟨⟨(R u71 Z328 71),Z1595,(R u101 Z2742 101),Z3875⟩,⟨(R u14 Z772 14),Z1905,(R u57 Z2924 57),(R Z3959 u12 12)⟩,⟨Z1054,Z2183,Z3327,Z4068⟩,⟨(R u121 Z1280 121),Z2463,Z3635,Z4149⟩⟩,⟨⟨Z386,(R u37 (R u1 Z1678 1) 37),Z2776,Z3901⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),(R u57 Z3112 57),Z3997⟩,⟨Z1128,(R u101 Z2304 101),Z3425,Z4089⟩,⟨(R u124 (R u92 Z1439 92) 124),(R u121 Z2529 121),Z3716,(R u124 (R u92 Z1439 92) 124)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1541,(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨Z637,Z1813,Z2811,Z3926⟩,⟨Z919,Z2030,Z3204,Z4037⟩,⟨Z1187,Z2372,Z3531,(R Z4114 u42 42)⟩⟩,⟨⟨Z191,Z1566,(R u124 (R u116 Z2691 116) 124),Z3830⟩,⟨(R u7 Z725 7),(R Z1866 u108 108),(R (R Z2880 u52 52) u64 64),(R Z3946 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R u121 Z2102 121),(R (R Z3258 u123 123) u128 128),Z4054⟩,⟨Z1224,Z2420,Z3591,(R Z4135 u42 42)⟩⟩,⟨⟨Z334,Z1606,Z2755,Z3879⟩,⟨Z791,(R u37 Z1910 37),(R u57 Z2928 57),Z3984⟩,⟨(R Z1070 u69 69),(R Z2193 u59 59),Z3337,Z4072⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2486 u108 108) u128 128),Z3653,Z4154⟩⟩,⟨⟨Z493,(R u101 (R u65 Z1704 65) 101),Z2786,Z3907⟩,⟨Z864,Z1957,(R u121 Z3132 121),Z4002⟩,⟨(R u7 Z1139 7),(R u101 Z2317 101),Z3458,Z4093⟩,⟨(R Z1468 u30 30),Z2547,Z3722,(R Z1468 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1475,(R (R Z2567 u52 52) u58 58),Z3758⟩,⟨Z523,Z1749,Z2794,Z3913⟩,⟨(R u26 Z875 26),(R u101 (R u71 Z1988 71) 101),(R u121 Z3143 121),(R Z4008 u42 42)⟩,⟨(R u71 Z1163 71),(R u14 Z2339 14),Z3505,Z4100⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1554,(R u116 Z2676 116),Z3792⟩,⟨(R u14 (R u10 Z663 10) 14),Z1823,Z2829,Z3931⟩,⟨Z932,Z2054,(R (R Z3210 u122 122) u128 128),Z4042⟩,⟨Z1195,Z2385,Z3566,Z4122⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1577,(R u37 Z2706 37),Z3841⟩,⟨(R u71 Z746 71),(R u101 Z1892 101),(R (R Z2885 u52 52) u64 64),(R (R Z3951 u12 12) u42 42)⟩,⟨Z1025,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3317,Z4060⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2435,Z3615,Z4141⟩⟩,⟨⟨Z360,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2766,Z3884⟩,⟨(R u1 Z814 1),(R u37 Z1915 37),(R u121 Z2942 121),Z3989⟩,⟨(R Z1098 u30 30),(R (R Z2219 u108 108) u123 123),Z3384,Z4078⟩,⟨(R u92 Z1372 92),(R u57 Z2497 57),Z3663,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1496,(R u116 Z2580 116),Z3763⟩,⟨Z540,Z1756,Z2798,Z3919⟩,⟨(R Z887 u2 2),Z2011,Z3158,Z4012⟩,⟨(R u71 Z1171 71),(R u14 Z2349 14),Z3512,(R Z4105 u42 42)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1558,(R u116 Z2683 116),Z3823⟩,⟨(R u7 Z710 7),Z1833,Z2837,Z3937⟩,⟨Z943,Z2060,(R (R Z3232 u59 59) u64 64),Z4046⟩,⟨Z1200,Z2392,Z3572,Z4128⟩⟩,⟨⟨(R u71 Z320 71),Z1586,(R u101 Z2732 101),Z3868⟩,⟨(R u14 Z761 14),(R u101 Z1899 101),(R u116 Z2897 116),(R Z3955 u12 12)⟩,⟨(R Z1049 u5 5),Z2170,Z3322,Z4065⟩,⟨(R u57 Z1253 57),(R Z2459 u64 64),Z3619,Z4146⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R u1 Z1666 1) 37),Z2770,(R Z3896 u12 12)⟩,⟨(R u65 Z843 65),(R u101 Z1934 101),(R u57 Z3106 57),Z3993⟩,⟨Z1124,(R (R (R Z2247 u12 12) u42 42) u60 60),Z3390,(R Z4086 u42 42)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R u121 Z2519 121),Z3675,(R u124 (R u92 Z1429 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1528,Z2607,Z3778⟩,⟨(R u14 Z602 14),Z1773,Z2806,Z3923⟩,⟨(R Z914 u90 90),Z2026,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4034⟩,⟨Z1177,Z2366,Z3524,Z4110⟩⟩,⟨⟨Z180,Z1563,(R u124 (R u116 Z2688 116) 124),Z3827⟩,⟨(R u7 Z720 7),(R u116 Z1847 116),Z2850,(R Z3943 u12 12)⟩,⟨Z968,(R u121 Z2093 121),Z3252,Z4051⟩,⟨Z1210,Z2411,Z3578,(R Z4132 u42 42)⟩⟩,⟨⟨(R u71 Z331 71),Z1597,Z2748,Z3876⟩,⟨(R u14 Z773 14),(R u37 Z1906 37),(R u57 Z2925 57),Z3980⟩,⟨Z1056,Z2185,Z3328,Z4069⟩,⟨(R Z1282 u90 90),Z2465,Z3644,Z4151⟩⟩,⟨⟨(R u65 Z424 65),(R u101 (R u65 Z1692 65) 101),Z2781,Z3902⟩,⟨(R u65 Z854 65),(R u101 Z1939 101),(R u57 Z3116 57),Z3998⟩,⟨Z1129,(R u101 Z2307 101),Z3427,Z4090⟩,⟨(R u124 (R u92 Z1440 92) 124),(R u121 Z2532 121),Z3718,(R u124 (R u92 Z1440 92) 124)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1547 u78 78) u90 90),(R (R Z2619 u52 52) u59 59),Z3786⟩,⟨Z644,Z1814,Z2813,Z3927⟩,⟨Z921,Z2031,(R (R Z3205 u122 122) u128 128),Z4038⟩,⟨Z1189,(R Z2379 u78 78),Z3534,(R Z4115 u42 42)⟩⟩,⟨⟨Z192,Z1568,(R u124 (R u116 Z2693 116) 124),Z3831⟩,⟨(R u71 Z739 71),(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u52 52) u64 64),(R Z3947 u12 12)⟩,⟨(R (R Z994 u28 28) u52 52),(R u121 Z2106 121),(R (R Z3259 u123 123) u128 128),Z4055⟩,⟨Z1230,Z2427,Z3593,(R Z4136 u42 42)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1627 u28 28) u30 30),Z2758,Z3880⟩,⟨Z794,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3985⟩,⟨(R Z1072 u69 69),(R Z2194 u59 59),Z3339,Z4073⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2487 u108 108) u128 128),Z3654,Z4156⟩⟩,⟨⟨Z512,Z1712,Z2788,Z3908⟩,⟨Z865,(R u37 (R u7 Z1962 7) 37),(R u121 Z3136 121),Z4003⟩,⟨(R u7 Z1141 7),Z2325,Z3477,Z4094⟩,⟨(R Z1469 u30 30),(R (R Z2562 u52 52) u58 58),Z3724,(R Z1469 u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465584 ok2465584)
