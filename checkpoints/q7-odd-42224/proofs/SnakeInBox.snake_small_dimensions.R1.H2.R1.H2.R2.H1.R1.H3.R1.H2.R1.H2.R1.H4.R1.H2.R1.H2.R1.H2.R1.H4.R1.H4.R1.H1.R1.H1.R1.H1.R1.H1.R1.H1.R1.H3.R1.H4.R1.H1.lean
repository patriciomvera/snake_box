import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131952670539816) (lf 286739) (lf 286739)) (lf 3557105701) (lf 110514274869385) (lf 141303956250849)) (node (node (lf 139271) (lf 116561118134336) (lf 139271) (lf 139271)) (lf 1433647) (lf 51132995624981) (lf 3326247)) (node (node (lf 99516339626117) (lf 16107159664) (lf 99516339626117) (lf 99516339626117)) (lf 34638307581975) (lf 15101305045) (lf 3277149)) (node (lf 6375596055) (lf 35738356211759) (lf 7449960547) (lf 14227767303))) (node (node (node (lf 1409359877) (lf 11543756844) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 5436448837) (lf 3424517)) (node (node (lf 5435957261) (lf 15436636262) (lf 5435957261) (lf 5435957261)) (lf 16040452263) (lf 1540282755446358086) (lf 3473717)) (node (lf 84023517438318590189256710) (lf 16711606425) (lf 105785658223678075989245982) (lf 3457381)) (node (lf 53330676293663) (lf 105565935485086) (lf 69826572574823) (lf 98966247473176))) (node (node (node (lf 1122439) (lf 12214288438) (lf 1122439) (lf 1122439)) (lf 2751782921) (lf 663631) (lf 3293455)) (node (node (lf 5570224147) (lf 14227767375) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 3375425)) (node (lf 14563877013) (lf 11584834534455804051498) (lf 9445746396616225063072) (lf 3252619)) (node (lf 106113677893785) (lf 581699) (lf 13577312605488510795824) (lf 92369446043676))) (node (node (node (lf 6198790635083801870468) (lf 1597498) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 96218878664867) (lf 101553901283135817486237712) (lf 3522841)) (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 9150593986187708924056) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 11658630518499183001628) (lf 130857387475110) (lf 11274616839)) (node (lf 6644097059) (lf 117111747289221) (lf 1941693) (lf 16644276252)))) (node (node (node (node (lf 1106053) (lf 100067101294636) (lf 1106053) (lf 1106053)) (lf 88253503491431971867082756) (lf 972888033719779464) (lf 1157561459784024256)) (node (node (lf 385055) (lf 131954281152576) (lf 385055) (lf 385055)) (lf 3154468903) (lf 1531270608053633044) (lf 3244331)) (node (lf 7822230220957885309074) (lf 1396149973036613654) (lf 14832804045) (lf 3277151)) (node (lf 14966595743) (lf 69823350956063) (lf 7584194667) (lf 15033171975))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 6241755205) (lf 3514795)) (node (node (lf 3288604689) (lf 2031811) (lf 3288604689) (lf 3288604689)) (lf 35737416622125) (lf 122060287959238) (lf 3408183)) (node (lf 118209782145171) (lf 12148088985) (lf 53332690051105) (lf 3211631)) (node (lf 35736342732817) (lf 11806208975238779502624) (lf 69826438291503) (lf 10201096216))) (node (node (node (lf 1122313) (lf 109963377180726) (lf 1122313) (lf 1122313)) (lf 10920688686960707141640) (lf 1712335) (lf 3358995)) (node (node (lf 10403111059) (lf 15033172047) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 123709622493385) (lf 3506497)) (node (lf 1269787) (lf 1548349) (lf 7181459491) (lf 3416479)) (node (lf 123708011454617) (lf 1630403) (lf 9445818464107209818288) (lf 10469457948))) (node (node (node (lf 24740957921293) (lf 14227767354) (lf 24740957921293) (lf 24740957921293)) (lf 33538393350181) (lf 132506252353737) (lf 3326235)) (node (node (lf 46732801122309) (lf 126458199326806) (lf 46732801122309) (lf 46732801122309)) (lf 33538661834789) (lf 12765570287955625000986) (lf 3227987)) (node (lf 8117414157133615939724) (lf 12953559213) (lf 925799) (lf 12080701492)) (node (lf 11476967587) (lf 56630687899719) (lf 69826438225983) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 109962706092076) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 876621) (lf 3252619)) (node (node (lf 1433745) (lf 13423370312) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 120960776315076) (lf 3391789)) (node (lf 17044108140563) (lf 12282405033) (lf 1008927826794610844) (lf 3375457)) (node (lf 14966579351) (lf 69823216705583) (lf 7315497005) (lf 16107044871))) (node (node (node (lf 11074117765) (lf 13893009460) (lf 11074117765) (lf 11074117765)) (lf 127005875298467) (lf 15906513101) (lf 3227913)) (node (node (lf 10805715085) (lf 13893173320) (lf 10805715085) (lf 10805715085)) (lf 35737416605737) (lf 999917878962077846) (lf 3359035)) (node (lf 13745439023113) (lf 16711688361) (lf 12986944728738600452128) (lf 3309935)) (node (lf 53328528744465) (lf 1441187619047604256) (lf 131407076245678) (lf 13892780056))) (node (node (node (lf 22541666164741) (lf 117659958689846) (lf 22541666164741) (lf 22541666164741)) (lf 58827026571307) (lf 1712209) (lf 3227927)) (node (node (lf 46730922074131) (lf 16107823216) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 119311307448473) (lf 3227975)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 565285) (lf 3441023)) (node (lf 8265006124671624773784) (lf 5704851525) (lf 679987) (lf 109961632350236))) (node (node (node (lf 9887797121270329483268) (lf 16107044922) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421238059478307602444) (lf 8855446076609906966672) (lf 3178785)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 51133398294557) (lf 3490133)) (node (lf 2214846491) (lf 12685058205) (lf 7584145449) (lf 1105978)) (node (lf 29139809902627) (lf 7896134315035445444742) (lf 1720444884026638398) (lf 13087604776)))) (node (node (node (node (lf 1597603) (lf 123156845821996) (lf 1597603) (lf 1597603)) (lf 810742502000967812) (lf 1695949) (lf 3318163)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 120960574849172) (lf 3309873)) (node (lf 47830836387863) (lf 12953510041) (lf 69825498701855) (lf 3514795)) (node (lf 35736342749213) (lf 106115691372719) (lf 15906480301) (lf 1106046))) (node (node (node (lf 73735) (lf 126455917625396) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 15906611405) (lf 3162383)) (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (lf 62125695672337) (lf 136903762043093) (lf 3522875)) (node (lf 1261025489527685128) (lf 1116998272919437480) (lf 9445746397716005191888) (lf 3359091)) (node (lf 88521357631641) (lf 17248559265) (lf 7584210993) (lf 126454038577176))) (node (node (node (lf 40134926082057) (lf 16644489270) (lf 40134926082057) (lf 40134926082057)) (lf 32438747488291) (lf 62128917192777) (lf 3375385)) (node (node (lf 29139004497941) (lf 1695870) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 136904298930329) (lf 3195211)) (node (lf 1286173) (lf 35738221977629) (lf 7449927719) (lf 10200743943)) (node (lf 2617548835) (lf 5704818693) (lf 2105581) (lf 117658213859356))) (node (node (node (lf 112710479093893) (lf 13087801408) (lf 112710479093893) (lf 112710479093893)) (lf 8707655931444491223180) (lf 5839151123) (lf 3211559)) (node (node (lf 99516339658901) (lf 131956831289446) (lf 99516339658901) (lf 99516339658901)) (lf 12148056213) (lf 51132995575837) (lf 3424599)) (node (lf 2080595991) (lf 35738356244535) (lf 598057) (lf 1597575)) (node (lf 29140078370853) (lf 44535120453701) (lf 17249018049) (lf 116559507521576))))) (node (node (node (node (node (lf 548883) (lf 16644374568) (lf 548883) (lf 548883)) (lf 3557138469) (lf 972891882211819716) (lf 141303956250817)) (node (node (lf 253969) (lf 117660629778496) (lf 253969) (lf 253969)) (lf 3288719403) (lf 46734814781461) (lf 3424553)) (node (node (lf 117108525670533) (lf 2031742) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036711974) (lf 123709890928797) (lf 3342685)) (node (lf 10805829787) (lf 35738356211743) (lf 7449960491) (lf 14228185172))) (node (node (node (lf 2483101701) (lf 100067638165556) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 6241787981) (lf 3449251)) (node (node (lf 2214731785) (lf 16107044931) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 1540282755446358038) (lf 3506485)) (node (lf 84023517546408279781031942) (lf 12953493673) (lf 123160269275294) (lf 3391851)) (node (lf 18143888220177) (lf 1581121) (lf 69826572574767) (lf 100065759117336))) (node (node (node (lf 1237127) (lf 105565330604086) (lf 1237127) (lf 1237127)) (lf 26940786647049) (lf 647239) (lf 3326223)) (node (node (lf 82814444134824463330082835) (lf 14228774996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607919) (lf 136903762043081) (lf 3408193)) (node (lf 14563942553) (lf 11584834534455804051482) (lf 843875) (lf 3449251)) (node (lf 123705863938201) (lf 680003) (lf 1153054011731837136) (lf 94568469331996))) (node (node (node (lf 7379454313395251101828) (lf 13422362682) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11678343330) (lf 123709085556937) (lf 3195163)) (node (node (lf 29139004465157) (lf 16644735060) (lf 29139004465157) (lf 29139004465157)) (lf 3959840803) (lf 6376104027) (lf 3178833)) (node (lf 85837127663781805736230924) (lf 106115557138605) (lf 15503769766) (lf 11275395112)) (node (lf 6644129827) (lf 918844288368394372) (lf 1810621) (lf 10470015004)))) (node (node (node (node (lf 1204357) (lf 11543199788) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 972891882211819656) (lf 3187075)) (node (node (lf 9961593105864873607174) (lf 16644571200) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 12544200348022960848916) (lf 3260715)) (node (lf 7822230218758660702340) (lf 12282290327) (lf 121510330736797) (lf 3293535)) (node (lf 10671579287) (lf 34638576148527) (lf 7315742765) (lf 15033491552))) (node (node (node (lf 78582687194285503361908741) (lf 13087703092) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88859811084653856798556166) (lf 5167947789) (lf 3547567)) (node (node (lf 5436219409) (lf 1032259) (lf 5436219409) (lf 5436219409)) (lf 62125695688749) (lf 999917878962077846) (lf 3424567)) (node (lf 6715326495144419672198) (lf 16711590057) (lf 53332689952801) (lf 3244399)) (node (lf 53328528777233) (lf 1441187619047702576) (lf 110620845065368920025317422) (lf 13087473688))) (node (node (node (lf 13745036271621) (lf 12214460470) (lf 13745036271621) (lf 13745036271621)) (lf 11879653543) (lf 1695943) (lf 3490067)) (node (node (lf 84672462880915) (lf 15034081376) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607913) (lf 136904298930389) (lf 3522881)) (node (lf 32437673631771) (lf 35738222026805) (lf 811077) (lf 3359103)) (node (lf 123708011454609) (lf 1613893) (lf 1153054011731607728) (lf 105563585773596))) (node (node (node (lf 24740957888517) (lf 14362001466) (lf 24740957888517) (lf 24740957888517)) (lf 90671650296583557193433100) (lf 132505178546321) (lf 3391773)) (node (node (lf 83417800140907063963435012) (lf 131955757547606) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 1810525) (lf 3375445)) (node (lf 8117414155484147122316) (lf 12953559197) (lf 843849) (lf 12214255623)) (node (lf 11476983971) (lf 98531217785703672605851654) (lf 210015244632158) (lf 11274764328)))) (node (node (node (node (lf 1335431) (lf 13892943916) (lf 1335431) (lf 1335431)) (lf 810742502202319010) (lf 876611) (lf 3260675)) (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 990910679573102740) (lf 3440941)) (node (lf 30238247673875) (lf 12282405017) (lf 1826911) (lf 3408225)) (node (lf 14966841503) (lf 69823216705567) (lf 16175177933) (lf 16107233392))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 14832738501) (lf 3326217)) (node (node (lf 11879456909) (lf 116561655005256) (lf 11879456909) (lf 11879456909)) (lf 26941055115281) (lf 122060220711062) (lf 3391803)) (node (lf 10330320810210796666888) (lf 16711688345) (lf 1585320401457348640) (lf 3342703)) (node (lf 53330676293657) (lf 1441187618913386528) (lf 1974385) (lf 116558433779736))) (node (node (node (lf 40133852209157) (lf 123157516910646) (lf 40133852209157) (lf 40133852209157)) (lf 32438613270563) (lf 53331750395977) (lf 3277079)) (node (node (lf 29139004465171) (lf 2031695) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827497287824) (lf 136903762026649) (lf 3342663)) (node (lf 10404369013426501148690) (lf 33539064504349) (lf 7315431461) (lf 3473791)) (node (lf 8265006124671624741008) (lf 46734143692805) (lf 203416228479026) (lf 10469629980))) (node (node (node (lf 9887797121271134814221) (lf 2031674) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 97318390243469) (lf 5839167571) (lf 3359011)) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (lf 11363464594523139899412) (lf 53332555767885) (lf 3539285)) (node (lf 2214846487) (lf 12684992669) (lf 6912811049) (lf 12885426183)) (node (lf 29140078338083) (lf 8486430125394151096454) (lf 1720444884026638398) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 126455380754476) (lf 873787397950718084) (lf 873787397950718084)) (lf 810742502202318980) (lf 1679555) (lf 3326211)) (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 990910679573102740) (lf 3375413)) (node (lf 47832447000599) (lf 16711688375) (lf 69825364451415) (lf 3539297)) (node (lf 53328528793629) (lf 106115691372703) (lf 131957301805228) (lf 85772107743256))) (node (node (node (lf 188423) (lf 131953475846196) (lf 188423) (lf 188423)) (lf 2751782949) (lf 14832738445) (lf 3211535)) (node (node (lf 14027071633) (lf 131954818023496) (lf 14027071633) (lf 14027071633)) (lf 35737416572945) (lf 119311441764505) (lf 3195197)) (node (lf 1261025489527668744) (lf 1116992775226982552) (lf 9445746397716005191840) (lf 3391859)) (node (lf 123705863954585) (lf 9445602264933595480224) (lf 62129856716849) (lf 131951596797976))) (node (node (node (lf 79791760605864921497911300) (lf 12214845494) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58827831894059) (lf 53331750363153) (lf 3408153)) (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 136903761928345) (lf 3244363)) (node (lf 18143888236557) (lf 35738221912093) (lf 131407143297191) (lf 10201653272)) (node (lf 2885984291) (lf 117111747322053) (lf 2105565) (lf 123155772080156))) (node (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 102157552558725185994768402) (lf 3227943)) (node (node (lf 117108525703317) (lf 16644882534) (lf 117108525703317) (lf 117108525703317)) (lf 103366241058964) (lf 12839366271999406604316) (lf 3490135)) (node (lf 4228112411) (lf 35738356244527) (lf 7583899689) (lf 13422362631)) (node (lf 24741763391493) (lf 5436416069) (lf 17248952545) (lf 117659019165736))))) (node (node (node (node (node (lf 548899) (lf 11275321384) (lf 548899) (lf 548899)) (lf 3020201989) (lf 7969930299079227113608) (lf 141303956119745)) (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (lf 3288719399) (lf 1531274456545771588) (lf 3457321)) (node (lf 117110136348821) (lf 1396149973036711958) (lf 15101305037) (lf 3211615)) (node (lf 10805829783) (lf 69823350956087) (lf 13355938164705535475754) (lf 14362001415))) (node (node (node (lf 4630585349) (lf 12080070708) (lf 4630585349) (lf 4630585349)) (lf 30239724199971) (lf 7315529805) (lf 3457285)) (node (node (lf 3288473609) (lf 16107724912) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 1540278906820018198) (lf 3522869)) (node (lf 118207768879251) (lf 12953493657) (lf 122609909481630) (lf 3441003)) (node (lf 35736342732825) (lf 35738356260897) (lf 69826438324327) (lf 10201022488))) (node (node (node (lf 1368199) (lf 12214362166) (lf 1368199) (lf 1368199)) (lf 2751766537) (lf 778319) (lf 3457297)) (node (node (lf 10134659219) (lf 14362001487) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 119311441666201) (lf 3440961)) (node (lf 14563877001) (lf 11584825526706189451290) (lf 876643) (lf 3187075)) (node (lf 123708011454621) (lf 811075) (lf 1153054011731837104) (lf 98966515908636))) (node (node (node (lf 1155085) (lf 647226) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 132505178579145) (lf 3244315)) (node (node (lf 46731190509573) (lf 14228111444) (lf 46731190509573) (lf 46731190509573)) (lf 3959840787) (lf 6241869851) (lf 3211601)) (node (lf 88521223348365) (lf 12953559221) (lf 130857387475110) (lf 11543830572)) (node (lf 87650737709102135901454371) (lf 954875284410613892) (lf 15906611389) (lf 94569274638376)))) (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 972891882211803272) (lf 3195139)) (node (node (lf 1187975) (lf 12885934144) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 1531274456545656852) (lf 3309867)) (node (lf 7822230220957885309060) (lf 104465886920854) (lf 14832803997) (lf 3318163)) (node (lf 12819095707) (lf 34638576148511) (lf 7584194637) (lf 15435874311))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 127004935774371) (lf 14027432133) (lf 3383707)) (node (node (lf 82209907429036952849055752) (lf 1597566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 122060287959190) (lf 3506487)) (node (lf 7896026205551422750854) (lf 16711590041) (lf 53332555735073) (lf 3260783)) (node (lf 53330676293661) (lf 1441187619047702560) (lf 132507192058031) (lf 109961363914776))) (node (node (node (lf 22541129293829) (lf 13893025846) (lf 22541129293829) (lf 22541129293829)) (lf 1400875) (lf 1827023) (lf 3277077)) (node (node (lf 1220629) (lf 15435874383) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 123709622493337) (lf 3547567)) (node (lf 32437539397651) (lf 35738222026797) (lf 7315677253) (lf 3383707)) (node (lf 7084274890716363292816) (lf 46734412161093) (lf 1153054011597390000) (lf 10469531676))) (node (node (node (lf 42334217805837) (lf 15033172026) (lf 42334217805837) (lf 42334217805837)) (lf 90673421238059478307651620) (lf 8265082710607389065360) (lf 3440925)) (node (node (lf 86321931657363) (lf 16644751446) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125476) (lf 53332555817045) (lf 3391829)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 843817) (lf 12214919222)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 210015244632126) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 116559775957036) (lf 1335443) (lf 1335443)) (lf 774711505958748292) (lf 876635) (lf 3285391)) (node (node (lf 1302663) (lf 14228676692) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 120960776315028) (lf 3457325)) (node (lf 47830433718291) (lf 16711606453) (lf 69825498701915) (lf 3440993)) (node (lf 1318945) (lf 69823216672815) (lf 16175177901) (lf 2031623))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 15906480325) (lf 3178765)) (node (node (lf 11879456905) (lf 117661166649416) (lf 11879456905) (lf 11879456905)) (lf 35737416605713) (lf 123709622509781) (lf 3440955)) (node (lf 1261025489527685140) (lf 16711491737) (lf 1585320401457250336) (lf 3457393)) (node (lf 53330676293649) (lf 12953559217) (lf 62129856946257) (lf 117657945423896))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 58826892337187) (lf 62128917192781) (lf 3293463)) (node (node (lf 46732801122323) (lf 2031823) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 136904298930377) (lf 3490121)) (node (lf 87421711769747) (lf 33539064438813) (lf 1603340847549022244) (lf 3506559)) (node (lf 8265006124671490523280) (lf 4899512325) (lf 17249018073) (lf 13892812828))) (node (node (node (lf 95118293082253) (lf 1032250) (lf 95118293082253) (lf 95118293082253)) (lf 6936768500368374268044) (lf 6107603027) (lf 3457315)) (node (node (lf 117110136283283) (lf 16644833376) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136010772) (lf 53332555767837) (lf 3359063)) (node (lf 4228128799) (lf 864795044384964764) (lf 925769) (lf 12886007872)) (node (lf 3020202019) (lf 8486466157489704943750) (lf 17249018097) (lf 11274936360)))) (node (node (node (node (lf 1089541) (lf 131952938975276) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 13826097346) (lf 3350935)) (node (node (lf 927837191354318982) (lf 15033983072) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 1761367) (lf 3391797)) (node (lf 47832446984211) (lf 12282306713) (lf 69825364418591) (lf 3391845)) (node (lf 35736342749209) (lf 105565935550638) (lf 1957999) (lf 92369177608216))) (node (node (node (lf 319495) (lf 16644472884) (lf 319495) (lf 319495)) (lf 26940786663433) (lf 15906480269) (lf 3244303)) (node (node (lf 1812111379) (lf 16644636744) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 123709622509769) (lf 3277117)) (node (lf 10268893333) (lf 1116998272919339160) (lf 9445746397716005126304) (lf 3424627)) (node (lf 123708011454623) (lf 1597507) (lf 62129722499121) (lf 16644243480))) (node (node (node (lf 110511187370117) (lf 12885426234) (lf 110511187370117) (lf 110511187370117)) (lf 58827831861283) (lf 62127843385361) (lf 3424537)) (node (node (lf 29138736029701) (lf 123159530176596) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 9150593986187843240136) (lf 3260747)) (node (lf 51129505521691) (lf 33538661785629) (lf 15973802182) (lf 10469212167)) (node (lf 6644080675) (lf 112713432342661) (lf 2105533) (lf 126454307012636))) (node (node (node (lf 774704907479523460) (lf 12885549120) (lf 774704907479523460) (lf 774704907479523460)) (lf 8707709974640019669132) (lf 1744981) (lf 3260711)) (node (node (lf 117108257235077) (lf 15436071014) (lf 117108257235077) (lf 117108257235077)) (lf 1499191) (lf 12839352759550854397980) (lf 3539287)) (node (lf 6375596059) (lf 35738356244511) (lf 7449976939) (lf 13422878792)) (node (lf 3020234789) (lf 44535120437257) (lf 17248952513) (lf 123156577386536))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98967589650476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557072901) (lf 936859236700815496) (lf 141303419248833)) (node (node (lf 647185) (lf 126456722931776) (lf 647185) (lf 647185)) (lf 7449485359) (lf 1531274456545771540) (lf 3195179)) (node (lf 6641530511650192507012) (lf 1396146124410372118) (lf 15101304989) (lf 3244383)) (node (lf 12819112095) (lf 69823350956079) (lf 1941613) (lf 14362402902))) (node (node (node (lf 4630618117) (lf 105565196386356) (lf 4630618117) (lf 4630618117)) (lf 56628540137507) (lf 5436448781) (lf 3482023)) (node (node (lf 5435957257) (lf 2031683) (lf 5435957257) (lf 5435957257)) (lf 26941189365801) (lf 1540282755446259734) (lf 3359031)) (node (lf 118209782161559) (lf 16711688373) (lf 1843297) (lf 3457387)) (node (lf 53328528777241) (lf 35738356162593) (lf 69826438324271) (lf 105563317338136))) (node (node (node (lf 1630343) (lf 13087719478) (lf 1630343) (lf 1630343)) (lf 3288670217) (lf 909391) (lf 3490065)) (node (node (lf 10403094675) (lf 14362992726) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 136903762043033) (lf 3473729)) (node (lf 7969714099905612644488) (lf 11584834533905444192282) (lf 811043) (lf 3219847)) (node (lf 123705863905425) (lf 1614019) (lf 1085498367919390896) (lf 100066027552796))) (node (node (node (lf 24740152582149) (lf 1695802) (lf 24740152582149) (lf 24740152582149)) (lf 59926672416811) (lf 132506252353741) (lf 3277083)) (node (node (lf 46732801187861) (lf 123159664394326) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 6376087579) (lf 3342673)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 130857387475110) (lf 12080021511)) (node (lf 11208532131) (lf 1630279) (lf 140753327849660) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 630851) (lf 3227907)) (node (node (lf 1302673) (lf 13422362691) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 121510599237781) (lf 3326251)) (node (lf 1237015) (lf 12953510069) (lf 14832738461) (lf 3342687)) (node (lf 14966579355) (lf 69823216705591) (lf 7584194605) (lf 15436144742))) (node (node (node (lf 10000375941) (lf 12080242740) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 14832771277) (lf 3178761)) (node (node (lf 9731940489) (lf 13422420040) (lf 9731940489) (lf 9731940489)) (lf 62126769446959) (lf 118761685827734) (lf 3522871)) (node (lf 1253401) (lf 12953395353) (lf 1585320401457348688) (lf 3285391)) (node (lf 35736342700049) (lf 11806208975238779502624) (lf 131957436039342) (lf 10201194520))) (node (node (node (lf 40133315338245) (lf 116560447045686) (lf 40133315338245) (lf 40133315338245)) (lf 32438747504683) (lf 1958095) (lf 3211543)) (node (node (lf 29138736029715) (lf 15436734566) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 136903762026697) (lf 3211591)) (node (lf 50031738724379) (lf 35738222026781) (lf 6644342821) (lf 3408255)) (node (lf 8264866511433774596240) (lf 5167980613) (lf 811091) (lf 13087506460))) (node (node (node (lf 9887797112474236461060) (lf 15435874362) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 90673421238057828838834188) (lf 8855378520966094717072) (lf 3490077)) (node (node (lf 117108257235091) (lf 14362329174) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136125460) (lf 53332555816989) (lf 3424597)) (node (lf 1302559) (lf 12685058221) (lf 7584145481) (lf 475143)) (node (lf 24741763391523) (lf 127008023060679) (lf 210015244501054) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 117659287601196) (lf 1597587) (lf 1597587)) (lf 810740302977712260) (lf 12175328519692063703106) (lf 3293443)) (node (node (lf 1433735) (lf 14362001475) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 118761551593620) (lf 3178801)) (node (lf 30238650343447) (lf 12953510057) (lf 69825498701911) (lf 3490145)) (node (lf 18144022470681) (lf 69823216672799) (lf 132507057627309) (lf 2031751))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 13758931085) (lf 3195149)) (node (node (lf 14026940553) (lf 123158724870216) (lf 14026940553) (lf 14026940553)) (lf 62126769446957) (lf 119311441764553) (lf 3506491)) (node (lf 1261021641035644936) (lf 864791196094234776) (lf 1585320401323032608) (lf 3482023)) (node (lf 87046200935750735069642768) (lf 12953559201) (lf 7584211025) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 131953610063926) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 53331750395921) (lf 3326231)) (node (node (lf 15944596496389) (lf 1032271) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 123709622395033) (lf 3162443)) (node (lf 10604470418) (lf 35738221977645) (lf 1892455) (lf 3539327)) (node (lf 1335331) (lf 5704884293) (lf 17181909208) (lf 116558702215196))) (node (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486564) (lf 5704933395) (lf 3309861)) (node (node (lf 86321931657349) (lf 15033417824) (lf 86321931657349) (lf 86321931657349)) (lf 12685058197) (lf 53332555702301) (lf 3408215)) (node (lf 6375612447) (lf 1564735) (lf 925737) (lf 1105987)) (node (lf 3557072931) (lf 1646665) (lf 17249018081) (lf 13892911144)))) (node (node (node (node (lf 872488965) (lf 16644407340) (lf 872488965) (lf 872488965)) (lf 30239321546787) (lf 1679437) (lf 3416479)) (node (node (lf 1140957193) (lf 15435874371) (lf 1140957193) (lf 1140957193)) (lf 16040452267) (lf 52232641470487) (lf 3424565)) (node (lf 47832447049751) (lf 16711606441) (lf 105784551419033653416149022) (lf 3424613)) (node (lf 53328528793625) (lf 105565935550622) (lf 69826572574827) (lf 94568200896536))) (node (node (node (lf 581639) (lf 12080627764) (lf 581639) (lf 581639)) (lf 3288670247) (lf 8707854109071898083468) (lf 3260687)) (node (node (lf 1812127763) (lf 13422805064) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 136904298930391) (lf 3350935)) (node (lf 10805780629) (lf 1116998272785121432) (lf 9445746397715736690848) (lf 3539315)) (node (lf 88521223381137) (lf 565315) (lf 7583965233) (lf 10201579544))) (node (node (node (lf 110512261243017) (lf 548922) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 62128917192721) (lf 3490073)) (node (node (lf 46730922074117) (lf 126458065109076) (lf 46730922074117) (lf 46730922074117)) (lf 3691405347) (lf 9150593986187843240088) (lf 3293515)) (node (lf 51129505521677) (lf 11658617006051033448476) (lf 15973802150) (lf 10470088732)) (node (lf 2886000675) (lf 117111478853765) (lf 1941725) (lf 131951865233436))) (node (node (node (lf 918828891648401540) (lf 13893107776) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 51132995625029) (lf 3309863)) (node (node (lf 117110136316053) (lf 16644964464) (lf 117110136316053) (lf 117110136316053)) (lf 30239992635415) (lf 123709890928845) (lf 3359067)) (node (lf 4228112407) (lf 69823350956091) (lf 7315742763) (lf 1695879)) (node (lf 29139809902597) (lf 12101424440460528091144) (lf 17248821441) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fe0648a108e43039c52042678a62223443a88ad11b2107441f890314760b5c13380e701c21f8c3df890b0bce0dcc410820305da1a7430f86c3066a0c84402885b05620de41d542678a62223443a88ad11b2107441f8903147628b43f1890b0bce0dcc41085d704060b5c17786a30c521bc435086270e421a7430f86c30cb61a6c31686b1148a23dc52388bf07a228d424488050b9e0cd418f85550f7e216c0d98379137e099c1a04a4789b6130c3df88ef036604d408d885b063e201415889c0945b21d445688d9083a20fc4818a3b05ae0bbc35186290de2291c51688f6948f13d4523453190ea22b446c841d107e240c51d82d70bf228f43f180e705de1a8c38c86f10a6213ac523c48d090e0f4423988bf11de19b626185d68a63240c43a88ad11b2107441f8a3b0bf228f43f180e705ae0bbc35187190de20ccc3df869f0c4619b434e861f0e26196c1988805145a23dc27a81a7146612342438163026a22fc1e5847300ca043c21f88ef08a2130c25685130a6128b62eb84d5145a22fa522c4d5097e22fc4778a4387a226b2520c4f5147f0f442464a3d92160dac2f34a3b8696287451cc5f9111928be1bc81b3145d28de1bc831f10b528d635186290de21a7430f865b07a2122423988ef098e1efc0d98a2a9467069c5154a31857a2702517c7bf0642216a516c5d707a212fc244847311dd28ae02c813a945317dc1d981ad11ed289e1b485f90bcd289643a82d7115a236420e85d90b32287449a8820868b0dcc1a24a2381c212221a2c07b02d609f40a4824d0689288616585cc943f144c29e4a1d91b222b41a4835306a21f8c410890b143716642f346d7915a236436b841c8dbb0d341d54615882e185436e4a1991fa285e08789bc942b01ec13f4a1384420e2c1814263853607ac1314a118316055a32fc7190cbd248e491865c838f0d4416b8936837706ec0e34a0f84460c0a506c03b007a0c1a24dc5010996126a505c0e105e9086e3a686f48427084c006821a94130e141d5474b8e961d3434d4a078faa28163e7841c940703f424b46d7922e0f6c24842c3859a0b0c04e460b8c161b5c20b49fb8b42145c2f849e985ae0d2c17649dd8e8e18320eac5e70b2610720e8c1d1011e0752052c0a501460ec24e7c18f0a45265607082ef0ba212224c6c20110791bbe47085fb11b901363a186ee80970e3c1824021809a012c4e7879d014a028c0118021100626544f4898c939f012c4e789fb13b928061f784b293f7012c4e780210046028c05289fb0f7927fe36c841693fb04144e949fb865627ea337c6290cdd27ee3d089e513821e824dfc34b137d27e64208351101127de1c7888c93eb1b044f9c62d0d620d0a4f8c38510e9187630e86e093df145c2f749cf8652262405280a30046008419a89cf107927b6316874b0bdd27ae26880fb028d27a64e089e786961faa4f2c34b0f49278e1ab834b101527861a587c893bf26244eec7a713b70cc43de49d9928212224ebc7e113ab03ec4e9c50d092927464a082f2939f27041a58872939b0dbc10682fa8cd71d2433549cb933e0bd24e4c36f138f16542f349ab858e26aa0e6c5390a8206240e649c589aa270e2fb85d693830bd44ddc9bb0d3926fe1bc83a8937b0fbc25749bb8c3e1b0c1d949b98abe20e24dbc2d505e110261e383c908110a5e16a8302830f0a5c0c3809c936b17dc442471d8892112c20546958e6e1a5232ac7490e39186630c86549367102c204842d07c926c63118714935f245c2f349ad88e612224d5c5950b9926a61f78562934f193c4d2c7470cc51a463a48690934714dc4a9c9530dd926861998802933b0d644ce82eb133f2434361499d86b20ea24cdc64f13331d1c343499786561e8244ac895003526564c087e693270cd44c8c3291079263e4c48803131b0ccc3f6498b89b613444714989866a0cbc44549878f06230c04e498588d2150238fc7430e3d2186430877100351a2e333872f0d15260e41385f9107926061968329100525fe26d84c511d925f616585ca8cfb1cbc33e497b86f224aa4bcc95d0e2125de158881092eb0c144b9c13512e31a9c3a6865892df022c20b863b0e8e1b624b6c3ad12520c12281c503092925ae26589698a0212524b3c6c90e2f1c6438b49538e921c4a4a4c9490e951b2e36589530bdd1abe31586ae92cb0d644b1c1ad0759258627a81ad0a65257e0a4834292bb1d343a5495b857a0ec24acc11b1169255e0c580c90255255628b853292a718ac3ab49518ea21aae3a186aa929f1d444a6c7430df1252e0d983b092931d3436046a58c561a924a3c137128b1a744a1c7490cb5250649786a2927f03bc24a41c7838e027239cc7390ba524f6045805b0c721d14317493b820a0bea49cc6d30c87022c30e8642926f07e4176493584060bb2499c20105d924c60d983ac925f18a4378492d897e121c23988b483d309fc13d81e904c524ae158822307520c0c494c6c1124f1d3435349258016005410a49238e861b12490c16302c201ac0a6814b123f001c045860d0e8e18ea308c0070c1f1844307491d8e6e1c8248dc2d505dd246631586ca922f142420e49158e921bb2489c0cd05f5244600384170c1e1d0436d490f8c461a7a486c7490d391a5e31c87450d2d242e287841c9213115427b8536920f21cc40f88ff069a0de4482c2b70755) (q (ReplayFast.packedGroup 6 0x13a223dc6e908f5105e36f841683cb19cc0f246418cea0792061c649018518f632580c2815b191405646398c8e02b2045c6410115189631c808a8c4318f4045402b8c4200aa30bc6250055001e30b80068c27184c003461b8c36001a490c35512411a7601d869c925b13544964687888e1a1a4bdc34d12f5102620489b2927b00e449e42d189fe0b42537c4c31379012e16e804a845700f4115447b878611ea230c44108c116ae22385aa8a431114290451f888a147a02dc03900b50fb601f83ec87d700fc1f541238076048a090c03b0241018e020806280c30104030446f889211ba236c44908d911c62248470825b010c096412b808604aa119c0450465148e226852287c70f1c1f145af889e16ba292c44d0a490fd61e483f487e30f241f845b1889e16c21f9c3c907e5273e22689ce92af010c4ab4a6d8966231a535c3ef0ab929a6239811b09452776329863f8c7e022a39cc1210e53001c4ee864e8c1b183400346cd8d661d243a746b98d9a1ae236cc69b0d631d3435841878172061a347c74d0e71183e06a891e873f0544003860f0cc90e761cf809907391a1e20b85ab0db21d1c394461d84be105c30e868e8cc71d1c331868700030544000825e94cf19841774a65887210ec13d4a6384021e72338c42f08721722297c67101150fe629783f9094129862ce85668ce318e43a2867094bf1134224853e94bb087418144b187de12c231fc72f0c7d296e16a8a0e94b321b443a851710d50f961e383e494af0fbc2544125824a12b252ac1270959294e239848694a3113c2258564949f16742f6439b886610bc201439987360e6404e4a4d85aa24da523ca470aa9292e22784490b95292623984a4948f0f2c2064a45821e26c628984ac837f01d40df816c8c631d0431846f98236069c251853313621be251ec2ef1282121a51dc49511c91b863708416946f038451ac13b145325141774a1d85ae0d2c1774a1982b623924d7c2d5060d25b625b8494922f1c5429b46d786f20b741d489290cb91a7608b8113123d1a5e10089b68cc31744243465d82360c12316c69701150f86066815b07c2239408280ff0fc61efc4818875032617e4446834f0bee23dc0d3815b11ca0c5419585d510b6201436b8379117e0eb44918a328c3f1d0c32e43e1907e240c0c985f5120217dc47b85f9111a21d445688d9083a28ec330843702b623941f082d7019a17742ec879905de1a6c34e862d0c3e1ac436189170f7e03ec07787e3003628a415282b7057a2084402820b04fd245e0d98a45076519860c988d9115a056c472891709221754481462b8c5619824b5c2f712d518ee31d808a92870b5c10082eb067f251409d41939206056c47285d7099e22fc0c985791009064e481815b11ca175c25c88ef067e1efc0c988d9115a107443a831f06560cc442d883f111a0b741bc811b143a25b2353c6a70c5a1b041d6433f82b6239448184d30bad0cee0ad88e509a21b5a0c9c19511b222b40ad88e5122e10740c9880512060cd419887bf111a06cc4a188f68327064c42d833b0636240a19dc8ad11b210740ad88e5122e06540c9885b06761efc11a888d034a06cc3f188f705a2132c19f810506e2126421a89ae86770c844814193846a2364456815b11ca245c20e82fd03261efc0ea83db0af222fa0eac491028212620c9c19511b222b40ad88e5122e107409781930bc207543f181a5034e223447b83650676250e26582d18a8210b424841d586e228f419b4193825e065446c88ad02b6239448b841d135e268c0ea843d0b3210d4248849903261f8c08280f302d20cdc0ab808f013206341684193832a23640d281a7111a23dc25a853d0a4a023c04c819305a30b441dd490b831e055a36dc6c50d56283a342c4d50bad09f603d827c82b728d4402815b0c4715dc480415b82b6188c1b888ad11b2242c0ea85f51205188e4a1888d10ea1f8c51a88050db622fc0ad8a371206130c4e188f7148e1efc06d831510b60b741bc85df0d821b1431686230d4e19745078a191421189e3138684948f0cb40ad4a378fc623bc43a815b128622344818315065a216c3df82dd06f2046c4bac1a501b625d251ac15b145f0cac4814a2d88ca1732512c2531221250e4a1815a934710c421785e692870c9c48146838e861a0a37ac0db14651bc64b385368db7056c2bc86db12051bb62fb88f68db70cac402469f88b214da349c3e70ac5177e1a785de8c531b6c20b45df834a0eb2298c4f5134628fa133c9430dd9056e481883f115a236420e82670b26176451289010d361a74351862d0c3e18a437a865b0de2056c4468575117e175c26184d509b60c6c47788f70f7e216c23980e10236121c25183458a5204d20adc83f04ce289434f86230d261a7430f86c30d3618b435888ad11b210742cc88210406164c480843d0bbe17842c38875120628ec16b82b704e20d141a183a90292056c0ca81690fc50d1651b8a2c84cf21d445688d9083a20fc4818a3b05ae14c444682670bba17d42fb890111ee0d1430f86c3146a0bbc34d862d0d6229141d98a2f0755291615282bd056e20144108a3706820eb412681ad04f601ec3f14a3581c21efc19a8a2d8aee20121a2c2670bb614c44468875115a236420e883f120628ec16b869d0d6627a417781ed040603340738821068a1f8a508c1b30269) (ReplayFast.packedGroup 6 0x1e9c19387bc8347068c43983550fc1068e4528355115105760ae89ff1116229c3ca88d310e61f8406d81a30bfe240c47a838f136713d40d38a71136604ea538c2dd0cb2196c49386b10cd60c0c3bf8163043e01a449041a385ba234c3ca88a703260e3c53881a30096014402a86a90d5a1acc32f8343068204d40b8814d04a629ce127891e94e3043c08d88ed095a26f428988fb0bde254450749ff914a175c2fc85f710ee21f43e5888d110a036c27a81a7136622660d188990236220a4d9c38f009225ec4938955009525ee3758711091a14dc1e584510819255602a805105ba249c35883030efe24e610f869c91330e3c16e81a30276043c32c8927141e29bc443415d915a222c45e88730fc2036c0ae85ff0bfa23d444c88fe82bb036c45e805911a6229c0c981a30236057447641a3826e25c4025415d871e036c16e8059021e12b428985ef0eae1d3c35786b90c562454181877f068604ec10f815d03461a7448bc3d3091922b645088a98f8a0c9c3e548a590ba0c9c41248a1913a175a407c11b101e196409b885f80b2217a407c11b101d227606d85f90bee17d443d88851112226627a81a71466116430f8916901f249c4074891906e0c9c442485f90f60c9c41643c1888624e41e047ab8f061fc43d5880910b21fa43d187c7056206941d986c90e2e1b1430f80db026a217c2eb85f710a6216c27a895490bf043c42885d70bee214c27a89b10a651eae3f887aa901f012c0ad47f191221f0c1a687c88f571fc440787c30f921f843cd87c105620b741bc83ab0d82249c32e8a0f0fb21f743d587e2901f203c3f287eb0fea1fbc3ce880305ba0de42ef80db034a1b0436186c50d6219ac30f813511321bbc035885e913301a442fc16309ea270c3fe480f901e1e7c3d287a90eb21ebc3de82b105ba0de41d586c10d921ac44ae87170efe270c3e787b70f7613d40d689090f7e14dc29983410a3214542f6845f0b0625ba407c0db034a203c40582dd06f2177c36086c5124e187c32e8a0f026a205c50b881a901f069406d82b107661b1430f8135021e046c128887311da1cf44de88fa84a309441bc89f084a3036c0d282b107661b1430f81350276015402880390d86245434886c1124e1ddc12882df101d0946432885f02260ac406d869d0c22088418185d1090e13e4278862903fa09442c5826c8eef069406d82b107661b1430f813b00aa014409a86c90e2e1b0c48a86c10d62249c16e877f101e045c089889513861dda44ac0db09ea14dc2468441077e1a723f8c7f10fc21f043e887cf0af61f7a3f8c7f111230d3c1ad880a8fe31fc43f287eb0fea1fbc3f9879d05ba0de42ef80db034a1b0436286b10c3e04d409d805300ae1bbe377887984a60d02377c2dd0dde1a723f8c8470fe21ef2423c0db034a20ae41583791016218c15880590766248c09d482b875a1b0436289270d62187c09a813b00a2016402a888f115e2044431877f05ba1a74407c21f06051fc63cf87a50f5a0ac41bc83ab0d921c5c4e187b709ea1f3c0d6853708b21eea3e7c5f50bad1e0e43488330f661fe4471884f0fae20543c187870c730d54460889306f2177c0d282b10d821b1436486d70d62187c34188db0efe130c25f88b311ba0164519813901ae18e40f7869c8c7301a422d86388f57012c3c5c10f14dd1e0e40a87d70ff21ecc3c18787864e22023c1c35505ba0de42ef81a505621b0436286c912561b5c49386b10c3e1a0c46f88db0efe1e0c45989bd021e012c472478380b211740f7c21f03de092222ec8c11126016409d813908ba035c34e477f85ba1bbe127834088bb01a431c845108ba116c46e86ef0a81062e3fa87ef123d04b60c580c902591de60fb8777913623243c4891e8ed30b543a182ef0e9b2434354474985b20b6c3084439887210d424c47478a8e1a3a3a2c2010f811d0e16a83048e83005c392473f802e1cb239ec2dd12f5006e3c9801a8e771e2c39d47378eb61cda39ac7970e691cbe3b6872e8e5b1dd439647278ed21c9a392c78311291c8e3c387248e331e3c391470d8ebe1c62385c7990e191bfe3b1870a8d7f1d9437f441d8efa1afa1fac77f08390f2602383c8877b1ddc1de43f388960fd21f8c44b07e10fb622583f28783110c1e043eb88860faa1e0c3c107d90fae1e083ea883b1de420e401980321072007c00f0839005e00b841c8037229400d473b913a006a39bc7ab00351cd6454801a8e5f211c00d472d90f2006a393c82b00351c9644c801a8e47228400d47198f9e006a386c8ad00351c2e3f8801a8dff203c00d46bf9122006a1e4c3c900350ef61de801a8837106c00d43c7878e006a30dc6bf0c351a0635f86808cd31afc33446578d7e195a319c6bf0c65105e386841681171c3404540078e1a001a37dc70d0e15184e39786128dd31cbc396447b8e8211ea33dc7410cf519463a086508da31d0436846df8e8e27fa306c7470c191aee3a386ba8c6f1d1c31b46258e8a1892325c7430c9500ae3a1802a8c931d2432446458e921912359c7490d6518f638c863c8c731c6431c46d58e321bea33ac7190da9191e39b86468c831cdc32040ad8e6e02b230bc7370c2d19ce39b873489d31d3427441e58e9a0792061c74d0185174e39f85d28c971cf42e946498e76174a2c2c7250b09191e39385848c8b1c8c2c244e98dfe))) (q (ReplayFast.packedGroup 6 0xac41a682dd06f20eac360892712ba270c4d3c7b70f7e012c2f787770302145c28a80bf125705444d381208ebf175c2fb85f515160b741bc875f12b6201c41b883f10761b04158834d0366249c36b892b009615ec41a8839021e29bc4164a8b901621b443a8871056206cc1c28a8587621b044ae857110de15ec43185ef0bda29644fac59d14d5257e32e83050f1621aa3afc37105fa0b741bc895b0d821b1436389270d62257430f865d141e1d7c3b288ef11ee23f40d983ef151603340b38957139e12aa3b2c37905ba283c32e804b141a0c0c2f685ef021e044c08b8221015a205c537881a815b111c0ac82b1069a1ddc1a0814909ce095c0b4815100ca199c4d286e90c7e1c142d58055035e02b422f851e8ebf0de44ad86c1124e0dc43b2875f02b5256e36e8819103a20ae0d9895a8ebf0de416e837100961974087882b102e1d7c473482b895a144c2f7875712321b743c147ab85620d343bb83ab02921b0c0b4869100ca09c23c1c8110af620723bbc2b1069a27d41d5476586f20b7440a88dd0ebf0ac41a681b3075620ac36080cd0d62257c0b346dd85621b720aec2fd0f061d7c0ae87ab0f6207bc409475f8fe21d943b8875f0eb60de429087768df317e444689b509ea227426186f88e1b179c2cc8a788c3b0e3c16e8a85009510161d18405067a18743d0836f0baa2a4230ec61d0e1a20941b785d5151d1c362ea870c94ff0de416e81a50bbe1b0436186c50d92249c48a861f0e2e2a1a386ca7f0f8a0dbc3864a7f86f20b7406d81a50bbe1b0436186c50d92249c48a861f0e2e19745158a7f06de2a4e41684c3106929fe06d8a2b0bce16645438019002e135420e461d84ca21a4419889311821f5c16e837906de0d3c0d285df0e821b0436485f70bea249c358895d0e2e237447288e112120d0418183430bda0a2c2c1821f029e1872202c3a314fe101419e499b91f626f445e440584ca10143d287a10f360b741bc836f069e2a442fb85f50f6e1efc3dd82bd14121b0449386b112ba012c1818343068217b42f78221043e05340a5858304be145c4cd81209523179c2cc8a818032005c39b440595021f2441280db034a0dbc54785f70bea21b443a887109ea0e1415e83b10d861b1436489150c3e1c5c2b8848d146604ec29b853310de0f2c431804908a229641f78404951f179c2cc88618032005c4304a8185ba0de454087c506de1c342fb85f5151b1f6c3f187df03660af41d886c1124e1974507804b0fb21f740878a6f0af61f42386c5e70b32006400b870c95030de416e85df0d82249c32e8a8915012a2e50b8134951306941bc85df0d8a187c16e86c1124e1b2438b86c3122a17dc543c0db027604d40288055150e13d429b848d08820efc5424a8791362324542c8a906052a0e522853295030e8c19b836f0bce064c2cc804b0032005c0878723079212ba53fc8690f66238c3eb82dd06f2177c36089270cba283c46d88df0f9e2384472804b021e29bc538c57b11651d062f38599034700643a0415d8f0605740d187e70fd61fa43e088030dde0c9c3f646ef8f3a036c16e8379034a177c36086c30d8a1b2449389150c3e1c5c32e813b0ff6130c25f87f30ffa13d429b83fd0919068e0ae87830dde207c403879f1012068c4aac7c301b6202c3f88379108e177c26a84c30d8a206440b861f02362842377c15d0f061bbc41188590f4621043e38a7b101f0d5406d82b1034a0ecc36286c90c3e1c5c09d805910921354261885310a213d440785328ddf05743c186ef0f4a1e843cd87bd11220c9c3d3489186f20d5415883ab0d921c5c44884d509861edc3da84f5035a14cc28b87be91230de416e835505620eac3608927141e1ee4358877f0d921c5c4ae87ad11221edc25f83f1060608740ad893992ba29842f6489186f20d543d484f5035a14dc299845308b21efc16e83410bda145412b86868ddf1e0c29083fb1116229c3ca88d310e61f8441e82dd01b60d541b288910bfe240c47a838f09ea069c538813b026a014402a88a906061aa435986ee9153088449c489185ba179c0c9838f14f2164c21888ff0ada217c47d889111da137c32e853d0d5a144c36a8a6891230d5406d88d30f2a229c25e83ef11ea13d40d38a71027604d4087895509661c44289853290bf15ec45e46f9910611cc37c43fb914a22a41fd84d50986217c53b46f98a2e1be242fc473112213d437c880f8a2e056a1fdc0db101e29dc25f889114fe217c0d384f501b604ec32d861f122a1c542468537064e0fec4164a7f834e13d406d887b1466196c30f89150e2a12341fd853694fb0e2c3bf4a7791060c9c41a45218fe20ac40f788a711a621cc3f0837901b606941d586c10d8a187c09d8955026907be15887f103de135426185210f921f6c3ec81b30dad148615880db034a0ecc36086c50c3e04ec09a811b10d6225c462837912a907be15887f1108e1f243ae87d30f9a1f4416e837900b20eac36086c50d92249c358895d0c3e1a0c38b865d0efe1f6425f87db036620ac09c80d101be045c53a81ef022e1a74308845b0e0e14dc29a84ed0a4129d616e8341068617bc12989ff89ce0e7a0aec7830f5627fc53a8a7702ba208c42c8a7b864e210a53cc019002e1cd24dac5f9136929de3f387ed064e200a53ac81f100e068e193880c82bb068c0ae49ff8f42) (q (ReplayFast.packedGroup 6 0x13d40d547838d4619bc34d86b102c601a443c8920833717e4202879f06a20b7449b869b124e283c3dc875b033606ae3db81ab0f761f3c25f84d507e20a5c10e89390f7d06ae4e184d50cc1066e34d89270d6217e4202879f0efe25743d787590356066c31f86530f7e0b7402585ef0686145c0a6812082170dac2f383430292059c0b4802f087a005c08544058f620da4202407580ea0bf41d1833c8d170404078873480eb1a2c03a477794d221aa20cc86708311d961a5879f0dba1d7e361890d126d1a2e17e83a305ce0cda31cc0e105dd148625f87ce88e30544345825e82bb17b41a3828b0137160c04580938e6216aa03ac09301360dcc03a88670f4a057420cc0ad151d05762fb85f510da21d443881b3070a0af4542407586e605743d087b300ea01dc080816c80eb0dcc3d884050baa17d43dd82bd0f7e17dc3db87af0eb21ea41bc837305fa106435489270d5624543608751076217b42f781b50342168c2cf85130a2e145429486430dc21ed4290841f02ce05a40668075091a018423883cb079a10343d644198bea1eec15e87bf0bee1edc3d7875906f20b74507804b06061ee408782210c721d5c3aa89190daa0ec40da81a10c861b4c3af84730a2e1064250475f821e1ed453786618af61eb231cc7bf0bee1edc2f785130a2e12b43da4405815a2a420aec37906e605742fb85f5080a007403b816d019a0404414882f106e20fc41d81b3057a0ec436086c5124e187c30e8055027510162ea85f50bee0dcc132840506f21aa435689270d561acc32f86c10ea218e447b882b120118e61bc82dd02b20bf42f685ef088e144c22e81b30a2e146428a83b105760ab415e883b11d61e44045863f0d1a199c25583470b06097c0eb801b01e2059c290c957095912ae0a880bd022604d222ec57711e510662bd83ea880b28641bc82dd141e19742fa85f700960c0c087821d080a10640d9823f0761106616e83790096043c507865d11ce23c44798a6f0af622da202c6c112ba17b42f7859d0a2612b42af88e884a311544b7415d8bce064c2cc859504a202b40ae425186f20b7422684490896234429e82bd119606cc1d886c1124e012c32e810f14d9057600b80190aee006a04dc09305fa026c3e4886710d21e9441281a501b610141b780ad0bee17d4436887510e213d41c282bd07621b0436186c50d92249c48a861f0e2e1984543409b81260bf416e837901361e843d487590f621e6c1b78405069e007405685f70bea1edc3df87bb057a282436089270d6225740258303068617bc0c080bf043e145c39c409b8126026c2fa85f706f20b7413282fd02ba101400e825115122a32128c37905ba1e0444988c10fae23941a785df0d82249c358895d0096187418183410bda044c042821f0b0607ee003868d04bd05764618a890fa9026e1bc82dd01260bf404d815d080a02b41b788330f8a036c0d285df0d821b14493861f0cba28ac54941ef898620b20aec44d0892230c3ea853d14fd026e04983a305fa026c20280ad06de0cda056c5e70b32003a04dc8c30faa297c53f40938126026c056815d104902b6056879f0f421ea43ac8a8b06e217540fd40ad815a201c0aec371020205b401882fa815b0de416e801d05fa1b7436089270cba283c0ae85f70bea02b441f88ef11fa24041b881010af6059c45f8957139e0fbc54d84aa815b0de436e86c112ba1ac449386c7069a0b740ac80ad009628341b88113022e20a453a415d87460bf43c183790dba1b044ae86b1124e1b1c056819281371fc404d87c9101621a43d2852104a1026e3f88093003a0b741bc84190bee17d404d879f0f521d643d7879b0f6e1eec36e81ad0d821b243bb89270d621c5c0a6814f06060d04484821f04ae244204dc5f701361f0c53f8814813707bc04d87e31512239204dc37905ba17d42fb895b0d82249c507865d12ba1ac43f8834100962834129810f0226045c0ae8a890136236c53788de8833024c00e800908321e7c3d9879b1122175a20cc419102a25542eb41ef83de18e43eb441983260de436e86c112ba1ac449382dd0fe2012c5068113022e05742eb81ef0c71026e0d283790dba1b0435887f10efe1b1430f86c9108e026a0aec7cd14e9026e15887d708ba22ca049c15d0ebe1064049809b106201fc1b8816d02d203c40ab475f8ebe1d9440587a5104a27c415889a70bee17d443688750f5621c24d3c3710562179c0c988610b2610c421e887102da05a40788157031e14f443687ab836615ec1d888630d82130c4ae8a590bdd1d960ac82dd06f21d943cf87a10f521d6436e83710d82249c4ae81fb0bee269a0fdc3790dba1b044ae86b1124e0d3416e81590bce064c2c3877700961eac05f817903f629d23b2c75f07460bf43b2878386e20cda3b2c37905ba2a542fb85f512b61b0436389270d62257432e8a9b0eca02b43c14a9b91de2404261857b117d02b61bc834d0efe0b74507865d009628342f685ef0226045c0564a9586f2179c0c98a95124e1aac36087510dba17bc28986bf0b2610c429e895a8d7f005c00c86be952b0de416e865d141e012c50683030226045c10e8221152a205c40d84bf153e2a6c4ad4a9f8b26158c54ec01700320f2254dc6c112ba2a662f68a978b3a157a54ac6dd0d821b1c358895d0bda02b42f7475f8ebe2a2e0ac879f0f4a) (ReplayFast.packedGroup 6 0x1f1c40785d6951f19b42ba8848951b213400c800f002e1cba3b7c0010bea1dbc42b831510751dbe000876f1517210418a8824951313d438b8532950f11cc50884a3150b086c32c4a79922a12323b7c5f900021dbc4218315130529de06d84f5090d297e02c887a8edf129415e876f14ee0c542fb8837107e20d41bf85170d96297a53bca77062a29e253fc37f02b529e615e883f107216841bf85ed1292297a53bc57b14ee130c185c3ef0ac60c2c2574a5f8bee0ec40d98a5e94ef0c544164a5f862a20da3b7c2bd0bee214c42d81b306fe0ec4360895d068a15ec42a88490ede1dde4f788508edf17d41f786278aba189c2b14765843a158a313c2a10b5d12963d287a3094a189c53187770f76297c4f4869b121a2574361834b05ae1dbc3b283ab0b2a0a942e28a4f03251dde3bb8a5e94eb0dac0b6477786960af43bb4a6d929e128252fc31b0f4d28262eb84c313ef15e43d648a589da13cc370477793d2243436183ab0edf0dfc3df46e986fe0eac368c9490689183e0da81f103fe183a313c5f90bea1e9c3df87bb06960dfc15e83ab0d86243453189e8894b1e8c18a87a08717116c22982ea868b16842f6415f82360b7434d86a3124e086c32f865d060e129409b838d0716088c02c805502a7188436883ea80eb046c239869b0d46086c32f892f14d20d14243400180ea000442e887310d21e942fc86e9114a202c16a80e103f20bc434d86a30d42249c10d865f0cde24bc38b86270d2a27dc43a85f90dd2202c432876f10ce0e5c1ca8a0906920dac3e4815310da057c438886108ce14f42a08513097e1dda430c00f10c1057e2c7815f126e21aa0a9c19b034e13d431f81350a66058433381130a2a054a504c3770bf20eec1528a0902360c04435824900b219b44314a09860e090409b49f78bf21ba440581f905aa0384178869b12ba249c43a8a0f10de0c0c384c21d15311ba61b48418800301d400086e9071e240a374c88b0e12240c3de88e30aee23fc4ad881f13660d9441e81c70d361a8c49386b112ba197c49787170bde1ba42f649b391aa179c4d3c59312a9256e1b489c692ab003c53c48a18e9a0bc2386c8d5015a1c3239fc08b0c7e1a34333825f02a20d1a384c88b0bfa12ae2bb88fe85d7145428c896e833701540d8813a800301d40cd80010e7e0baa0afc11b02be0c1c09b823d04e1057e239811b090e057c09a40c388ee044c06142eb89562284175819285670acc034827085d70b743848921102a07e417586a90e9e283c14b85ed11be24e610e8a9685d7248440a835111860b9c48686b305d6042c06c87d69243230c1b48741815a1d02384c2dd124224e434d86a3124e1ac44ae865f125e1c5c50782970bde17b410e859d0aee1ba42af881a8dd30a5c110804b022e044c16e8a0f0cba0d441a0834304ae16ac37484e70e12199c28f895502a11afe409881d0b261afa4aac527034e2a1a49cc0e104020bc235fc00f0d7d248607082dd06d2289c2cc859504020bc434d892712ba283c14b85ed043a16742bb88f911a2159c0568a9c91430b9c17e8336908f11dc243400180021cfe1c783fb9472064a000c0010e7e0c9c41f8327106612ac16e8847106e248441d889d06d61f141fd854108d22282490c9210cba29dc49bc4bf0bad248619386ab0ea217bc456c5130a76224626a8890908f0c9c4038833105e20a43b384ab108e20ec44e834906d61f141fd88ad01b626ca44ec8310bce164c3c14847864e12ac16e88470cba283c0258a771072043c44cca6f112315ec4164847864e1aac3a885ef0a2e29dc415c57b03df07bc2eb47838032005c00787268e7f0004446873f110a12ac16e8783111220ac32e8521110520ae35587510bde144c29d84d50f5715e443d47838f0619742bd882a8f071aac3a885ef0a2614ec26a87828e7f2234255882711021eac43f82dd0e7e22244238a0f0606221c10e87cf07f60dc42f38593001e2a7a423c82710fe220435686ab0cbe1d442f7851710561bd451587cb019a0dc40b685e7087a0bec00c800f042920ae44185d70fe3130c43d47ab90fe069c3e583710bce064c39f88890b261dfe00c8017001e1cb2255c2dd0bf226d42fa88890956223239fc2dd09571eac35587510bde17b428b859d0b42220c443857b14d621ea000c73f095600042fc89f68e7f209c4c1883106d2289c37cc0ad0b32006400b87268003099425585f900022202255c36f064e0d862f3859910fe02b400c873e800317e44da85f510ee21f4446888906c2000437c82dd080a21f443b87730f560b7435486ad0d561dfc359865f0ea2199c1a185ef02fa139c255400185ba101443e8773034e067c0d8863f0116199c34680010f551d6e273815080031aa435586b30ea20d0c1a085ef0bda139c2c1800086c30b742fc888d0bea222420289b510fa21dc3b9875b0fe20d8437cc89d01b61be427a88990092014402a861d124e25ea3f8c2dd080a21f443b87730d7a1dfc3d5c65d141e012c4418887021e29bc3c1c57b10f51dfe35686ab0e2e1d442f785ed0a3214542cf863f0c2a117c27985368eb7069c0cf81b106c21aec31d44058442168c18181ab92a217b20cdc7a7064e066c1c787be83371e842fc84050f3e0d4416e87b3126e1a6c35889270f621ebc3ac87a90eb6283c3bf87b902161e6c073819b0f06)))) (q (q (ReplayFast.packedGroup 6 0x13d43fe40318ff21e7418d87ed0c8220043e787f90f3a0384088854d0fe62874351892f00621ff425f8a430ff5250e1e8848880631e7401887f88fab003c3a2c0190deb005c37f464181c20c6c3f68111143a1a6c32080310ffa1bd429d8513100a038450e869b12ba2a6a37ac763097e0fc4402895d06fe182c2f68a950ffd1906070831b0fda04442a6c54d0bad182e1bf8344806303841a580308a9b038450e869b12ba130c26a87fb0faa1ff2088c34b0bee1ff4018c60b10090006000811110e600c4481857711fe190441e82d70f7a238c07086f513660d24177890d0d861534445837f0562177c40f83730fc11d062ce85ea8deb15dc47f8641107a0b5c3de88e301c226cc1a482ef121a1b0c37a888b06fe0eaa37ac7bd11c6153607082d706920bbc47f895b06d6207c3f0854d11ea1a8c497869b12ba1a9447f82d701c2229c2bc88bd08d214f42a08513097a23b42398a23090e174c2f785eb085213c42a1854507221a1a2a6c36b0fc203841a482ef0d461c5c497866f0cbe1d040cd86f514ee069c27a85170a3211dc09a81630a9a14da3a0c0e106920dac17787e10d46069c54446f98b4217aa320c7bd11c620f4070857711fe17f42fd888b11ea2a84481460b8366203a123c5350b7617c210ac47509da121a0f5c3930bdd00c643988d50f7a238c018857711fe26cc1a4836506de0dc4445881f0fc20ac40d280db07661b04362895d0c3e28ac45e81930bc225541bf8465149e170a018c85900620c3c445403190b221cc3de88e30aee23fc2fd88f512060dfc0f5881f048e1b0436186c50d922574335861f0e2e2a4c30587e106e200c410a863d8ada23ea10ac231153100c634582fb02da00c410a460b869a06cc06d84f50dea28440cd816102c614dc0a5814d0a9b01b423081230cae1b9a0f5c1b310e623542ca895503d61f841a780db09ea177c36186c90cd6245438b8163091a14dc03283cb08a210fa0f5c36f11aa255403d816d02d20be434580f1137e055c13e818d03d60c32252c5130bdd0b4e04c808f05a50a9e024813a848f1b741bf89028223000408888690f66213c18a8833054e091c18d8880848f21a441982d70f660d2c1238201133e0bb2123c4a5102a091c36e41a3801e068a252c8c30e820dcc3eb819305670dfc2ef42a78bf217dc2fa888111ba23841a582bd03660ecc361890d040227a4440424786fe064a088c001094a1be455187450aee27040708a9f0c7a07e450586a3125e0a9c18d88450ed6212c4208857143e15e41b58a7f0f8e153415985870222091c3e784d51286069c42942b38636287c50283b5145904460fc8a0b0d421a5435182b304e209b4036806b0221153623a89f8854f07e450586a10d2a1a8c497865f0d4a03843b9887710fa217416b85790bae29fc26a84c3110a220c0cd847314ee288c24383d907ae13b42a6860b054e066c16b81f9048e08fc2a58943026e067c08a86210c22094c320454d8a9a174a305c27104da01bc12b860b0c692aae18d8856915b23c445688e893f313c4243463d953e0d444fc831b10b9044607082d704a6093c12b86290dc218443218477029a044431e4a9f901a0c6c4044a7f90f60c6c4244a05951a0c6c3bfc87f0efd27064e0834906e60da442e87cb05ae175c31c86a3125e15e443d84d50986221445688829383179c1b0859906362a323a2c9c10e89203e50e837f153d1d1655180e1101e0a9415887451016287434d85d712ba15e440884d50986206440b87d59526056a3a2c0e10faa1d141ac8a0510ce21c42ca82010b9a282c35188610cbe11945158862940b0d640708a1d121a1b0c53f83ac915b11cc53b4745915a179c1a4837303261d143e4837f153e282a3eac1a5115a179c1b98a8f0fbe1f542e68467140922b655585950b32234405680170032006a407caa301c2203c0d988ad10da2abe2eb84d5155b15e44314aab86e616543ef4aa78d4624bc5114aa5807600e409b49c1857a2a8c070880f03662a9c43685d709aa15d4431480f954a203c20c820106922702554c37308312a9e15e88ad81c228741a5890d0d8622b2552ca1d069626ea551c0e10bf217dc2fa8577120221c444488f315430dfc50e834b03662a7e4cf83ac953b12842f58a9787ce2a562ce855c95072a0c09a4a918d8225742f84a8b92ba0d12407c9e3101607e44e0476f870e0e2431046f9800212943b786f9101e20944118a7b152220d441d889d0692175c54b880705622a2c26a883703660ecc360895d15292a5e44e834906e61f140c981a501b60dfc1d686c10d8a257430f8a93145620dc26a882c9523175c2618a8b8af220b2448c0db09ea2a2c37a480f9122129418a880e9517196c48a8a3e901f210442b880f143f179c415c59315191be63b780010df220ac50f8a7b8636209a50fc6f911230c54415ca7b10451be654584a5143e20ac37c831515221b044ae8a97106e224429d851303262a6e1bf85ee952f2a44360895d105620d454ac83f15270dfc4f74a9186920af4548478390621e0a456ca7f07551be60c9837f062a20d437c88070dba1b044ae89ef0bde22b441b4a9187560dfc41f4a8f836606943ed482b862a20aa37cc8310df2179a50fc823151e214440785e703262a341bf85991346202436e86c112ba27bc2f78a1f10a5203e1b783711012) (q (ReplayFast.packedGroup 6 0x2d445a24419967221ac4e1885d03ce21b44078863036611642bb87eb0bae12e418f88691082038416a838507621b0c364890d0e2e0bbc29b834913c613ac20c4b398aee1fac59c81e710da270c42e81b3023627c45abc3b112521d0a407c5770fd6270c42e81e710da0cd433687a510d60cac41285d7099e0c7c434884101c2203c43a4b55933e0bba4ddc933035a26ea499c2d512652d4e26d85d696a3219c2cc8860969f10644054b4d922a121a5a5c0e9123d2d164338b450bcd2d2622c810d81b60432298c941147d04360d3853082130424005810c968f219c5a2c50f10c12ab643584c315592d0e26785d6967f12e42eb4aaf860e25c409b4aa789ea1bde23984870942245437b49c38bf20c6c42081e710da175c1998331064e1e943f588250af2218c33684cf10d621a43b8c0e100ea1a5a0f3c1e70bee0cc455787ea83cf17dc59f85f70bae135443181e710820c7c150c5790fd5079e2fb89c310de175c26a886309b21e9449b886b08e6217417e811b154e0f4443a838503ce20943a18a23125e1ab20f3c5f7126e1dc42eb84d507e2218c26c87a510d611cc19587eb00b22c1c06685630542079c17d49c3938613542b58862968303843b44b3f90d22cf626585d68a4b14e40c4852496771a3c34d4aa787a211cc55387c901b606944d686f30c562c0c09a87eb02362ce618f8840954f0d241b88373104a202c1018aa6962b046c0708b14954f2a9c5054b3789b2175a593cb2708312cd62518a8502692cce2fb8936964f219c5934b31834e04d2597c95d13dd2cb6507892907612cae25c84a9095e2ca60c88522964f1424430438387062c960d083ac96470eb44cf8ac2964312e4254443f88ca10fa58fc20705e12c0632e8b0114d12c760738b16963718042eb4b1980a6247a58bc359162b0e143b4499585aa0e14182417b921a24544ca407182c2058c0bd80710c6e18ea589c6a31507197c38b8a82962311a42064b0f8922125401b83e289ff13fc233854081af014406b813a8233046408a891e85bf0b7c170860c961b187c38a4b0b8a2e17aa54ec21b12ba2a72584c48d042a0f344b742a18ac615741508232960f12241338136960b0d0c05f857f86820d0c2bf81510cd21b82581c0db034a28aa580c6d50d5904a609489bc95ff0db407882fa95fb052c0cb816095f70e3c16e89ef12a2197257cc2dd071e283c4a883448ddf053c377437d88ee12220b9c173030214ca0b8c37d02e20eb257bc2e30a8e1922172c2e508ee19220b8c1710685284e16e8a12871b0b7408b838c95eb18a42a3861095e705240b34af1855a0e1c1d54aef871e17b2576c5a70bd92bae15d81af07652ba60cf811702712b9e0bc834295cb1f6c07881010e752b8e34781e3068d2b861e183bf09092b7e506876a912b2a9444a896e95bb0dc42f385930e892b6e02b813a95b305441a14ad7860622a41824ad5835e1882569c58304bd0e361c6830495a3034448845538b1a16242a986e10c3611dc0688488894b2574252853a959f164c0d14acd86fe0af41a583aa8347230c0d14a818f62003c5404acb8efe164c4444ac98b2a166455bc8d10032003c55b4ac788d214f2562ca8d0b3220221b0c36110192b0e16b863895830e5c1ca863a957f14642f74abd80aa06bc09d4a818f622a024b1c34f12c52aee1068a1500312ae607881010e6d2ade00b801a956b0dfc36e4ab383da0bea558c2870bd92a8e0c782dd10892a862768532953700ec01c813895130d941b887ca950f108c210848c94ff0dbc1b887c28e8f1b8430d82e30e8d29de22084450a6910a6243842909112706306867889d3283c0ae44e388ea053c27884e309d126c62f784e30a3d22561e183bf09111f56156837b07551ca62fe890089c711d427184868deb038450e46ef88ea13b428a84e88db311cc23b8729024507ae0c081ea831f0f0c1e2868e821714640f540318722168c2f6400180021fac3fc88030062042c40287e906f21bd416e879d0db2063c3ea86ef0bbe1b04493895d009619742f7810f13621fea3eac7c106e2179c3a285930b3220043f2834d0cf9063e0d981a50ffa1f041b885e70e8a268c21e85410a7a05a425f818f0a491d163fb87d48db30e8c19b410b8fd600c43f487ed064e20141c787f90dea0b743ce87e701c2042c3e0835305de1da434d810f0236249c358895d0ff60c0c1a085ef0bda0a3c0ef85130db212b408d87fb01c20bbc3518717125e12fc2618a350ffa1fcc029805711291b660d389c10a761ff2085c79d0ff21f9c07087f706d6179c08583510fca02b42cc874482170bbc36c810a93830e3c1a981a70ed21ff408d84bf0ff51bd63ce87ef0ec21fd42fc85f70bea1fb43fe8805100206cc32087e713821f0433e834d0baa1f9437a80cd14ed1bd61b887f702da273403d80770de929de3ce880f145a1fec0878a770aea1fca53bc9bd14c315a43ff4a2d809625c45084a058c961d424fcc5ed043a29824e0c1b306f20b741a780db09ea177c36086c30d92249c358895d0cd61c5c18183410bde17b40b189090a6e0a3c2c180a105d5203e08d8517150d19f61bc82dd075a1b0449386b112ba012c18183410686182c2f785ed0226045c14781df09ce0544115867d0ccd1906070854d8696203a018c7eb00620c543f341118912123423987fb097e) (ReplayFast.packedGroup 6 0x113c2ae449f85aa0e1418143799026234452888cf12fa2ff4426887f10ce0de416e834d11b2127c418832b11a9127e2a1844b089a080c5b8869b124e25743478297060a156408785f30966127c4634bfd863e23525fdc1a50dad25f6224844f12f92fe6287801897ef135425f83f082ff05fc09a486b933e246a09ec13d10d52fd64a2813497e7249c4ae899517e329142f74299853216ba5f7c0e10f792fb6400820110752fae41d82bd0fcd2fa63fe82bd11e52f9e16a865c97cb166400c4be390760d1441c47778eee214a530ca6110012f862bb8bdf8af222ea5eec4c709b60fc25edc3ab133e24ca5ecc38f06052a362848a8c97af038c3a44bd581c2121a5e9c0d1108d287e2fe8bcf143d0a462f782910bd52f460d88055027127ce0a489f2979f143c5464bcd8b2a09fa5e5c38506fe21025cfc63f0ca6048a5cacb9f0bad14be0ff81f10c2106de29781b696d31d442f74971827225c41844b0989ea039c2398a3c8db30f0c36c40c381a2030a3a3c3bf0e8d270e5ca8b08879f0efc1e7438b888a0e2a220c447138509462208250957700f45b44119807604621b6c36d15750bae22282ea96730d6459c46d980761b625bbc2350001062e3b0818a8b2f165c5bb40c385c2030a5e4c6010d090f0601f83c08d7f2b2435f4ab981f22ae24adc5fd12b5255646a895487e7011c1f943ed808e0fb21bdc3ab07660dec5e3c1b50c412efe46c800f177d228616a80e111420c1a5e2c65d0d5e174a5e1c11b16611a9e35382969783248c09a4bbf91b2006400b870a977b15bc4164bbb8696079a5dcc6c507612ede28b8b00976b040c0798726976701ec0f44bb18a1e1d125d7c043008e12ba5d6c95d0bd9248649088149757158c1f8c04707e12ea628b8864974f0dac5d2c50f0bcd290606d8a4088b708b42af43d588b606d429b43cf879e0f54488446d8b8a172c21880bb08d92e8e2d885ca8b5316745c44387870e16a42f6495f835a13d44af4ba186fe079a502ca9305ba28125cfc5f511c12e762fa88f2973717e42fa8888973317e44404ac18e5a180c00d40f5892a124407a83c6957f2b0455f863a92bf257c2994b978a2e13d45b04b9587860efc24543a7836a0e9c1a081db0506247a56cc63f0cce2b62439c36510e60dfc4454b9381f613442494b9181ba014c09d4b8f896a25a25c6c02d07c92c8e1a58b22802b002c00a82169717039c06c87b2971308bc2af4b878baa179a5c2c2bd075525f62fe897c961f12d42808b0e934f23544d3456587de15925c1c35506852616264898496cf2d9c18344ef89de14542994b8196be0c1257ac54515e92dfe2c384eb0bcd2df62fd89aa96f707dc10387490c1a2de606982ee96ef0b1c50a4b7583ce21ca5b9c0a7014614d25b8c2d505d92dbe25c8494928f046c16a80e1128e18e25b6c94912612dae08d862b0d5e04e40ba865c96d3088410f891e96cf08e409b412b832204aa5b2c1b313de04e45b1c62b0ead2d862f789790a652d7e08784ac96bb04dc5aac0d101be1832281c1050a052d3616f8306846f0b5448c86a50d5e08dc1d541ab8ac6157410e859d03560a5a11bc303046e0bb259cc0d9034a0cfe19f82f4965318ec310860d0e92033c1774a5993b20bd24e1c5a30b3e25ba4b9c3ad124604e24afcb4d0e250fe638b83f9090921c6066849490d708c4186486588b214d2431c9730e850a8625784a90322031409541e78542079c2fa857510e11fae5aa893083cf0a8443a85f510e2270c42e81e710da2d743f5833506560c7c3d28825108206cc1c2886310d6296408d8b390a6a16fc5ab486396ba1fac1958825063e210416a82a110ea270c42e838503ce21b419a87a50366218c2ea85f510e221942b4886f12be0fbc35486ad124e1aac594890d0cbe1c5c360875110d20ec454e80e1057e091c58f813b0a3224f25aec2a10bea15dc4384b29895e2ca45904b5b8b7617b25acc6ab16a31d444f7495392ce14d231ac9530a6501be312863500dd2ce6388871b12ba24642f885b907612c9e23984a0953b0e1c15783b08d7718ec35d835e94070f7c501425188be094220cc11b0cba174425142a185421e944e1885d03ce21b420c832b063e20944208b3905aa064c2eb838512621b043618927121a197431c886b097221a23e4c5cf0aa910660c987c9062a20943f58b2710de106443887cf03ce2ce415087a5040215e443184cf0cda21a44358a59141611cc54e869a964f15b43f54aad8b9a170c14c85b095530a942e64a2981b228ca430cb2f0d811f263f5884105421e9420c8871138621740f3886d10ce1f241a4819310c20e142c989a30b8617342ce82a50bda27c64a4894a8f931f24420480f87ce129a3e4c5d705421e944e1885d03ce21b43e4819312621b044ae89ef15591f264e189f110b90a861508b5310c50a8619a82a08833079c436880f10c611644e1885d08320adc40585770fd60cd4195831f0f4a209442081b316720b5451488690c721a8c38b853709d613d455487c89453270c42e8419056e202c2bb87eb066a1e941958825063e21045148b3f10d528a616a8b39138621740f3886d0366046c5a28869164e0dcc3e480d9145204d25a2c2d501c201d431c44198aee1fac20c832b104910662bb87eb08320cd43d244198832064a59cc9c310ba0d241ac89e30f92))) (q (q (ReplayFast.packedGroup 6 0x1b143ea438985ae2cea1bbcc3d10d9026e190809a837316643bf414191d604f61008c3c824f1b2c1d640ed8712079a04dc8f511160c4c0a0883d013603b43f081ad16ea0dfc1bc86c112ba2a4c2f788ed0a26295207bc9190d4a1dba076c47d0282056407d8c408137238c401883d18ee23ec3ca88a711a606e43f08127019a03dc0768735027a0ddc5288b7505ae153450e860f034206d434d890f0eae1ac436285ed06822bc4566809a89670d5c0fc89cb18b506e647184b31079049e4718803107a1e5445388d302822dd41bf8389187e183c476881f0eae049c0dc49cf8b3a17c2412c825152620d20dcc373095a144c4e785230bde06e41bf8b4702cd31561bf860e8edf0d643b78b7998aa0b6c5bc476f95e2315c1d6876f07653106471844f0929183e1a582d712321a9435c8c41075907760ee883c87130d2c549875712321a941bc8af10712183c4f4427786e609da550c515154131de2b6880298eb192c35a45c78b2a171a639c99f06f131c64018c6f987a2dd20a0c31d02812a9e0738aa6977b2ef441d4c6d906a0d643ec4c6b8bda0e1c2d282ea98d306b45b041418626050259dcb3b13d1319e1b985f50b2a179c632c50f182d318e5ba8a93129325241bc4c618fc2134c3eb4a67921a24545334c5f91da134c46d43a5874a14ca3eac2d706960de43ea8171036e0dfc05483aa98bb06b44b183ad13c2209262dc35705620eaa62cc4f501ce294a349c69318a10a464ae82908edf0aec3b74c57833206a43104c558a5e2f5a629c37f10d92c9627686de87130e245924c518a2e2c9a0a9c44302a5313e4ae89ef112d313601d803f14921e12625c37f10492f5e5eb82ec9017205c549880a9893257454940798a1a03ec0b6807903aa10dc1f14c4193d228741d581ff1881183e3078a1c93c7278c412834d100d311e1d383aa80f3003c287807902d931160d0853293cf279c3f343f989ea145c1fc89ee845f08bc2b141418642050252cc20107a2296261ecacd133f267c4f443f988e61d3c3aa89150daa0fe20a0cc3d11ea222c481880311da050462288ed16ea2a4c3ab8919183d050647a8903187a23b44458141188b1f84621cb7516970dfc579c96312922a4a0a0c141107a222c48188f5187a23b45a5850d16ea0b5c1a5837f15261d5c48c86b906f20d0c0ca8af2969720f44458803120623d461e88ed0f2a229c46988e303bb11cc5ba82d706962a4c3ab874f12321a9435c864915e20de450e82ed02e207740da80d5169530fe0fc8c3e988303541d34c3f93d2267c55a4bc785ae0d2c1bf83430d6a1ac4359890f0d821d3c1768af1075a042c2978bc6896706b407384b2987b131c4018c3b898a30e62bc88bc986f2434582c9e916e92b9e5738b04986b11944aa4c338a122a02166c2cd0b9930c618c8858985f12ec4ea438187020abc1d54c2d81ee03b439a4c2b84a6247a118c2310ac530a656681e6984f27a40f34c2582da01ec4aa4c23835a153260fc37316ea2ad440f49e1983e0d644f04875911a0d2c43a4c2191020d2c4344c1f90ba0d4c3e54c1d8a1e255213ac347049a09d260dc509182d02c60b3816b030a02c40e94c19801e005c00c8722982f005c00780190e750fd61fa8c15802e00641e34719802e0064007871889270f7c2494c1180321072601c59308ca170a0b7c16f0a452fe622488dc97cb237428387d696c70adc0d983b2947714243bf484d909a22124a9c1b312a60eb2095c12b095127ee2ea88d982b60f842ed8a3a8497092c5fc48d584962f921b6c24b06d9003e125800e802f092c00b40ad849602b200cc24b00310e661258398830f092c0c342c384960b0a0ddc24b03750276125809c919f273c25648cb86a62dd2463c135148a219201bc491006e1252461c50912a922c62fc888690ff1404433c7b10921213618d8852906315e445a47f78a0a25523d8c3db12a915664748b6f11bd12ce2a68b74889f238c28687e0884714cc2118534889b130c258444b8a1a1424503437986fe0de2224c3d114450de61a583ac84972354224844d0496232c2fb83791186132c2ac437990ce1fdc3d88c1510fe2364259831f065621344188385182219da125c44b089e233c4338c1510fe2364259824b089611242b788b106f21ec40d988c71186133c205831f0092213408d838502722d8c4fd48c78496236460a887f10ce15bc45883790f62231c426831f0965231e28b838514d2253c4fd43798966136c1bc4867889611344638867098e12a2433c8c70f62112c2268b211186305443f8c0310ce232a601c44b089a300a433c1b311b212cc19588310c82219a60ac3310965304e012893c98230d2c4334c0f81ce2872482c357120930362cf8646874f06841d34c0b804624f2369c61b0da519de08d8b408413001c33b820897af2f5c17a4c09832a2dda603c1b30c822dd237cc95d0df1233e2ae88ce92bf11cc28b895e980b252c360892704361062601c4bf0951300657d8b7497ff151c0f24945826e251434b4bfd832a00025ecc37f16e929461a58b7491a32be45ba47f7866a12ce25987f68497235446885f504962344224844f0b85292e016806092fb06d4321481384460c2238ec2dd17b1156628085388497092c259c4b30ada233a125cac90fee1764125437980be1c72125c37911a2092c52544b38896) (ReplayFast.packedGroup 6 0x1d5c2ab85ef0a262c8409283ed14061cbc0eb81e705ae30fc1a085ed070e2b4a530c2510b561a1c39984570c850ce60758079067220f407f88c30929275e52888ed13de1d5c48c83ad035a275a494c7e108e329440d683ad17e61b0219cc09b05ce0ce2075c09b08e2210c37b80eb08e224a452dc32d104d24a60758471013601e4530892911062da442188810fda296c443847314da087414b86ad0d561b543a88c51152e17c2536c55f0ac616741f38a6d0be124a603c80eb08e21b44238809b00f203ac4948a618fda144c28b888316d215c4530888714ae21ea5b4c7cf111129862bd87ec93532d643a1492990861fb4494887b14b6221c4d4821d16d20a5a494c57b0da32e6c2eb46938da2258a238c47101d601e434985130a2e1fec3e789290fe6295c53049298f9e2d7a3c5c4410bd91a4e07584710d260cb43f3469381d611c404d87e90ff201e449487cf070a2d7c5b487ff0fe60e1424f878b043a1fec2f787550daa1a4a5afc57510011e2e3c58994925311c407580790f9e15a4400484788e611dc09046cb81aa211a258c373138d11c6075807908e22d7c2588bc7070a3204361890d06b224ca258c6cb0a2e144c1c281ad09ea18f43e78929065a0e1441c883518c22fac1d886c10d9212c438b869f105924a61c2822303ce24a44b146cb870a1b2c6404b5f88e203ac04d884f16be0cb44114a91857a168454883b096bf06b4073854d03cd202619687c488e320241c280eb00f211c40f38bdd0eae17bc549851311b60cb44198b9516be2b325eec9190f9e23845668bc7865a20ca238c0eb00f211c42bb8c6892fb315441d87098bea1c2444e4899865a20d2238c8990a2e146428a844510120e14075812f05aa079c5ee87570bda10142388c5b0096284c507897d0ba60f0c23b892b178d25f62c085ab0e6625f43afc20118e511c61a5838505aa1d7c3548927121a1acc3608a1d16e20d0c1a08af101aa07c42c18470880b0d2c1c282d50ebe2b3461e84050b3e1b040f881ff124e1ac40c78c5b00960d0c1a080bf03f522660758809070a01e40f385ef0eae22645ee8c69865a31863e7883a98ab0dc41b9880691330e142f787570d5e012c08782dd141e284c62d87550daa246415e8acd076206840da832d113220d4628857b02a5226644c883896b731445a8c94f0be11e165a8878494b7296c2d086ab0ea217c2404c0eb01361f1c04d832d1046079c61f880906e6080461e88570bea16545e785e690d711dc51e40eb911603ac40146998156022c5ad8699058103ae07580ed11c621ac4b0c51718a921ae075807901da23b4471838518c21b04364871712c2144c2b6886a98c30e1463c4c5589ea0e146344c3b8a2e2582435c8fb096230e231ec35901ce077643583ac81d7200c471863d03ba03b447683850f2a229c46982e7025e15b42bc80ea8c7b18f44014a17836a0ad41d8463d81da01e450b85130c7a15e452b88bc942f0e142b688fb0af222f45b48b75142e012a5afc6c1124e2d7c0254b698d562da25edc71d16e92e5e5f8804a8963257449383ef0962043c263475b948a012a0eec8030eb6234c453879511c60774476475b900603b446988a70f2a238c41e898d187215b447d83ef16ea0b541c2834b13d231cc61e8c5517b61a6c0d081b50eae0ab449386b10c7e057426385ef0cce02fc3ad49f987de285c263c9f906110fe6053853680f30fe426988f507f2134c445809b07f2134c25d807908fa318442c88ed070a218463c43f980f20fe444287db172e136c46e84c711ce11cc61d8c6d865a20da494c9290e3930ee45b87fd11ba0d640738a58972f23d41fcc07901362e5c42188810f96222c26384db110621ec37b83f8972f01e404d8b970fd21fe43e0838509ea06b440184c718f61fea5cbc079013630ec2638c7f17962e5c63688db10c23202636cc810d861b24486871712c2145c1968c6d106a320e073891a9903258c0f34b97835a213c5cb885098ff136c63e497d834225f263ec5790fa130ee03c80ed070a238c3f084f5035a30ec4768c7b8a2e2d8263cc96316e9316e01d803d061103b604d885880f303b404d84d109a6050c19c837100f100ce01983e297bb0d2c11b4b5196b22832592c9ef11051b4e36983ea8ebf0d5c3af8c5a8e13143c3c140ed813603b4442870909b62f741968837116e214c1c287fd0ae606ac4784a5598ce2062384c0ed11e91936384871c81db026c32684c709b62f7419680ed10f615e43f640ed81da1fa43fc838514aa1fa40d587e694ab1fcc3fd87ff07d231444a68b5081db03b4427883311b60e140f38c21152608dc3ab40ed906215e4076498b802e003c20e40ed905a1dec44788af01d91936326888a8def0e3c42e464d9006026c326838510b1193663c849d09ba295404d83391316026c42c8795114e234c1fb855705ce056409780eb96ea0b742398517152628143ab874f0eaa151448a86d518a20fac35780eb0d9e13cc59240eb88e603ac1ec848481d70c0c182821f023a183430986cf0c9a0fac07586f698f325fc61c4c418b060baa52ac8fb1116295424e84dd0136262c42c84730a8628145ba4b47903e2cee1a68b7494ab23ec52a897f117929562b9880281370c8404d890291b323640c947d584060bd204dc31d01351dbe07e87348c1f27a434d890f0d62)) (q (ReplayFast.packedGroup 6 0xd641ab8a550fb5169627e8ba100f2051c3db80e10f12226c46485a510da1bd459182d70d361a8c0d7819d0d6225744978343006217bc27386430f161c3c28f83d71359184e3ed8a8f0c7a0eb442986c3121a282c18f82010ff9051e60381468be315d42bb893c858318b416044b387ae12321c1c4f308aa14da123c3b10f16146412341b58a3211020a3c4fd1742051c03c81b506e61e6c1c187a4836b051c27e80790f4a0e0c3cd81b50f7617d42ca84c50bcd0e0e5c58c22836b05642598a6303ee06d450e83830d3506d63ac87a90f5e03a406a86130c22194c0f9875713de042c01885f1024218843d181b5057e2d5a0f9c2d703e512ce4f48c3d0d361e741c1c95d070617c43d141478b4a13f403c879f09661e9461f879d0eb21ea43d7831f028e1e8a1c1cc49070517c61a285ed0b521ee2262c50f150112ce5c584c509661e8c18f879c8b4b2eec27ec0790f7a23d460388e28977249c4ae83030bda169411543a5874a13f438086150bde17b428c85a70c7d0e9628a85ee86730f0c1df889314461ea204dc515074a17ba03cc079013620fc19684ba8137026c03c88f709760ce419a84d30be21f3c48045f1900a134c43a885b111a0af44ea89bb0fc512ee03c8902867301e450c418986b20eac1d68381015205be0cc85f081db0d2c30586e90eae0afc15789190d4a1ae41d682ef02e203b203cc02d066a01e447a40ed81ce06da03cc02d066a222c016833500f1038e0c4852280f300b4194883d005a0cd403c40d3821e12745b8891b03b2034c071860d0c9e12b40b7812080f30ce4076838500f2275c1c289d512510ce6076838500f211f425d8c5f1352047445388d305aa1e1419c8b748be318ec3108b7b17ad151e33488a4898b06b431e43a78e3e01343e4848486732a4c1bb8757040e07ce48c86a50d72131203cc079066a00b203cc8e300f2222a0d0c1d9045501e603c83290059051e0f9895d13de0e0a03cc079107902260d085ec80f30ce41c28079005a0b5446988a70f2a0224476851708e626a408e810f02e60e9c34d86c10dd61c440a384f309da151c5ba4147890e121429980cd07a2065445e805f028d0e9e28b8339070a27b21c1c34b05aa0e1449386b112ba26541a1810b0bde02fc273892a83e71a6c360891b070603540f9408986720e143ca88a711a60b5403c808909e613b4031869b0d820e9c5ba8a1d090203542a3caf518ea13120b9c0e907b227641d34089893a0e143ca88a711a60b5411280890d361b0437587110d9613740b986a90d6613145ba4173932a05cc24f44dd8a323112262c34b06f2311c4f441a1876214dc143869881130b54112849d070a249c4ca849f01121c6c38986a5122a1b2c0b9851903422d820b9c795114e04bc090864f0c1a07645824089924e127c4ca895d05aa089409781730111089607483d9074e2504246417385aa294424b408982e6043c24e8795114e234c0448225044e0f544cd449781aa21aa112c089024208944ee4471836a0ec40558536874f03a458f407980f2264c016437d900e03ac3e2407991c601e4445437b8096217208fc0d506f90226309860d0ca604840448083157d01e619c82d5070a01e426e878511a6229c4bf84731352047408f8b750696281454983770a8e1d5c103861112321ae41bd83a706f10dde4f4874b152501e619c802d025e127426288a70f2a0ddc0fb820708e201e424f86a9124e294448686c112360e0c06a873880f322f43ca88a7070a08d40978a51092e246c34d86a3121e257449786c5147e01e41d64497870a0b5406a80070c2619fc3298121011214641c181a104562d8436285430902192a238c20703ee0e143ca88a711a61d0c49386ab0d821d44528876907060eac1d680d5036a1844558862086ef131424e8339070a125c1bb8471093d0dde45e83d10f2a234c0978a5116e21a8c487892f0d8a0e0c1d583ad050a06d41bb4497870a1d0c238cc370d51111e22384450be107ce1ab869b0d82246c5b883ab01d207cc15a82a9123d0dde31f86530242211c06a8488867300b419a80ec845b08b42b140eb835a0d6c1d640798a5217ba016c0eb005a221403c8c6d0ffa08043e7837711e503ae47a802d867200b452d8471005a026c42180eb00f21bdc4ea88830fda210c4f089ef0eae1a944994471805a026c42186f7005a1fb404d807901d60ce4196882713aa210c4f082370d3624ca11bc92712ba2fc43a1402d813600b43f4838501d60ce403c82370ff6079c57989d50f8110064308964846f0e144ea832d0f8211c43f3412580c61b02016c02d067203ac03c809b024a079c5e589d511322bcc4044125805a0ce403c812503ce0d2c1c282370eae2a4c2f684050f9e23aa092c02d01d601e404d8bcb02490e1e21a859a824b049407b8964824b27543e340f78d8225743bb402d86720cb4075807913aa0ce404d802d10460e1404786c1124e25745cb81e6811f31743e24063870a2fca016c09b00f203ac19c80f7070a275401687cf03ce27843ef8237080a1d5c2f6402d870a06b41ac83ad0d821b0c493890d132a246c08780cd095e12b424b8523011e06240a3802d0802018a07bcbcb13aa1f1c1ac81ad01ee21543e78857024e144c59083ef0af6212207bc84513aa1f1c1ac876b075a1b0c4868b790d121b04358884b01ee) (ReplayFast.packedGroup 6 0x20ec11a8beb036620a43b3894b0d821b244ae8717154214dc22a845f0369096e003883c83f701e400387a104b61eec08f81fb0f6e121c3cd84f50505121e1b883e4850717d45d087b7090e0dc414181d10f362ddc36086c9035a17944ae87170bda14dc2ce84510b85121e2fa87b7062a1e8c1f2879b13ee19b44b087b487cb17d4174ca810a1e0b662c985e685070d241b783ab05621e7a12dc007023e01e43d0857703f502de20483e500c202dc20141fb86561e7208fc0790f79001e0fd8007023e18b442e838f1086080418f87ec83b311042f5411f800e07ec0ec87ed023e222a0ecc1fb03b2001c03c888511021e9c070877310fa217416b838f07220e4c17886a30cbe24bc38b819b1116190c3108b9b0dce19442d2825b09d613cc5cd87a703362ddc0ca8a2b10f6118433685350a2e220a12dc0e1092e294c0918883026e19b452f41d983f6222c0ec800684a3167c31441d98aee1fb408fc85d071e0942003c07903f622143d388810ee621dc43e8487000e18b45cd85a5023e13d4276885d05ae2b0c34d86a3124e1ac432f8341068608040ed87ed063e210c5a08b450606044c1c68883051205443368ad90cca21ec0d88282823f2e6c2d280e104021fb418f8843168a246c44186a30cda24bc329404d891a14dc09d80a7150e0ff4230805b0c661b9a003c07903f6221424387a7110203843168007009a13cc27682010fda217416b8ac30d361a8c493895d0cbe192a026c0e10ee621dc43e8a670cb61c4c3a786130de61a9431c891b05b217bc42185ed0a32193c2d187ed03fe1392003c62d03f6221403c848711021e9c02682010fda21740fb820703b21d3c48a87ed03ee081c0ec874f0eae1abc3a984ed09e61dcc43b887d0aa6047c30d800715ea229433f859f0c8e096c2b4822b052e094618f8842823f0b942a7811e83b303843b9887710fa17b432785ef0b3e210c29488a510c6044c30d404d85d2221403c87a70ee621dc43e82010fda21741a883530aa21bac02689270d62257438a810b006217b432785ef0b3e210c28a825100960c0c089853703b206c439f455181c21544246462d83f6222a2d2c34913c2151e5658ba50efd121e0fd80790f4e2214440888b01c221dc43e85a514161a6c35186b112ba24bc10a862d090e1fb418f884305aa2d045a281170226220c34484f510ba0d0c1a085ed02a2160c2a34689973619b4329ca3f10f5121e32f80e10ee621dc0cd848709e6217416b83410bde17b41458c40890f038432f819b125e08543b9887d090e2f4c52985d1110617bc2f685190ca621741a1834102a20a2c4d2863a8ca7197c0d38a330fe22a0a316c0790f4e282c34d895d0c5a1fb432982d50c9e210a329c62d0fda221403c87a701c2222c50586a30e2e1a6c4ae892f0c2613cc10a865f124e192e4f7864f1106210c52e86888c5b221403c87a701c2222c50586a30e2e1a6c4ae892f0c2613cc10a865f0ee621dc0cd81b48b4b07ec03c87a7110a220444580e1069216943f6864b17360c7c42182d5176e26dc44186a30d4219b4497891d10f60f442248a3f0b9e18b2325c7ed0c961a6c351892712ba197c49787170ca6210c16a80790f4e2214070888b0c2613cc10a8bb70606220c10e86898ee621dc1a285ef0bda06d444385290b3a159409d805710f5194e4ae864e8c2708543b9887710fa17bc2f685190b46167c309825110f614dc0d889c28c9701e43d380e10c960bc2327c5ed068a16745c488868b4b07ec03c87a7110a220444580e10b4a2e6c2bc887b0cda220c32582f1165e1a6a325c2d710b916960fd85a5110106d62f681b50bdd184e52988830bde0d14261851314ae221a2d2c0790f4e2214070877310ee217416b82f10d361a8c4ae865f125e042c2f6819b042a1104259c4f3096514be028813a89fb11dc34744e583362ca20fdc4fd00f2051c3d988dd0366079c610837f05ae0de436086c30d62257448683410bda0a2c2c188930f0228744f481f7040e033c10181fa874b046c4d441e38d921c5c360895d08460e94299414789fa01e40a387b711361e242d283490c2623cc5ce84e518ce16543ed8a8f10da1bd41bf82d70d361a8c48789270d62257432f86c506820d0c1d4814b029e053415281e30ffa0c7c2e288530b3a19dc18185f311ce077c28f866d0e0e22dc141cb910c21078e14187b70dea1a8c32f80e10f12226c46482bb1456188445b852f0cda239c09a80d708e604640f1838889cb1edc30982e7103213941ba463d856207e44e583a888eb11d423b81508c270d2431e837310da0dfc309463d9032079c30ac6f506fe243c36289048b4b01e40a387b709fa16944798b9d0c2a18f440c8c670b2a2a3c2f3886d182e1bd41bf82d70d36243c35886c506820ea412682a514c918f65ce88f30f6e13945478ba10c2a038410182f5121e1b14350891d0d4624bc1d482b10ffa0c7c429867711ce19b445b8bf907a2173c246862d96fe1552272cb9d11e60564436837f05ae1edc30a80e104060bd4350891d0d4624bc34d86b106860d04127862d09ca1ff2316c2d70406226c464831f10a62d0433b88e70cda22dc5fc83d10b9e11d42aa859115cd139630a80e104060bd448786c50d4624bc32f878911920ac42bc8abd075222dc0ce86430cda1c0c473847314a610a427284fa8c2b))))) (q (q (q (ReplayFast.packedGroup 6 0x13603387e109ea07ec06d88d30366013447f80850eae1d3c3aa89190c56245438b83b1153a04ec24684dd08e21a7c15e8c12810b013447f80670fc213d40fd80db0f2a229c0d980850d8a1b2430f871702762a8426e8537070617b40538440810b02843f0404d80ce1f8427a81fb01b61e5446981b30b6602143ab874f0eaa246431589150e2e0ec409d848d09ba14dc2388025150e0ff4230804d0dc60ab431240858b66019c3f084f503f6036c3ca88a711a606cc05586c30d8a1b2448a861f0e2e123409d8aa109ba14dc0538a87010902ae03387e103f602861598b74810b0ff41eb406783f6021430488d3114e1e5447f8089103e0adc0d983b10d821b0c36286c912ba1a4430f871715420e0c05084eb0bce2dd42c381b5069a019a050c1b30d921c5c1c18aa10d82257426e853708be1e2a044cc1d0e19021612381fb00e20e9c40f80850eae2464055408580e2091c04483a7103e229c46984ed09e607ec0d987950b66056403c80a1117a17bc4f785ed0a32096c36086c30d8a1ac4348861f09ca021415a8b75069a019c2be88a50c521a1c32b854305ca15fc16e82e30246184406f8a1080cf09c41368067013e095c1298ad10275096e50b825a8143207c0d983f709c217bc4f7851311da12b405086c501572cec49840a1821e13ac30f8135019a02c41888956811307ec1238071011202843ab408983f6091c038835f01121c6c050c91912620e9c5a34089888e06cc3ca85b31542137429b80890d861b1434889150c3e229c1d3881f0142115c2138425150e037c0688b75069a17b4138826f050e30aa050c8a7088e06cc3ca83d7014e02ac050813b01be03445ba834d0bda09c4135857d14490e9e107859712a902260d9879512622cec26e8447046a02221afc1fb048e01c41af871b0e26246448a893108222d1a1afc44703f606cc3ca8247046a05640388aa109ba14dc22988a706be1b0436186c50d622454208881f16ea0d345e983d1090a0e9c2e8857e8823083c4898a3e86bf06cc223893116760a6a123c24710050a6e26e8088848f07ec0d98795048e1c4438d895d12320ec415682bb053622f41af84f3092d0d7e45e844703f606cc3ca85b306be10442f7851901161cc42f6856d0b550d7e12d8b60853707ec0d982470e361c444ae862b0535091e0fd8795048e1b04362895d0c3e1a0c1af842109e6139415d8055049215b410e8a9911f5139645e84978bde096e28b88ed114e17b4635859d04b510860fd82470d8a06cc299851711da144c29b84dd0d82257430f835f117a229c5508a770f2a16cc21083d717a2043c2b68a0111f510862108425074d0f5e23086e50dc61b7c576862486bf06cc14dc07907ee01642708139021e17bc2898517095a23b2123c1fb036601c4003807907620a94158824709d6207c2ca836d12aa1a2c03d816b03d209ec4df833d05360a74186425b94d623ea123c1b307620aec15682b112622a8453b87950b66056426e85330a6e18fc31286bd0dc60d7c1238461081e104421084250ada29842f683a70ea1091e0d9879507620aec15686210ca2145c02c82470eae18ac357813b0272037c0688123114e1872123c5ed0b3a114415882a50b8e207a038c1fb000e20dc038825b048e2e84013c34903660f5c3e280271076125c4b383ac804f13d406d81b30b660eb436186c50d9219ac48a861f0e2e058c013848c87af0d243f381b302b231540f383d710760adc5b1867d0dd21b04411883912ba16a42f643d783ce06cc41788290ece17d41d6831f0d821b2441189270d62257438b82dd071a012c38e81130bda2094550834306820a3c336815104ae20b43338669114a0f5431f424784b62e84003883703f601c43f3825b021a20ec0d988290ece091c3e280db09ea125c388871b0e26257448c89150762123415f821507ae06d224bc4f501b606cc5508c3b09ba14dc1c1869f106a117c41684c306fa1964153897a848f001c41b81fb00e21f9c12d810d107606cc4148767048e13cc27684970e221c6c4ae891907620afc0da4497800e20dc0fd80710fce096c086883b0366125c41681e708561d5c48c86af0762139441a85170b7e14d2272c31f1046012c087856914de20e224bc007106e07ec03887e704b604341d9c57510750a0e18f8822848f056441d82470e22257414185751059091e0d9882f10521d9c55084dd0a6614dc1c1869f0a26145c22f882d106a130c18f882306fa1b040f782470eae0b743578b8086fb20a43b3895d0f15091e0d9893107622a7415b86ba821b17d4384831f0f8a208c06d895f070a20d4336882d148204343798451123226ac1be4027804e01320f7c3b1057e091a038c1fb000e20dc0d9823504b607bc1a4807117d620ec1d9857b0d822574215c82d0507079c412837f0bda27d45f14071869206cc41787670bea0a0c3e280db09ea01c4581882d0cda257c41a407181b6196c30f866b122a1b140b1848d07660eb45788aeb004e10ac1588070850717d462a81e705620dfc36e86c10d8a257434185ed104a1674336882d00b209242b9821d137107be12d81fb000e20dc24b87c509ea07bc5d08007050620da0f7c0db0bea257c44881ef1069125e12d81fb000e20dc3848ba1107608d422acbeb129615ec360882d043615c441c862707ce0fbc62888348507) (q (ReplayFast.packedGroup 6 0x79a098cbc10761032e3fe87db1032319c22e40b198ca0002050c8f5003701c40fd801b014202960f380a5014f13d406d837f036600942ef40a586e21d743e687d314fe079c1bf834903660eb436086c9124e1ac44ae8717021617b455083150f8e0b74025871d02260d041a1828f03be095c0a886650cce19a4308863f114a037c14240a180e2006c0fd808786e21f841b7881f10e6013627a80db0366021a00ec24b05b2006200dc04d03f601c400d8ba10366007406d84f5010f03ac012c28500cd00760f3831503660d341d686c90e2e2a84362861f15361b044ae85ed0216111c3588927003a01bc16e804b0e3a0d041a1828f04ae009408981510cce19a431f82850106021c452402583660d341d686c10d62007403782dd0682095c493871d03be25741a186c90e2e2a84362861f1536042c22380df01a205440528665004a1844043c32b0fdd01be42b882b04d900760d9834d075a1b2438b8aa10d8a187c360895d0bda042c22386c3122a00c41c1859f00de0074041867d06561fa2037c1b3069a0eb4364871707060adc362861f15361b0c34886c101be0294091853700de16d413840678d921c5c0d980ab00cd014e2238085157d00960d982b107621b2438b8aa10d8a1a0c30f86c30caa1b044ae8919048e009402a8bd1049214dc1ea810f0236088c22b80a7112e223c537889e804b04c40d9824701be0ac41d886c10d861b14493895d122a1a0c22380a10c762b84042401b809a2e8402681fb00e201e401284eb09ea006c0f3808100a60334041832b02b9020e0d9819b0576187c5dc40818106021c04081b3057e0ec436086c512ba187c4f785ed0c1617bc2cf8513014a04ec09a819b00ae043c19587f30ffe11343fd40a58d6213b427984f501be034424083151546229431486110cd20b8c0a88ae2803701e40fd8071009a009427684f309ea13ac05281e7000602c4195807900020744078810101921b044ae801b0172074c04c82d3059e17d44e340c980f207440ae81b307620a9418a828100361d5c31586af027608f438e401b81922b242f3836d0bea006a064c5ed0b3a207440585f50cda11b2058c07903f601c4026802509d613d427984ed014a079c0018053862a0cac14080c90001001623f85548007000c00286c10d861b144ae89150c3e111c08585ed006200762cf8894800b06cc1d88a9d054a0af418a832b00021d843f487c10fca1fbc3fa816505ba28b408b811301e204040da863f0dfe1d5c333820d0d72054413a400383660c54195801d0d821b14358895d0c3e111c08585ed00622a6c3c5859f0006001442282dd0e7d00760d983b1153a0af43b087e90fca1fbc3fa8afb05ba28b408b8113139a06d43fd810f12de18fc31087570cce18ac35c815102760d1c12e8611003a014c37f87f30196130c46740a580f207ec038804d004a13b427984eb0366033418a832b014a0ec436086c512ba187c54d81e713de000455181b501610296066832b062a120406f84ed09e613d4275807903ce0004052828101932bec058c1d105f6038c35f85e70bea175440e88eb0952273410884ad0792032405840a5855e0af43fa87610fd21fbc16e81b50eae1d3c357864900960c0c0f0869c804b06cc5b08515004a062c14280a504b611c2142c6c50d92187c38b83f90275062e0d981230102036c18a832b02ba015415d83b10d821b0c36286c91232257448a86550c3e1a0c38b81390a6e115c1408ae1014d05763e087e5100217d42ca8bb10bcd048e15f845f0de20ec2012c1b3004a091c18a876a804b079c0d982e505660ec45b085170a321454222818b02ba1c4438d8713124e257431589150bda04ec09a848d050e00941df86210c621944091805b05821874140c6bf04d9016e1df8025057a11041e6805a82470bf45e9812282bb0cac0d985370316079c17283b116c214642228315050205743f482c1050e0a142f689510e3905760d982e505660ec45b085190a2a111415686430c7e1b9c33386bf04da0b74516811302a20b7c0d98b6102ba103c2bc846085bf014409d8659124e1ac44ae84e8850306cc1d88b61088a0af43f4829b145a1d5c3a781130c56245417f813b004a12320c5c1e703660b9415983b116c2146428a844501be034418a832b05021c4438989270d62257448a85ed050e0b7c31f82bd0cce1fa40c5815105ba1c740ef8346850306cc18a80d101be079c17283b1054a0acc5b08519088a0bfc35f826d06be0b043e087e50e8a0a045d9435f85ba034406f81b316c2146428a8445055a18fc333815102ba00142098ae10e7e1ae4379415d85ba1464222861d0d521aac35987510ada057217fc53707622d8428c8515088a0abc15e83830b7616f4321818b0fde0a6c37085490e9e097432242e596c2146422286c10d861b14364892712ba245430f87171536019c06d80df04d60cac16fc31515c21afc136861d0f8220043a285f5174909b63e38857179e17d42f3426b96c214541c18ae10369096e586813a80cf14dc55086c10d861b144ae89150c3e019a123c03b007200f44b84131836602ae28c8b60814f034406f84470492087c17f86110c5215142f685d30afa120c2aa40679536111c09d848d150e0efc03340a1844209240988308810b0b7c56b401f803e01ba026cbd90099019e1fe81b507ad) (ReplayFast.packedGroup 6 0x21245fd8521116902b61a7834d0fa2204428380ab015a179c46a80170839032640888d5131502ae2828a1a814f2c0c49182b2814b2f844fb800309b21f3a02dc05b03cd026e11b869a811f012c3558751149e1572043c951009502160bb81b68107067456a40678dfa1bcc23984a10852146c033406f8682077c115406789f6294c28f405b85ae0dfc07640538fee26ca026c56b11f5006e1ad81a9003500763fb853880370ad41d74003800623d41d1847d000e000c41b801b06561ff200dc00311ea000c1d180790f6e11f40038837003a006c1b7881905620d241b881e70fb62a3c1d486c10d8a249c30f8b03116e0c54429804b17f61cf4087818b11cd00960d7863a8037000c47a801b03fa0092013c92712ba1932012c003074611f40038837003607b417d80cd000620641d1847d000e20dc18a8853003a01e43db823503ce0b74013815918ce2b944798be90ae223c41258b77032a0ec436086c5124e187c025865d1456043c01288e6804f0b7411a847d0fb62a3c12d834f0bbe2fec59686c10d8a239c47889270c3e012c581810f004b29bc45b401d98a6000e1d1847d000e000c41e83a300f211f400380030f4206cc41487670036312c00e87e7004e043441d8025010a1b0436286c912ba187c38b8aa10706163c03383a300f211f400380030f42037c06881b30036312c00e87e7004e043441d8025010a1b043648717009a1b1c33982b7105e20a43b3805308be17042cf88a503ea186a029c3a300f211f400380030f4206cc00d8c4b003a1f9c013810d1076009404286c10d921c5c1c18aa112ba20a43b381b4809b0e0c550812300a5009600183a308fa001c03c87a1003a1f9c00d8c4b004e043441d81b3105e20a43b3804d03ce009427684f300b61b04362895d0c3e019e2158adb0369016e3f381b3105e20a43b383b1153a0afc0da87570c561abc09d80230be20e34141402583660092026c003074611f4003801b00f21e84625801d0fce009c086883b009a06cc41788290ece034406f81e700b613b4279848104122bdc36187130e9e07ba02dc1b30246016c36086c30d92257448a871704d5016e0d98b610a2a146409180d1153a18ec4d28b5502a20b8c0ed83470d6e1acc38b874f0535014e26e837c809b06cc41788290ece036c27a80258156014a00ec3a300f211f4003801b0006312c3d0801d0f8a00940fe8c54804b000c1d1847d000e01e43d08c4b003a1f1411a870908aa20ea00ec3a302b2036c27a808f0106019a001cbd90006007402680251566006a014c113073d0096001801d010e016c06683a300362f64001801d005206cc3ca88a711a6200c3f0868b03ae0c4442c806f103e021436086c5004a257430f84ed09e604d409d81130046183430886790c5217b42d384bb05ba2dd2012c1b3004902160d9893104d20ec2037c089074e182202dc01d014e2dd2014c01d00062f64014804d86de0dc440f804d0fc100a61d1847d00362f64001801d00f206cc3ca81ed05f60334041802909d613cc5bb81d102ca016c36086c512ba187c51584e480b707b4498894b054a09a415e881f179a23fa014c08303661e540fd80ab00ce04ec498894b0cb2196c30f82bd12ba245438a84470136123429b83bf150e0f441eb401d80060e8c08f40038656090c014800306e2079c05387c08007006c0f682fb00520cac12181e7014e1f0418a87e9010a1fd43f7876103662f6400d83a300f211f406680f102021bfc00e867d00a60d34001401d8f8220042fa801c80a706cc0918067153a189431783b116c2145402987110e361c4c4ae862b122a17b409d805b0919014e0d9812300ce2a7434f838303de1d5c3158c0b027500a612180a5003607b417d824303ce029c0d9831506562f6400d83a300f211f40668053005213ac5bb81d101e2040403786c10d8a249c30f871d047204ea037c3a312961b7415e80c880a7020c3b5884500de0af44a586c100ce257427684f3036900a60d9824703f600a409d83bf14f2196a014c083036607ec033813b1296196432d892712ba245402980290919090e195801b074601e43ce824306de07f43cf4243874601e418a87a306561e745ec801b03da090c3cd82fb03ce0f943dd82bd08fa2ae413683b1032a092c5bb426d8d82249c11d871c84870e8c03c83150f460cac3ce87af0f521d645ec81ad09ea079c16e834f12c61b0436489270d62257437787171426283c1a0810b0bda160c5308536810325e4432400389d6020427684f3000507ee041824300ce252a00dc3a308fa006a058c03b173d02864a785ee810b0e344a8810a80a70aec156805280e3037c297401b83f601c400d80a101622e8419580848263053c11580cb8a3e1bec33f40858ffa069418a8853019620641ad82b10752069406d86c50c3e1b0c48a86c112ba249c3c4889b11922af406b8131010a045c08d87051361032e3fe80db034a05641b780cb04b70a945f485f50b2a179c288824994ca10ec3388211853e07a2065c3b10d8a187c51588b7026215dc08d8b9d0cda239a058c0a100e22e84195801b00e202840fd807901960c54058418b94de23c2058c8530ffa0ac43ed818b032a02c20c5c3b10d8a187c341821100aa01440c5421182720924087811b0446239c4788a6f041b15e445b418b8d82249c44d88c90c3a))) (q (q (ReplayFast.packedGroup 6 0x1c7453e8341068617b42f78181043e160c0a6814f0b561a1c395873309f201b4308864301ca06a40b1405b85ba1b6c55a402580b600045ec807716ea1e5446986f50c820d2c30a82d70d3606940ce86b112ba0d041a180310bda17bc27380250b3e198a02dc05b000220f2041c179017e02c202dc5b301a200042bb880310b2035402d87e101061d5c48c8907019616644aa40cb841e0dc417d80cb0d160a641b6408380ee034400085771006216406a805b0fc22dd42ab8385006217b42ce8083103e032e107837105f6116c345408396ea0e1446987950b6609941a689070cfa1b0404189270d6219ec037405b81aa155c02d849d01a2000442c80030a4e0e1403b857716ea0b742ef834f0d82249c358895d071a0d0c01885ef029e032c03740d5800215a447d405b81a2000442c838500ee23b408d805b0aae2dd416e804b16021ab449386ab0a3a1b5436087511492021c0188575007d016e068800110b201dc476811b11f6016c5ba40d1862a15dc054c311100501de5ec812300ee02a436086c30d622574486800116ea1ef44018329107a0d2c06840a980ee048c06a80030a4e2f64000808590b22dd4074834b06f20eac1c080a9010901de0b783a301aa0e740918bd90002000c5ba87bd0f2e1f8416e81c30a0e05c436089270d62257438e85ed043a16740a9837101f205b40b3814906860d1c1a6824d103e06fc4e6807715fe055413982a3013905c65ba85b3120e307c566883d01f230920b7c0d50002216203bcc2d00ed048616e804b006201bc0f5867f0c320d0c05f812082cb249c358895d18b6111c62b867b0c1601be16e806f0e39048e06a8bd9000221645ba8795114e234c16e834f0aee048c36086c3124e1ac44ae866b0e3a012c1a083430062182c2f681df017e160c0a7822b0cf219ec4cc860d0dbe315c12f806b09f203940b141238aee2dd41a7800117b20eac1d6812301d1054e0008405107904c60be85ee82470664157835901ce03545ec800110b21e5446982d5163a246c62b869b0d4a194433d8927108e127c4ae8345045607842e940e9900626443de40d181a200045ba8795114e0b5c50e89e90bde0d041a180e903b604c2042c3ad16ea1e54469808481ab048c18e80d4810b06dc04282d70bde1b340b8412382460354001852717b200045ba88030f2a229c4698313107a0d2c566860f05ae1b0436181f103fe1ac44ae890d068617bc068813182fa27fa091c0d5063a2f640008b7510060d3c15e83ab0d862434607811181aa0004189883c810b0eb41d580a90109019e1ac8066803f00e400f409f896e0c2a00fc09f003d04061e28af480a717ec029408986e60222076c34f17f500fe01f815281af140460d4033886e00ca06ac0010f79034606a82db05dd023e0d280db0269021e0d782bf076101de0b680770e69016e043860a8003000c000808f1776016c18f8b3301ae03b41fb83d107e20404070817b0d5203441c282d5023e0c0c3b288e881a3038406888508203000c0008b33063e03b41fb83f1066a2eec08887b902020e1416a811f01ce1e6c1f283730f3e080c613869b124e29742b1411f9236250452140d78006000402d8b33063e0cd40478bbb0ad62f2406b87ac80b7023c000800300b6047c18f8b3301db000c000833501da17dc34287ac823f000c5dd8001063e047c5998123070a19dc2ba88ea824715d442b411f8006000418f811116660fdc00083f1066a0e140d587b882230cd43d141018bee2cdc3da40d194861bcc35280d080b7000c047856b1666000c000811100b603b65dd85f70d0a035a02dc3350a4e1eec3ac87af00b5023e0808003000203b42fb812310720c7c2eb8b3310462fdc41a83850236023c0f34101823e0402091c32b0001047e0018b330002044408f84730a860cac4118385178a0b740f3411f865620d2088c31f0001040600080ed866a265a06bc849162a22d204dc3850136246a056c92712ba131a012c19d004902ae16a863880cf246435283ab075a0afc157816e8003019c00180ad01561f9c068890f0d8a04bc23e81e70c820acc0ca80010f81034637a81e6815702ac3e78067000602ac06b87c1015a2f243f984bf01a21fea06bc5f70a0e2b72068c3d1034a036c08886f30c5604d408d83150fd102ae03380030bee079c0688349069a02ac3f240d18006019c0f3837f100202b4293847d062a1fa416e80d10bbe1b0449386b112ba0e3438e865d06820d0c30580310bde077c09840d1825e1f0433e850717f902b603380030bee2cdc3ce40ab81561d12033c003138a019a052c5e70f0616644f140678af2000c05680a50bee079c06887d100ce20441b9810080cf000c5dd820114161a6c358837f05ae0d041a1890f0d8a30a445d86a50ef622bc07085270c7a093c0ce81af0c8618fc38787030cce11d41c4854302a61f3c03384bf1061034600180ad177602942bc820114161a6c35881e706fe0b5c1a08343121e1b1461488bb0d4624bc32f877b111e22bc07081a5029a053c0a5899d055a0aec31d87cf125a035c27c860d04ba2252000c507000102b605280030bee2f842bc882d03ce03441a480ac81a317dc0f380ed01a21f4428385e70b2603c2068c5f7020203440f3410d862a2122080c811015603c600b800f182103b61b8836f0fa22044068c2b1062a) (ReplayFast.packedGroup 6 0x25a205dc08100b2043428084cb0bee02ec41d8bed18e6034c4f440bb8a02132c2fb82bd0176065429d85130bde1d5c48c8acd01360eaa09ec141106904360008833027a0592040c15301021fcc45a81771176055445b8afb021905562fa850102aa27244bb4177857a055445b89f11525055618a8155109203b43e8408182ee02042fa85790ff61ff40d9851715262d843ab84eb123227243f2834d075902060bb8be10ff620043fe8517152606cc040417b8baa12520bbc15302aa0c540bb803117c105e628084cb0d8a187c438813a82ef1fec3e087e90566046c36089270095055626585028177140426585f707621b04362895d0c3e17bc09d8513019a14ec29c849b085a02ec237415382de05540a94171800223720a9c00111b6237457d815282df00044594165800223820aac5f702aa00043fc88db00b205941b88507159e179a0b2c7d7034a0d3c4b9811b02a505560008be10ff1054e18a884e8293036419f4127906a2ea441b4123863e213a090c5790fcd044600d8931075a23d40d287e1096a140a07fc1a501b2153207ec0d90ed103e60d280d906b20772042c085092903d60d280d913960eb2072c95d124e2e5a052c03701e90216248803701e60f1a026c03302d900c62658b1a80570e1408d8b6480370e8c015801b107a1ef403c804d010a00c447f898d014a080c401846916fa207a052c4cd12d2029407e85fb0a0207b43cb883d131a080c401881f0922255416382d101ca09840dd40e9843a249c14b40e580660f8c21a8278814b03bc3b74031810a006c3de802b107a0e8c03c804d099a234c3ca88a7131a081c0fb880313aa1f841ac8b7506fe0c7442c80670eae182c01880a5124e1ac4025812100de04744e040a58d361b040c4408580361ef41d18079009a133428080a5010a23fc2fd8969027e2612052c01b014a00ac41e80e510b20b541c287bd009a0e8c03c8501099a24fc04288ff12d2294402980fb01fa2dc42f087350d3612445ba837504161ac401982c70682093413c40858056006c41e80a5046a039442c838507461ef403c852716ea0d2c4f48c730d36243c4ae86c50062059404240e580361ef418e80a597b200ac00d883d014a01341d187bd00f2140426680e511fe11a42fd8a51130a14e40ca8513024d0396015801b18e220f2068c0fd0925029600d805f917a15e4401404d8036238c01288ff07461ef403c804d11f617ec052801b005620f41d187bd00f2238c01288ff0bf60344401805f0406207c06ac0e51355017e00d87bd005620f41d1807911c6009447f804d01a2200c18e8859070a23ec582869b124e0a5c10e80d50abe039402f40d58056006c41e87bd074601e402680d110060c7442c8385160a1a6c4938297043a23ec2608baa81a3006c02688fb11c6009447f83a30f7a01e42fd8579117a029626b846900be269c2e1405f8bf61e5c2d681bb0fee1502026c01b11c6009447f802b107a0e8c3de80790aae150c05285fb01a2216452880d5009a017c2348b1113560f2c40f820316e21a8448e85550b0e2ab2026c01b0aae0132072c46712a903561d1807909ae013602688bc81a3006c3de831d014b006c63b402d87122dd200dc02d066a00ac016801b014a0e8c03c805b064203443f48bbb0bee14041c287cf10022dd44b480cd01f604fc48d854d0f8214ec34d81650a260a42069c69b032a1292068c3a300b60e8c03c8b1b0bee2d0c5f040b1840231ba052c3350746016c3f3857718c1026e1a480a4803700b400d80010746016c190884f1776026c19a87f881370e140008933121e1b143e78b8511c1006e015801b1065016e26c8078805b00ac3d0802d0f3a016c04d89e500021ecc2eb85f70f6e0c7c3d180d1019a246c34d895d15261e9204dc02b0f422794015805b005a1e743d080010f660c7c2eb85f70f6e1ed43d183850f521d6404d850d0f3606b44b286a70d821b0c493890d01a61d0a04dcb6f00db033404d405b805a1e743d087590f521ebc00087b309961edc25c87b5063e1e8c1c289a9023a1e9454983770eae081c0f9402d8f4200b411a8a630f9e1eec61e87a4805b1e8400087b3099612e43db87b50f4a2d2c549879b0eae24645668ab50f761e7c1b983e480570e8c173801b005a238c3de80ff065200ac4b48078805b0cb43d9832d00b61edc18a87a3070a00b43dd80b100da1f3a058c4870f36258c3d2402d865a00b405880d198661252058c32d06561e742678660805b0cb402d87b706561e7418a810505ee1e6c05887bb0bea0344619802c81a3123c5c380cb8b262a02058c1ad0f460e1415e83b10d82249c4ae806d070a1e945a5804b0bde29143da406d8d8212e459787b480b70cb426585f70a0225ac016c5e7150210d4248402b899a00b2010c2dd0682094c12786c10d8a249c03786790cfe183404580e500d608141ec80210055006e00087bd107a009447f800317b2044442c805306de2dd440f801b00b6260200dc0010006009447f805316ea0b741b7881f06e21f841a488d3114e1e54293806d00ee1b0400d83ad07560664154864301161c3c399867f01621d5c35786b900dd02c62f685ef0b5610542c185810a3e0d042398c7480ef0b7449386b112ba1c741a085ed051e160c03785ab0d021cca036c2dd004a2ad436086c3124e1ac44ae866b0096)) (q (ReplayFast.packedGroup 6 0x15dc475402b8a2e046c01540bf8036214442b82bd10c2252a05ec01b004201dc26783150052021405e8bcb0f9e239c5f48853017e0ec44fe8a8e817f046c3608927175a24e418440858ffa1fec3f48517010902f603b80210126008403b84cf13fa006c18a8029151e11745e580bd0aee23ac47c811b16b2204a05ec85110ae215428b8a90817715c4478407780520e8c03b831502f101de014802100da02b4261801b021a000403b88dd109e2e541c282bd12961b04493895d13f102b62fa866c80db006c014817100da0c5400088db1802213a01bc03709220f6c1fa402b96b20c24015823d1809024e2fa8b4280ef00040bb406d874605e202fc5f7168500a64e28021803600a4453879511a622f4010883d16ea0dfc1a582d700be23d40d989310d821b0c36286c90d622574486861f0e2e0d0c1a0810b0bda17bc5c880770b060a2c28a838b0a6e01b40ed89e880db0e7c30884f70c51017e014809300be01b45c780cd0a0212d42488021107a2dd416b834b06fe006c01980ff05de15343f0869b032a27cc0b4409380be00a4010883d0746238c003802500a623fa03bc0cf017e04d202fc029004220f40498b74804300a402f80ad00420c4442c8235117a006c5ba80bb103e083c03b893b0fc101de1c2834f00ee0aca05dcb750052017c010831110b20e140368235117a0d3408880778d8215d403b40218052008400188e2815b00a41b887e106de207c5ba8873069222f401088f501d615e436088030aea0c4442c80778ad601da010c0290042014c47f80a78aea22f2050c2e310f1008601483710fc20dbc40f8b7510e60d24036801b025e0e8c2ef86c112ba008428084b5161e12442168435014223fc2fd84ff039a14e405c8513139e1722050c02906e21f845ba88730036177c360806d0aee200c18880e510b1008600d85df0d8a187c36189150d8225743588029034a01b424e88bd11a61e5445388e307a2036c053808f0276122402b85d108ee0d041a1856b03d60084127808281370dfc0aa406d805223b400d806d107a026c47a81b318c5026e01488bd0136014c2ba88fe813700a400d806d107a2dd41bf805f013623fc2fd80d5117a23b441e8b7505ae0fc440f820313d21a6c493865d10b215ac050409381360b5c1a5837f003600a445e88d30f2a03fc3f08373103e080c63989e9033a06bc34d86b112ba0d042f68257049e022c2b5809281370dfc00d802901fe1f841b9881f0406267c482406d80be00a4476806d013623d2050c22f11f5026e28b801b06222164042c38501032d64050841880db017c01488bd003623b44698795114e2dd41bf806d0a0202042fd805313920d241b8881f0fc20694188885905ba046c36b865d05520ad435586ad0d6a197c1a08343027204d4129814b017a2c62040c06d16ea0dfc02f802911da006c47f80810622216416e865d124e1b042ef89070fc2083c49d4081805223b402f801b06de0dc440f87e1056e03b4188885880db2dd41bf8029117a006c47688e3004a23fc02983710fc2036c52186f31232177a031c1050929017e02f8029803602040918029166612e418f8b2b07da1f3c0be8baf17b22dd405d834b00da24c4360895d00c617b4056859d0a1a116c042406d90a6026c03689d281770ecc41640ad9092212c422876b10ae1f1c22c80ba8137214c07c87da805305f4040823517b2006c0c58b75063e026c2d981a9015a0d2c16b816502b203dc0d989310d821b1449386b112ba313c30f8adf06861ddc08585ef1722139c35380770096089c01440f791ce214c633865d10321aa4101890d16e102b641a883715f6208a04dc3f1046a026c093834b02ca056405681b3126219f407b40ad869608d44738853023619f43b48199015a06740d780cf01ba1a6c3608b7107021de2093c82d106e06cc4128979024d05960d681b502360e940b287da836b20d407c87d8835b208c428885308021f1a0d4c849105a22d41d288b6833315a4478418b824606262fb8b3c8303215c2b4885482470e8c0be8123028300045998140824705f40408bd907e2048a0b2c1a501b2218a091c00110662eec00d88db03021f5c5ba82d703120594091865d0d52243435989e9068207b4101824d102a0b1c2ca8276831315a446f831f0356213a0c0c0d90246046c58b417d865602020bcc001028105de46f857111c102ee0d9835901b203d403389530fd6081c38d87570a2a1d2448482510bd9020605d808100021fe425c87cf02df2d7c3f9410d80021fe205dcbe1010202ec25c87ce817715e40b7409b907623ac479834b02a902065ec801b16ea0204000809b0fe620b445a88b304020ddc61e88b7006222ea04dc081000202ec04d87fb0ff2279c08687fd02ab2db4549410d8bea132c280810d0e89026e05d8081013605540d98a8f106e319c61f881882ab1d7c0904141800e20ca086c4670a4a0b4204dc52700b202ec2fa85b30102000408684cb0a02026c0ca81a50a76144c2f7875712321a9455a814102a708044f4414192fa1f1204dc5010bea05e41bc809b07590436097883301fe08045f28c0918e502ee04080bb01a615dc3fd87fd13ce116428b895281a720ec4798bed036631ca05dc081000217dc05d87e70ff2132c280810d032a14ec28985ef0eae1a940698a1c821b132c2a680d3819a) (ReplayFast.packedGroup 6 0x3645e140f790862e6c36884c3099e13544418881110a03fc37e862b017e03dc086882681ef03dc5a24111865a1e9c18a812f046a2e6c088833681f311f429380f881ff03fc4214111912204363e58a890a8d037e06f8916820f11945564101897e12e400340b5816a02442358ba281ff29a428b888c81f30c54003882681ef2e6c2d240f5865a1e9c42183d108e6046c583805906561fb2003c007111903be57d884281db145c25340eb872604c41a140e585ae080c1a882ec81ab001c0c940c58bee001c51c40bf81b62f0a05dc0030102239201ac0e101b2220428687ca802b0be405f8035018a084c10b80150175032e1c88341051617b205dc0bb00f2041c0658b9b111503164458335017e22343d382f9104e07b45cd80cd063e210c4db869b124e031459f8882818b046c1bd40bf85f200d4062872d043203cc05f87ca818b07b417c882701a626243d382350aea21ec066877310fa075c445831f10860b544db869b0d46249c32f8569110e08b45a183ef1106046c5f38307051a08ac33f89b5026a019c0d8808a817f034c2ba887b05f2209c01a80cd03da02fc10582f50e5a1a8c06280ef0cbe1e9c44584cf063e210c2b48887137a2d0c4418bc31369034e2bb87ec8197143446a85e6819317dc03c40bf85f2209c01a820b0e5a03cc4f040bd8972124205dc8890bf6140456585e68163145c24e887b07e215bc4438757152a17aa054c003103e17e4406409b97ea246a029c0531235023e40885990191022645b85790ff9021e16a82d7108102162aa83d9073d0206001815a80e30b5c51e406d893a31345428aa480cf05d40bf405f81c202ac029c11b17e900b641887fa80571a6c10d8a68804b1f2424540218a2629a200ec0cb0bcd006e18183050452089c34e4003800611f40148021074600943f0844f003a006c40f80890c1217644aa83db00f610fa00dc029003a23d400d81b3005600a401287e1003a23d4001802100362dd41a6809b11da12dc4fe402b907a2dd41018c72804b007401488f50006008401288c310cd00960018029004212dc62188ec803b00a40018021099221fa001c02911c6009447f8021003600ac42c8385000617ec234801d0fc2141c029883d0102294433b8b7111da243c25e86c50059014e1b88052803b00a442c801b034a00a401288ff0042000c23485fb070a014c1a48b7505ba017c00e89a715520ea4360895d0be616742e1405f897a25d408d88ec805700a4471802511fe008400d83a300be2f64033883d028e29442fd84690102282c48786c500561f84283802d8a82065403883a88057006c01488e300ce20f41d18147004a23fc52880210bf611a40408a0b121e1b14350891d17b2017c0d283a9005a23b401588fb00da2ce2038c9a7155101b62a180491552161c52340678052238c01288ff00da00a447180030036008401488e3004a23fc02f8bd908d2056409783a300ce23b401587f70bf615040e680910172269c2d885c8803b11a42fd8513003900b6239801b14161a8c4978a2307b22f5407084290cbe00a44698795011e13c408a81010059019e014802511fe014c1a4836f06e22dd440f87e10152006c06d81a508e600a44698795114e0ac41d486c10d861b1448a8af70c3e122421484e3011e2af4038811502321d1c080824f0b16169c322405f8052238c01288ff00be0d24033405f8052238c01288ff0042006c1d1805f107a051c2fd846917b2020407a8a0b0fc21a6c487850712ba1b141d685ef032a144c5634081907a263410188031356207a02fc02911c6009447f8bd900be01b63f0837100cf014c001405f8052008400d81a501b60eb436086c30d8a187c09d8135000624544ae80db11a61e5445384bd11da17b42398a53135a04545ba842909e20f643a38af70b4e046402a80a880570fbc09482310806102c39a83dd171900a6010802b003600a4261805f16662cac1f78093065601b4040808514a2019a042c0210056017c3368b3316560fbc47885691739020601080290056017c18f8b3301262cac1f7818080db20e42b4883a80cf0e14092893080bf00a4015832b07460502015c02100da017c5a18029099e0cac00d802b070a019c03b81b5106a294416a850d070a21c43f54067973a239c41b811b14a21d0c49386c1010e1aa448683ad0ed22dc41c0819d019e03743bc402b804201b4049805f00520cac015800100362144411884b0ed6211442988570a2e2e840338a5103660eb44a9845f03c501de28b808080570c7c014c021003604bc1d1802900ee133c01580ad010a2cac1f780b10ffa1fa43ff8801070a0cdc4fe87c10d262dd2058c01b005201dc01084cf005602b40428b2b07de02c45e580bb057a252c5ba86c1124e257454585ef0eb6215205dc56d11f102c605d88f2810b01dc0158021015a00a400d809f010a1ff43ff880103660c543f38bd916ea25241a24085803600a4010802b015a2f6418a808516ea034c15e894b0d821b0c4ae890d02a62f8a015c02b005202c43fe87fb00362dd44f3809a80cf019c3ab85ee816300a401080770126006c01580b117b202f400d82bd12961b044ae89ef004201dc049802b027a2dd205ec077004200a4049802b010902c60698b74810b23cc05888368057008403b84cf0052006c18a80850f9e2f2c05e80bf0056)))) (q (q (ReplayFast.packedGroup 6 0xfe07588f7110a02241b4803f1031022607b803f8406237444283330f6e022445b80e10f12226c4268331018e0b543fe869b124e086c33688e708e6046c32e81731142251452483970446015401f40f791ba221419987b7011222dc07083310ffa2134063866d0d4624bc3db88dd0f122324473847302be294c2758b4e811322141fb8331011103ae47b8003136a000c44280eb16860832075c3310ff9031e44283270662213441b86970ff902de198888900062402004c0090219029600480a4816b00241e3409d8012106a04bc009073102560048186811b0024161404780120272022c2950465010e1aa81108083210c3e38a1f10ad004e06c8b30802312e409584ae8013052409880f700260044004804100861c8c3cb80450e7603ac39680c70666300439b40438f2e011c02184b9095d010600880090026010408487368083004c0088009011a1c8c37f8797008e01042bc841d09861022046c013002200240468097012a261c040872d008a1cec07b86ff0f2e0c9c3b88726808b1e5c00980090022011426584d5020e1072022c013001200440a381310026004400486ff008a15e420e40458f2e05243028333001201140238b43016d027e2ab80b4803f027c00f4027804e007a0bec565003d05de0d5801e82eb189c00f4171937a007a0b2c55b003d05661f7801e82ab16b400f41538ac2007a0a5c55f003d04f62b1801e8273155c1f94107802600440048725010204e43ba4045820e10c421a804700820114203877c808b01142c98106821304f40a440458f26025c02380450b5e15bc08440eb8026002400880ea8293004c0088009028f03ac3964107820e1e4c04b8047008a16bc2b48108827b0ccc3cb4107808e011408385630f1d041e00885b30f2e004c004879900062b043ba8557020e1df409cc1310af21d8a098c3310f2d049e1a98c828213159c3c740f78f2e03dc18d876c81ef1db404b8095008a010c1d0830c81d7000c38540c780260024008870a817f031c485401f824e221c0a488fb026202fc00f88f10312237a05fc01f11e217dc05f893711d102fe00f88f10bee0c6c42a83310ffe1ee40a3883901c223343c684730046294c275818110de057c48d401f91f6007c0bf87b8803f007c07587dc803f007c0a381551071007e00f80f7017e23ea07bc1471072036407080f6817f007c05f81770fb902fe09883310ffe007c275815311f2051c41c81a7017e22e434f8b0d145102fe0d38147107204c418d8855003e13ac0b2810911be02fc58980aa8213052c00f40f791be14343ee40eb82ee007e47d8139028e20e408487b9003e23ec0ac88df01d6133c093888701ee1f7406c886f05ae22e42ac81810279056647d818102121ee40a988f9028e20e444f878d01020384443886f15861a6c351895d0cbe24bc10a815908e610a419887ff0336064c28b810b03b1056647d80eb11d2130c45c81590af21ffa0acc08102e103ae47d80eb11be020444385f90bad04260bf88fa81d7007c24a4035877205b200fc8fb028e05d446f80cd02a623e441c88cd02fa05fc3dc810901020564443836b030221bc2f383e105ae2b0c38c85870d361a8c350841f0b321ac44ae865f125e1a5440d80cb01d60854101818b003e28dc0d888950a8a00d20c5c27104de0ae412b88948303051c41c83490bce1c64437859906a2206a0bfc527066601e20bec17511be0204458417591f605d4093888702fa0cc43ff417d91d202f40a988f90af622e41ed871882eb04c447d886f02921ee418d885515f623f20a4c33311f504f60a4815311f2051c41c81a705de1a8c38b813d10c9054e09388870bfa051c41c81750ffe080443782d702fa1f741a982ed0d46197c093888711f6054c45c8333015a0c6c3dc88e901fe21520a9c8fb028e20e40ba87ff040221bc16b817d0fba0d4c17686a30cbe049c0a9888682fb049c443871902f3164c5d341778a1e1c620bac8fb024e05c6198888682cb051c41c84c3099e23a402f88de82ab0d4c43741539452052619987b880b301640a44147828e04c20a5c5090e31030e4938a130c4218440a680c2828f0c9c47d403f87d600fc36782211699050608b81970269013e0278616817f149c47488ad04ce02fa09ec51711f904e647e8003116104c60938886819317e4064412981f629d2093c00311f904960d381488247142c1ed8b92811715d4033c031111500d612b8c0c8047046c07082d50dd61bcc493821b0d4a18ac5f3830714920bc409b813500ce0a345b38023014624f404583e90cfe00d208cc2d70d1d045646189b282230d0c1a0814b029a29ca086c3df07b6305207ec11b01f9040610e829681f306e440640f786d603d628685e7093210e400783e2806b08e40d040319736222401a87ed01f2209c19683150f4e210c07b887b00b203d44408b3f11062234018888510ba046c02586ad0cbe04340d3813881eb03e4413832d0f4e00d43f6831501ee21ec07a8111110903d607c8827062a0cb43d380f710f624dc44180f501b6043207cc0350fda040408a88810af203e443d888509aa1b4208ac0350fda2d0c3d5410185ce00d419b805b0da100d64c487a7063e210c08088830236222419588270b4a223408a80d9006a1f2c258885d101a03943a6804a822b1bdc3b441018da20cac080882681ff) (q (ReplayFast.packedGroup 6 0x14341b585e7168603d408180f3083a072c00c83f1086a02f204ec87b1686223443d8031019204ac3d385770fda0c7c4218569006a220c57d885c80c706bc286803303fe02740b88063104d05c6286836b0bf20c9c384817083ff06bc2868033107a22f408287b109310276267887b06d602720d7c881035e23840b588e2835f06bc2bb87f8806700cc4718033035e1fe4440816b0af623820d7c8e306622202019c03306d6022a019c3f7011600cc0d7809d813a14342fc85e701ea04145da859b086a02f41f88bbd039506be04580330aea0fdc47f809d8a1a17f444e810501e900ce045850d07ee027407a803309310276045850d07ee06bc2fc85e7013a006421a80bd07e215ac0e5c50d0bf2179c00c859302e902760798103013a0cc42bc8744835f15d400388fe8357056c42c401b83920e5400d4191820e179a02bc057039505c62f383870921030617084fc806b12dc0604033806600d207cc5130a2e035c07c817f032a06aa060c15902e2030425440cf819e0772060c191035d02a6060881f04160e8c40f8a9f103e0cc410687c306d6081405481ff0fca083c40b8771102a14340c98afb169d083e3f2820f0af22042107c0a90cda207a106c2050152207c0ff80d9041a1f9434b86a30cbe28a407f88110cda205a106c331103d082e193880683ff207c060815f03f620440ff85790fc908260118448840b1e7c0608333103d02a6054882083ff207c19880c083f7042c2eb40c19042000c406406b8182046c23d404380d601a416e804283ef0c8c4014007800e04520adc80302b60c5c44541f598b2039c4e841eb82b6222a0e3c003107d056e00189028087028402140a38146072208ec479023a128a0a9c21d0602203c0a94143828e236205cc1cb16ba0742026c5b30326001c41f8a2f100a0dc40ad88e50a1a04140e380b90f7e236424c81430099071e0c98007107e28bc40285b301720cec3df41a18342238a0d9c14d029e07aa0d2c2c70b99068647280030f0d0616108827a8307062c0d1409f832a100c205809f149505ae301816b102a0b242ca895b0b9a10bc0d1416b8636213c4728869071e0cc43fc83330f6605ac3018183116619b446d8be70d5224340e34183866215e43fc416b864e20ca0abc18b037502560ca819902b2011c04a81a908160e6c5c64047830a06940d08046817307d441f815b11ca240411a812f06e2143408281930e5205fc17d85d909322efc21b816b02da060c0d98157012202e40f4892483eb24040038192833f067c0eb4029867a00a43f641f3828e07c609585d683df051c2eb40f78ae61eb203cc07901ed030e03c80c2804701e4011404380f2010a0f5c0791221006e03c801a810701e404141e380f20f3a0f0c07915b1077603c8aba83b701e457341d780f222520e9c079082d074603c863a839f01e445441cd80f218a20e5c0790d39072603c893c838b2fbc47141c3876a17320dcc107037103162fc80c4837f0edc0d441bd8fae18e43cd41bb80061dfa04ac1590332100a03cc079012906e60c585e6811b06542e6407980f220bc19388d2808f011c04681550b9503de1aa80f680df0e3c0374129838204a2068c4d101a1001e2fe8006836f149c26f41b58a4e073a0d9c52703a506be2938522800314fc00041ad8a7a00020d5c539000106a62a08000834b072c00041a1837a00020cec1c90001066625e8000832f135c000419588d200020c6c4670001062e28280008313118c00041878a0e00020c2c60700010606300800082ff17ec000415f8c0a00020a4c4bf0001051e265800082630714000412b8bee0002083c5ff000103e6264800081df00042648106800f17ec00340b182b204f203cc8d3012a0c6c07c87f500f215e44574079909601e405887af01f21fd4222844316862304070866d118a2c9c37e86a50d2d01e607780788217135400040f986620252077c8d30c0a0252058c333012b21f400188d680f317e4003402786ba24d2003c0070006064c0038003004e240c03c80bb0002025405884b911b102c600189030bea24043df81b311de1f8c06c805310b60c7c4028201146102560038003120602ec28688d90bb217745c3402794a2001a00fc0030325001e446888b00622dd400380e50aee1a6c3f68569063e210c00ac38f004d001e00080791116001c04a8b75003e20341b98014803f00c444687a70f9603640d3801f099e12e407c887b1106210c058831f0c5628ac3f6401f8f4e069c06c82d710ee1dcc018888d05de1a6c351865f0e2e03bc085801f1105042e06c82d705de1a6c4ae810b0d461c5c0d38517161628d4277842316e6110200fc7a7006215a4463801f10f503be42180ef071e08dc44140f98062133c25c8883016218ac5e14095812a038e1a88b74812b0d244f0801580f2001c445880d16ea1434000888d0f4e03e42f3877f0baa01ec24a801501e6285413e829304c604ac04a8169137e242c0c68130812b000444680e3012a0614098c4ad061a03bc441412b82ae011c05c81688223056415040018002221400188f6800323d40008327106d04360048498821312dc0b8410781ae00da07bc0a1008503ae38e804b0456044c4e040d585ae0d4c17640c787e204f2044c35d0fa900fe0878170800323d407588dd007e26d400086ec807f03ac01f83a301a9) (ReplayFast.packedGroup 6 0x4e603f809f01e315e4078409f8b66027a03fc5b300fe027e0a1803080ff02ec03f8157013e02b409c415780fe02ec0ab856b0fe5055e2b6807f864e03bc18d80bb003a16cc09f802101c205d40bc8149005a01fc036815680ff0c9c077817501760fc4016807f06a2079a03fc5b3027e008419380ef003a02ec1018a0b0d36249c0ba80e1063611cc5ba813d043a1c7403f8a59109105e60c085d682eb06040fd415790b622fc05b88ee827f06040f740bb830216cc198803103de02ea04fc181003e027a00ec01f0039027e085809e800b00142e9405983f2016207bc01f00e503c605480f081a70d4c0f34059834e0d7402c401f8bea0ccc2d9801f0061031e09f81a8816f11cc10440a5816e200200ac327006e005405d403780620cac0694015864e05d404a817906c2175405280c702ea0c9c090809502f20d840ab87cb034e0c5442183fb065a0cac01480f7019a00c401b8b7510f62be400a8659145505e61938a3b02eb000c4fd819282af04140bd40c7818e050e00181430175031e193812b111a02540ab83608153031c05440f981f202a2019c2650065018e132806282e306940544147830a02a209bc95b015104b638680a8823f289c05440f7939a02a2074c2650b35039616280a880fb099403e407b80f602a206fc5990151037613f80a881ab165405440d186ce02a2067c363015102de05b88fe8133232c040888911fe1bcc35280ab1555024e27a85170259024610080d480e701cc04c87ba80e7024405487a5019e1e6c1aa80270f461efc1c785fd01a21ecc61980730f421ef419880930f3a2cfc07b8a4d07e21a6c074813c81a31ef4198879d13ee024405483310f3a07f42fe87a5019e1e6c1aa80270f460b74023866d0f6a0c9c06887a0819f2a0404c87bb0bfa05e204cc7bd066215dc3ce40919502166406387bb0aee1e741628091144e1ef2048ca810b320da402385db098a10ec53281e90122026414e81b50775031e2cc83690bfa0b24124895a804f1ef418d8026812b0dbc0544047803a1ef2013c0270f4d00760f8810b0f5a00742ba87ba803b05fc3df80030f4e011c03987a1003a0d241b5879b0f7a025418d83b7018e06a40c68a80818f1e8c3d68149028e1ed43d98b8b023d02560ca810b037d00760bf8047003901ce1b2801c808f062c540402780061efa000c02702e2000419380ee800305c401385f9018e05c40728223004e0004023807301c205ac06e889302ea19b41f380cf11b501ce023823b136e1a8448e86a3125e197c063817101ca04bc0138241044200f42bb8021042a04ec09b84b306722ba40cd81a70226075c0e881dd0a8a18dc1ec85550c2e162c0394047818e05c407280270476025402389b6812b03842bb8020808f1a8c32f80e5004e09042bc8047021605244ac8136808f175c013402182d62382000c0c702e20394013823b0446239407089b70d36086c06f85770af2240445f8195012a042c0238001004223ba06fc6a3125e19d432f80c711ca22ac07280270482088c110807515d2066c09d813711de0f040e7866d117e037c1e9852d07fd03b60af81ee818f009c06384b9030e175a063c1970446087406340cf85aa090408d80ed0dfa18ac5b580ce832f05c408e8026830f009c2fc8171804e15dc0188171000602ec2bc8093117d05c64808003006104762fc8b4281cb0394013811d000615dc3dd814b866600c208ec62301cb009c2d980e50062000c3df805b0f9d03960138327043a088c013860306661efc07787cf01ca04745a189f6823b180c199816b027a0f9c08e8a090f6904763018517154e1e6c1b582e881cb042c4fb40279206000c44585770af223fc45e80270152039407cc2c90b2a30d42e640e58aee23fc48180030bfa222a013c90316ea0e3c013883d0af222f42bb88ff0006222c111821d0bfa0d9408a88e301ca2554058813d029606e447683e70b3a145c5ad40e58aee269c47f40278af222f4111821d004e02c447640278446240c2bb88ff0af222f416a82650006229c11f823b044200f407288e300c6001c07c87e10692009c5ba869b0d420e3c358895d0d2a0d042f98b830086095c0a782710b221a1a072c9030006222c2bb88ff044615e445e82d5114e090410f803d08e605c40b981870a2e047437e86a501ca2dd208ecc51023a1b4a0c3c5fd032a06740cb81a9031625520b8c47d0f7a071408d894481bb29c447040cf848204dc5e880dd019d059e00c800f002e0f22096c63518b104a616b83531611048e070851708e601dc08d8a6900460e5c59a894d085208540d8875103b1048619687a68207062c0c38a0681e70b741c7834081df03cc41f882d01de040c26784c302161e8441988350a2e0484411811b14d21bf4357804b16e9048641f800314f5040e41684db01dd03d616480a881e720fc09080030662209a077c0ef038e209a077c3a31306175a068cb4503ea1e6c5a987e081930da405440bd81b2022204ec1bb032501fe18d87e880c706bc0198063013a222c45e807f017a03bc01a87bd06d603bc00388ff120623b45ba8afb10b202be2bb815a80ff0274445836b006622f40d7850d185e03ec09481c10246034418c807f015e059c09689ea817b0dac003856911fd02760d780330a1a027419880bd019200de2678036819315b43f940bd8bf2))) (q (q (ReplayFast.packedGroup 6 0x34c09087ed00b60c7c3d3884310ba2bec4418035011501d64ae85170e82086c493811b0a2e01dc0a989ae806315a401840378df21962011c127011604ac01b882708fa1dcc0628335063e19b43d388431106038403a89b7168a008c101834914a613ac1b0412b821600dc413847d025303142eb41278fda04862bb8030806705a40194117838200ca08ac36b006501ee03d80328227142c01941058a1e00ca05ac5e70866005c00780190169010e1aa8042807b13d401e40fb97be029207cc92101a5001e002800681ef02b45cc40f1800a269a041c0150105008601080d3815a2202068c8bd000a22ea063c795000a1e4205fc7bd000a1eea04dc8a7000a228a02bc09b00ae28d201ec0db034e058a01dc03b007a26bc3b540bb812a246c42c4083864a07aa03cc16d006500262fe80bf00121ef4056888b0aee23fc059831910b2000407c8b7500c6004c192809480270d4405d4009802602fc056888b001221641878094801302fc056888b0012238c2bb88ff002600b40418b7500c6000416e838f0e3a1aa435686b3122a197c063819b0bfa01e2041c4f5010501e65ba80950f2a229c24683d901a201e401540c781b6020e0688032805b02fc2bb809111fd004e05f857711fe024405f800911c604bc0e2820116ea0b5c178869b0d4624bc038868f08e623b400480bf11c6080409781c50aee23fc056888b0f2a127406382fd16ea0b5c178869b0d46197c337892f033601c434780d1006613d400981a706a6089409d816115fa00b4120808304b22ffa068c5fd06d630744d940c7817e00240e2806310b2000434b869b124e2f6a05fc0b3015a00142bb80bf11d62e6c33640bf80b6001406380d1012a034c2bb8009004202fc55540d38aee1eea068c005064e031e0568577111101e603c803281871c743a68126817f0b5400080e1023622841228aae816f11ac166402f817a0252004c0b7095602b405b888b016617f408a80c906d604542f085e312aa002401740bb92661d3438e40b78166133c05685d70aee2e6a059cbe1000a30e2056c00300c501fe1a0834304be053c03f40ab8d461a84497891d00e2155204fc0db01b220ca048c063000a027c048408b811621ea04fc17f000a269c04f82cb0b9a06344aa409f800a269c0bf88030af222f40ca85cd12aa0ed40dc409d81ae060a026c34906d6013448d409581de20f2048c003111502364018089800a029203ec105006500a61968315064e00a4031402f88ca10fc24c85cd005e02cc03e4087825607ea038c5cf0a961222036c0e70111016e036847d00c6000c02d80c500e1016e199805a8103037c3a2405b80b6175a03fc1d30d1901c619680ee80db018c001812f00da01fc269833300e204ac06b809d092a075421680c680e3018c00183210666210c038807f09a602044998697019a274c4f0408180060ccc190884309a61a6c42e838f12ba08dc592407f80c6000c199888080e3018c0018333066a1fb2036c0ef06660482032c0fb0065018e46c89030baa064a02ac0d10065014e1ab835d00c600ca028c0bf0359013606c8032808304c4019403981222dd2019c7e100720ccc01940398fc6000c3e5831b0f8e0c9c077879b00721f0402087d7009a1f442fc866d03f61dc43ec404180821f44026c0390af21f02020c7e3000604743e54039866200ce3e580030fc500ae01581a10102001444580a912a900ae04a801f800a045200ec02b015500162d980050062000c2fa8192800b0014019801d0a1a04da00ec033000a11f41d18062800b00cc3018039168600cc00f831b000a0c9c077801d00821e8c4248059151a04da020c0330c062cfc19380ef000a007400f807301b21a5c351865f01fe28cc45a4039800a31f40198603168500ce07b8b75008216cc00e831b064e03bc0028021006600e404380e100a202ac34d86a3124e1ac432f892f15be284c1c6819b042a07444d2804d071e012c1a1811302a101465ba8041009a0c9c0778b7506a20c6c00e85b3004200cc043803900820e3c5db8005026e02a412580171832003c2bc80ad0839010600f801d06360c9c07780050b660084019808700721e6c3f1838f176e1f640208351015a03c2020c79b01c21d740de869b0d461da449386b10cbe24bc08981171426066c10a81e080730e8c020836b0f8d00ce00f8073064e03bc00f8b8b0b66008400e8b75025200740d384f5000a0c9c077831b0c062dd40438353158601c451b8a670d361a8c2e7803900a2015432d866f026a058c0b08afd00ca00b401980f5019203540a385c480671ac410182530682079410f828d010500b61e180c30db10016198800502d600b400f831b0c062cfc3fd879d003a1fcc3f4832701de00cc0d380d901a6014a019c3a30f82112c0198136800b0c9c0778331003e1e7400e802d0fe60c6c3f482d50c06038403686a30d421a94497891d147e1c844a184eb0f82173c09b836b0406179c2c3800480db0cc400f879d064e03bc070831b0fd20b542d982f105de080c1a488cb02b900b63018b4306620c9c077831b0fd2007c00e85b3004202b43ce80e105aa1d843fd8b45004601d41a48c5905e2080c0ae401d830201fc04f80f5003a0354046401d803a05240bc401d803a01fc00a80ef0b66027c09f802101c20c6c05d802d00da04e43f480b70fe5) (ReplayFast.packedGroup 6 0x2dd40d5800d0f7a238c3ca8063114e048c4768159071e05da00ec01d0ad2029200fc09f0129007600080ad00460324006815b01ca035409b85fd0056007403b81ed01ba10ec4aa401d815a008c2fe800101aa30d40b8400d815a263a005c01d11790006006800b00c6000c0118001003b16cc1988048801b002c053800080170034005806300060474011400b800215dc0068087001a018c001802300760034031800300460c9c00680630006008c02d800b012a080c1ae82d517160bcc351803d125e316419880210ff5006e57d801a801b00342bb8000801b018c001802303ee00340d5800b00c6000c0118001012a0d745ba838f0ad201ec06c80fd0ed200bc476401b806a23b2006c0631006000c011832300020254005835d03560b5410188e301ce0bcc2b4869b124e0fdc0318003004601ec006801b11da06645ba803f0095006e16a806308e6007433b894700be05cc28e83950145002e03180030046002c00f810b02be010400085b3020600c400d81a8803f018c00180230016010408a8107006225540c4843d0065002e03180030046007c193801f001601f423e844f0219007e00580630006008c08e8095001611f4000844f00a615dc04a847d00c6000c01180010356056c16a807b025e15a449a869b00ea23b4058896c8017000403180030046002c2bb809e8017007c0318003004600042bb800d001600f619887f88017018c001801f000200342bb8023001600ee19880a90fd1008626181288017025400f80e1025e080c17e89b70d361a8c3508927125e247401d84b300e2085419c800a801b00042b4857700c604bc04a820307ee163c453879511c607140d5807902461a6c35186a1121e23b4493895d0cbe24bc38b891d0ce6056425980710aaa0f2c1ec8021007a010c2e084510a560032010c021009a16dc2f5404d842a170429a85a30b3e06c40cf40438b3a17a4080817c807b146415582b90b720bac03682550b0900862dc85ea803f000400f857700c2200a00fc0630006277a000c001003e018c0018067064e23fa00fc0630006019c00080270ada000c03383230119006e0c480e88003000404a80630006019c00d801f01122e6c010805b00b203b200fc0630006019c47f80270ada0254031800300ce006c0048b7505ae23fc0138543012200041ae80c7013606ac1c7801f017e036402681a70ed21a6c35186b1023219bc07980430686095c0b1814f09ee01ac0e6401f80c6000c033832f0119006e000809500c6000c00d800501122e6c0a580fb00b2021a00dc0630006019c47f80270ada23fc04880950002018c0018067004e15ac27a80e706ba080c04d808d03560b54062869b0d46249c32f866f065e02fc0a0803d044a0494034801a801323fc02788e280030024000805100c6000c18d80668013018c0018067003e002447f40138042238a000c01f012a018c5ba80010025007e04a80890356018c0018067014a023410180c7013602442fe8115004e0cbc00f8543017e238c0e280790d361a8c350892f123a12cc10a800b8d62249c04a82d50406018c5ba800b071e012c1a181db018202841c680848163238c47684b7022102ae19887e881530c6c0ad407b80f6276c3ce409f864600a204bc001052d016600280bf00b202f406886a3168619b4497802118b223aa03dc32f134101de04a85b3000a007c0688051015601e40e288e300ee14c203cc095035607144db40298052200a036c1c90171014642c800510ad00ce081807900a200ca030c05b0f39017600a80830f79008e011888a809302cc0b74031820600c2022c11300f601e2017c10f0211009e003806280172dd41a88094800f001c0058465000a2552005c00b0bc217f40e1800a801b0a9c203400b800e17f4006802f0016009c00b84650b26300c05b85e714420554219840700c20c64119813c804f003401780070bfa005c2328593011602dc2f385cd0b8610cc01380f4801b003400385fd003211942c9808b015202dc05a8a210b86009c2018407028a0182013c59d009e001c048800507ce05640b28026805f013c00385fd01220014036805d008a003c232859301160f7405b85cd0b8603d42ce813d07ce009e017830f004d00be47188ed16ea216428b8c51071e2d42013c007000a013c0488319012e009c18681b7034e027c087840d009204cc32d890d005d01160228465001d011604885fd000a003c2c983dd144217342e1804502ca0c640db840280bb001c2fe8005009e02440ac800f08ca164c04583dd0b86101c51085cd02aa012402e80f5016208cc187815b004e027c04a898d034e0d7419f406d800a1cd2027c5fd003d001e03680070bfa02541b2801e800f01b400288bd0166200c0d580051186001c5ba838f05960b5c0648203022a0d243ca88a7012217f407889551442171420f842d0b3a126406682f30d361a84358895d01e62e0c02180a10be6095c127814d029e06cc17581e3009d02ae00288e307a202ac19781c48157035410185870156031616a80e305e501b6002806d12aa17f40d08365000a02442d985931346022c0628a2110060c9444880be818b16cc068406d8b66034404a800511c600144aa80a9012217f42c9808b0e421bcc352806c8117045408285e680ef13ac27a8031822a179a011c0310046034c0f980630046)) (q (ReplayFast.packedGroup 5 0x4a002c00500c6000c0008a8d0055001600d8015012a002c002805b00460064540800f02ce005c55b802100221c8a011c0630006000406f8509023d002e0318003000e000400580c90aee0022005c063000601ec00d800100c6000c06480070012168400a8b750016025406c806306a62bbc3a580ba8043018c006800b0a2e00dc07f401b803601442bb885900c602ac001401b80c6000c00d80210bf22d0c05940218002018c00180c9000e00242bb801b802a0254031800316ea006c03d8063001a0e3c005835305aa000c06c8afb05de0cc434d87fb097208da00dc063000601ec031800d0006005404a800b16ea0d4c16a81a701b22bec48d88ed0d361a8c01a89270d62257432f801b0e3a032c0798b9103be015a00ac0630006001c000801503ee033c42c802111a20022010c001002a216402e8063001a008460088ec8043018c00680030002033c00a8007001200840fb400b80c6002c001401f802e0ef2005c00b003e0c6c057400b803e15dc0054021806a217a00fc001003e112c09b8055000e00242fc80248017008400f8b750016008a00dc7f3066222f2005c063001a15a42ba800b023a006c42c4023801a000400e80a5089604da010c073003e000402a811700ca016c0228954803f001c00088e301ee008407c4007815a00340008023000e001400a80ef003e2e6c012805b017e03ec04c8c590cda23aa012c6bf01162ada003c00d08fa007403180ad004615b400384aa803f11f40068577003900360008029015a008c00688e302be027407c400d803e016c00080ad00460094000801f01062dd40068095015a008c01c869b124e30c40068001003e020c04a8063071e025a006c00d003f00040568023003e00b40af8331004e15e40af8031010e023a016c001015a008c00f802580aa041c081812c803f2dd40168063015a008c02380db003e0d4c16b8ac30d361a8c35089270d62063c497891d0122029401d84eb0066030c0798a0d0512077c017856901d6081c1ec8024805f16342c482d706a6018c000838f018603cc144802e80770244052800100c602b401180c906a62b0c350891d05ae1a6c0c786b1124e06440198587018603cc50685690512077c03780eb0cf2081c1ec89990aaa151412f4033807606aa014c0630052000a017c1df00fd00a600080ed0192041c014402b90b22b1408f40038006008a014c0d7025900760068063015a008c000801d011a200c01487f90f3a02542fc8027034e024c5a487fb0cda1fca013c08101161d1200ec0ad00460cc400e4021820a068a00ec0ad0046007401380a50aea02b4011801f117a02b40118027014a) (ReplayFast.packedGroup 1 0x70002224c45380230032003c00f4001800a018c001831b0002018c001800701920024002857700c602a40014005800e0014006801d0aee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h50 h52 h58 h59 h60 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3995,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u50 Z879 50),Z1848,Z3307⟩,⟨⟨(R u7 Z303 7),Z4070,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1129,Z2124,Z3506⟩,⟨⟨Z483,(R Z4164 u127 127),Z483,Z483⟩,Z1358,(R u126 Z2367 126),Z3746⟩,⟨(R u7 Z723 7),Z1558,(R u37 Z2712 37),Z3921⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4016 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,(R u37 Z1906 37),Z3332⟩,⟨⟨(R u7 Z338 7),Z4094,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1174 71),(R (R Z2191 u44 44) u59 59),Z3568⟩,⟨Z515,(R u92 Z1430 92),Z2408,Z3780⟩,⟨Z768,(R (R Z1603 u93 93) u127 127),Z2811,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4034 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u52 Z980 52),(R u37 (R u7 Z1962 7) 37),Z3388⟩,⟨⟨(R u1 Z402 1),Z4114,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1205,Z2256,Z3614⟩,⟨(R u92 Z588 92),(R Z1469 u61 61),Z2487,Z3854⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),(R Z2883 u64 64),Z3960⟩⟩,⟨⟨⟨Z188,(R Z4052 u93 93),Z188,Z188⟩,Z1050,Z2034,Z3439⟩,⟨⟨Z456,Z4136,Z456,Z456⟩,(R u57 Z1251 57),Z2275,Z3670⟩,⟨Z675,(R Z1526 u62 62),(R (R Z2643 u113 113) u116 116),Z3899⟩,⟨(R u1 Z827 1),Z1756,(R u126 (R u125 Z3193 125) 126),(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,Z885,(R Z1868 u116 116),(R Z3315 u127 127)⟩,⟨⟨(R u7 Z314 7),Z4075,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1141 7),(R (R Z2141 u44 44) u58 58),Z3521⟩,⟨Z489,(R (R Z1366 u28 28) u59 59),(R u126 Z2372 126),Z3754⟩,⟨(R u71 Z740 71),Z1563,(R u50 Z2754 50),Z3925⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,Z935,(R u37 Z1910 37),Z3337⟩,⟨⟨(R u7 Z342 7),(R Z4098 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1184,(R (R Z2217 u105 105) u123 123),Z3574⟩,⟨Z535,(R u92 Z1434 92),Z2439,Z3820⟩,⟨Z772,(R Z1627 u28 28),Z2824,Z3946⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,(R Z991 u28 28),(R u101 (R u71 Z1988 71) 101),Z3401⟩,⟨⟨(R u65 Z424 65),Z4118,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1223,Z2260,Z3618⟩,⟨Z599,Z1500,(R u57 Z2506 57),Z3875⟩,⟨Z803,(R u101 (R u65 Z1698 65) 101),Z2909,(R Z3964 u93 93)⟩⟩,⟨⟨⟨Z261,(R Z4056 u93 93),Z261,Z261⟩,Z1087,Z2054,Z3449⟩,⟨⟨Z460,Z4142,Z460,Z460⟩,Z1293,(R Z2299 u61 61),Z3701⟩,⟨Z702,(R u126 Z1541 126),(R u52 (R u50 Z2648 50) 52),Z3904⟩,⟨(R u65 Z843 65),Z1773,Z3231,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,Z907,(R u37 Z1876 37),Z3322⟩,⟨⟨(R u71 Z321 71),Z4080,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R (R Z2164 u105 105) u122 122),Z3528⟩,⟨Z494,(R u92 Z1422 92),(R Z2377 u109 109),Z3758⟩,⟨(R u71 Z749 71),Z1568,(R u50 Z2772 50),Z3931⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,Z958,(R u101 Z1934 101),Z3353⟩,⟨⟨(R u71 Z362 71),Z4104,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1193,(R Z2221 u123 123),Z3589⟩,⟨Z548,(R u92 Z1438 92),(R Z2457 u44 44),Z3824⟩,⟨Z776,(R (R Z1631 u28 28) u64 64),(R (R Z2858 u117 117) u127 127),Z3950⟩⟩,⟨⟨⟨Z155,Z4042,Z155,Z155⟩,Z1027,Z2011,Z3425⟩,⟨⟨Z444,Z4125,Z444,Z444⟩,Z1231,Z2264,Z3645⟩,⟨(R Z621 u5 5),Z1505,(R u52 (R u50 Z2557 50) 52),Z3883⟩,⟨Z807,(R u50 Z1726 50),(R u57 Z2928 57),Z3968⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4061 u93 93),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1102,Z2061,Z3469⟩,⟨⟨Z472,Z4148,Z472,Z472⟩,(R (R Z1312 u28 28) u58 58),Z2336,Z3713⟩,⟨(R u7 Z707 7),(R u126 Z1545 126),(R u52 Z2654 52),(R Z3908 u93 93)⟩,⟨Z866,Z1813,(R (R Z3235 u61 61) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z915 u114 114),(R u101 Z1889 101),Z3326⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R (R Z2168 u105 105) u122 122),Z3550⟩,⟨Z500,(R u92 Z1426 92),Z2392,Z3763⟩,⟨Z761,Z1584,(R u126 Z2799 126),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z973,(R u101 Z1939 101),Z3382⟩,⟨⟨(R u71 Z368 71),Z4109,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1198,Z2252,Z3596⟩,⟨(R (R Z571 u28 28) u44 44),(R u92 Z1442 92),Z2482,Z3833⟩,⟨Z785,(R u92 Z1651 92),(R u52 Z2866 52),Z3955⟩⟩,⟨⟨⟨Z161,(R Z4047 u60 60),Z161,Z161⟩,Z1034,Z2028,Z3432⟩,⟨⟨Z452,(R Z4131 u127 127),Z452,Z452⟩,(R u57 Z1244 57),Z2268,Z3663⟩,⟨Z652,Z1512,(R u52 Z2601 52),Z3895⟩,⟨(R u1 Z814 1),(R u50 Z1732 50),(R u126 (R u125 Z3186 125) 126),Z3972⟩⟩,⟨⟨⟨Z291,Z4066,Z291,Z291⟩,Z1125,(R u57 Z2080 57),Z3500⟩,⟨⟨Z478,Z4158,Z478,Z478⟩,(R u92 Z1328 92),Z2347,Z3719⟩,⟨(R u7 Z716 7),Z1554,(R u52 (R u50 Z2663 50) 52),Z3914⟩,⟨Z875,Z1819,(R u126 Z3303 126),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3996 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u50 Z882 50),(R Z1865 u116 116),Z3308⟩,⟨⟨(R u7 Z304 7),Z4071,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1132 7),Z2126,Z3510⟩,⟨⟨Z484,(R (R Z4166 u60 60) u127 127),Z484,Z484⟩,(R (R Z1363 u28 28) u59 59),Z2368,Z3749⟩,⟨(R u71 Z733 71),Z1559,(R u37 Z2716 37),Z3922⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4017,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R u37 Z1907 37),Z3333⟩,⟨⟨(R u7 Z339 7),Z4095,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,(R (R Z2193 u44 44) u59 59),Z3569⟩,⟨Z519,(R u92 Z1431 92),(R (R Z2432 u109 109) u127 127),Z3803⟩,⟨Z769,Z1606,Z2815,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4035,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,(R u37 (R u7 Z1971 7) 37),Z3390⟩,⟨⟨Z410,Z4115,Z410,Z410⟩,Z1217,Z2257,Z3615⟩,⟨(R u92 Z591 92),(R Z1470 u61 61),(R u57 (R u50 Z2490 50) 57),Z3861⟩,⟨Z797,(R u37 (R u1 Z1677 1) 37),(R Z2906 u116 116),Z3961⟩⟩,⟨⟨⟨Z190,(R Z4053 u93 93),Z190,Z190⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2048,Z3443⟩,⟨⟨Z457,(R Z4137 u60 60),Z457,Z457⟩,(R u57 Z1253 57),(R u37 Z2278 37),Z3689⟩,⟨Z678,Z1537,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3900⟩,⟨(R u1 Z830 1),(R Z1761 u114 114),(R u126 (R u125 Z3194 125) 126),(R Z3979 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4001 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R Z1869 u116 116),Z3318⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4076 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1145 7),(R Z2142 u58 58),Z3522⟩,⟨Z490,(R u92 Z1375 92),Z2373,Z3755⟩,⟨(R u71 Z742 71),Z1564,(R u50 Z2760 50),Z3926⟩⟩,⟨⟨⟨Z61,Z4021,Z61,Z61⟩,Z940,(R u37 Z1912 37),Z3339⟩,⟨⟨(R u7 Z344 7),(R Z4101 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1186,(R Z2218 u105 105),Z3575⟩,⟨Z540,(R u92 Z1435 92),Z2444,Z3821⟩,⟨Z773,(R (R Z1628 u28 28) u64 64),Z2829,Z3947⟩⟩,⟨⟨⟨Z152,Z4039,Z152,Z152⟩,(R u92 Z1001 92),(R u101 (R u71 Z1997 71) 101),Z3408⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4119,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1226,Z2261,Z3619⟩,⟨Z602,Z1501,(R u52 (R u50 Z2544 50) 52),Z3880⟩,⟨Z804,Z1712,(R Z2910 u116 116),Z3965⟩⟩,⟨⟨⟨Z264,(R Z4057 u93 93),Z264,Z264⟩,Z1097,Z2056,Z3452⟩,⟨⟨Z461,Z4143,Z461,Z461⟩,(R Z1309 u28 28),Z2329,Z3707⟩,⟨Z703,(R u126 Z1542 126),(R u52 (R u50 Z2650 50) 52),Z3905⟩,⟨(R u65 Z849 65),Z1788,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z3983 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z912 u114 114),(R u37 Z1883 37),Z3323⟩,⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1158 71),(R Z2165 u105 105),Z3530⟩,⟨Z496,(R u92 Z1423 92),Z2382,Z3759⟩,⟨(R u71 Z751 71),Z1569,(R u126 Z2793 126),Z3932⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,Z964,(R u101 Z1936 101),Z3359⟩,⟨⟨(R u71 Z363 71),Z4105,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1194,(R (R Z2222 u105 105) u123 123),Z3591⟩,⟨(R Z567 u28 28),(R u92 Z1439 92),(R (R Z2458 u44 44) u64 64),Z3825⟩,⟨Z777,(R (R Z1632 u28 28) u64 64),Z2859,Z3951⟩⟩,⟨⟨⟨Z156,Z4043,Z156,Z156⟩,Z1028,Z2022,Z3427⟩,⟨⟨Z446,(R Z4126 u60 60),Z446,Z446⟩,Z1233,Z2265,Z3651⟩,⟨(R Z625 u5 5),Z1506,(R u50 Z2560 50),Z3884⟩,⟨Z809,Z1727,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4062 u60 60) u93 93),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1114,(R u57 Z2067 57),Z3477⟩,⟨⟨Z473,Z4149,Z473,Z473⟩,(R Z1313 u58 58),Z2340,Z3715⟩,⟨(R u7 Z710 7),(R u126 Z1546 126),(R u52 Z2657 52),Z3909⟩,⟨Z869,Z1814,(R (R Z3237 u59 59) u61 61),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z916 u114 114),(R u101 Z1890 101),Z3327⟩,⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),(R Z2169 u122 122),Z3563⟩,⟨Z503,(R u92 Z1427 92),Z2394,Z3764⟩,⟨Z762,Z1585,(R (R Z2802 u114 114) u117 117),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u52 Z974 52),(R u101 Z1940 101),Z3384⟩,⟨⟨(R u71 Z369 71),Z4110,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1199,Z2253,Z3599⟩,⟨(R (R Z572 u28 28) u44 44),(R u92 Z1444 92),Z2484,Z3835⟩,⟨Z791,Z1656,Z2869,Z3956⟩⟩,⟨⟨⟨Z164,(R Z4049 u127 127),Z164,Z164⟩,Z1038,Z2029,Z3433⟩,⟨⟨Z453,Z4132,Z453,Z453⟩,(R u57 Z1245 57),Z2269,Z3665⟩,⟨Z654,Z1514,Z2639,Z3896⟩,⟨(R u1 Z817 1),Z1749,(R u126 (R u125 Z3187 125) 126),Z3973⟩⟩,⟨⟨⟨Z293,Z4067,Z293,Z293⟩,Z1126,Z2086,Z3501⟩,⟨⟨Z479,(R Z4159 u60 60),Z479,Z479⟩,(R (R Z1339 u89 89) u122 122),(R Z2353 u62 62),Z3722⟩,⟨(R u7 Z719 7),Z1555,(R u52 Z2666 52),Z3915⟩,⟨Z876,(R u52 Z1830 52),(R u126 Z3304 126),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3998 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u50 Z883 50),Z1866,Z3309⟩,⟨⟨(R u7 Z305 7),Z4072,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),(R (R Z2138 u44 44) u58 58),Z3512⟩,⟨Z485,(R (R Z1364 u28 28) u59 59),(R u126 Z2369 126),Z3752⟩,⟨(R u71 Z736 71),Z1560,(R Z2722 u61 61),Z3923⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4018 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,Z928,(R u37 Z1908 37),Z3334⟩,⟨⟨(R u7 Z340 7),Z4096,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,(R (R Z2194 u44 44) u59 59),Z3570⟩,⟨Z523,(R u92 Z1432 92),(R (R Z2434 u109 109) u127 127),Z3805⟩,⟨Z770,Z1609,Z2817,(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4036,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u52 Z986 52),(R u37 (R u7 Z1973 7) 37),Z3395⟩,⟨⟨(R u65 Z415 65),Z4116,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1219,Z2258,Z3616⟩,⟨(R u92 Z592 92),(R Z1472 u61 61),(R u57 (R u50 Z2493 50) 57),Z3866⟩,⟨Z800,(R u37 (R u1 Z1678 1) 37),(R Z2907 u116 116),Z3962⟩⟩,⟨⟨⟨Z247,(R Z4054 u93 93),Z247,Z247⟩,Z1076,Z2049,Z3445⟩,⟨⟨Z458,(R Z4139 u127 127),Z458,Z458⟩,(R u57 Z1254 57),(R u37 Z2285 37),Z3690⟩,⟨Z689,(R u126 Z1539 126),(R (R Z2645 u116 116) u123 123),Z3902⟩,⟨Z833,(R Z1763 u114 114),(R u126 Z3204 126),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,(R Z1870 u116 116),Z3319⟩,⟨⟨(R u71 Z319 71),(R Z4078 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),(R (R Z2143 u44 44) u58 58),Z3524⟩,⟨Z492,(R (R Z1393 u89 89) u123 123),(R u126 Z2374 126),Z3756⟩,⟨(R u71 Z745 71),Z1565,(R u50 Z2765 50),Z3929⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,Z947,(R u101 Z1932 101),Z3341⟩,⟨⟨Z360,(R Z4102 u127 127),Z360,Z360⟩,Z1187,(R (R Z2219 u105 105) u123 123),Z3578⟩,⟨Z545,(R u92 Z1436 92),Z2450,Z3822⟩,⟨Z774,(R (R Z1629 u28 28) u64 64),Z2839,Z3948⟩⟩,⟨⟨⟨Z153,Z4040,Z153,Z153⟩,Z1023,(R u101 (R u71 Z1999 71) 101),Z3417⟩,⟨⟨Z440,Z4122,Z440,Z440⟩,Z1228,Z2262,Z3620⟩,⟨Z605,Z1502,(R u50 Z2547 50),Z3881⟩,⟨Z805,Z1723,(R Z2911 u116 116),Z3966⟩⟩,⟨⟨⟨Z267,(R Z4058 u93 93),Z267,Z267⟩,Z1098,Z2059,Z3454⟩,⟨⟨Z467,(R Z4144 u60 60),Z467,Z467⟩,(R (R Z1310 u28 28) u58 58),Z2330,Z3708⟩,⟨Z704,Z1543,(R u52 (R u50 Z2651 50) 52),Z3906⟩,⟨Z864,Z1791,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z913 u114 114),(R u37 Z1885 37),Z3324⟩,⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1161 71),(R (R Z2166 u105 105) u122 122),Z3531⟩,⟨Z497,(R u92 Z1424 92),Z2385,Z3760⟩,⟨Z758,Z1571,(R u126 Z2794 126),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R u101 Z1937 101),Z3372⟩,⟨⟨(R u71 Z366 71),Z4106,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1196,Z2250,Z3593⟩,⟨(R (R Z569 u28 28) u44 44),(R u92 Z1440 92),(R (R Z2460 u44 44) u64 64),Z3829⟩,⟨Z778,(R u92 Z1643 92),Z2862,Z3952⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,Z1030,Z2025,Z3428⟩,⟨⟨Z450,(R Z4127 u60 60),Z450,Z450⟩,(R u57 Z1239 57),Z2266,Z3658⟩,⟨Z626,Z1508,(R (R u50 Z2566 50) u58 58),Z3885⟩,⟨Z810,(R u50 Z1728 50),(R u92 Z3097 92),Z3970⟩⟩,⟨⟨⟨Z287,(R (R Z4064 u93 93) u127 127),Z287,Z287⟩,Z1123,(R u57 Z2070 57),Z3483⟩,⟨⟨Z476,(R Z4150 u60 60),Z476,Z476⟩,(R (R Z1314 u28 28) u58 58),Z2342,Z3716⟩,⟨(R u7 Z713 7),(R Z1547 u93 93),(R u52 (R u50 Z2659 50) 52),Z3910⟩,⟨(R u50 Z871 50),Z1817,(R u126 Z3301 126),Z3988⟩⟩⟩,⟨⟨⟨⟨Z35,Z4013,Z35,Z35⟩,Z917,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3328⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4090,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1169 71),Z2170,Z3564⟩,⟨Z509,(R u92 Z1428 92),Z2401,Z3776⟩,⟨Z764,(R (R Z1601 u93 93) u127 127),Z2806,Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4031 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z976,(R u101 Z1941 101),Z3385⟩,⟨⟨(R u1 Z392 1),(R Z4111 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1200,Z2254,Z3602⟩,⟨(R u92 Z575 92),(R u92 Z1445 92),Z2485,Z3837⟩,⟨Z794,Z1659,Z2875,(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z182,(R Z4050 u93 93),Z182,Z182⟩,Z1041,Z2030,Z3434⟩,⟨⟨Z454,Z4133,Z454,Z454⟩,(R u57 Z1248 57),Z2270,Z3666⟩,⟨Z656,Z1517,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3897⟩,⟨(R u1 Z821 1),Z1751,(R u126 (R u125 Z3188 125) 126),Z3975⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4068,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1127,Z2117,Z3503⟩,⟨⟨Z481,(R Z4161 u127 127),Z481,Z481⟩,Z1341,(R Z2354 u62 62),Z3724⟩,⟨(R u7 Z720 7),Z1556,(R u37 Z2703 37),Z3916⟩,⟨(R u50 Z877 50),Z1831,(R u126 Z3305 126),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z884 50),(R Z1867 u116 116),Z3310⟩,⟨⟨(R u7 Z306 7),Z4074,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R (R Z2140 u44 44) u58 58),Z3519⟩,⟨Z487,(R (R Z1365 u28 28) u59 59),(R u126 Z2371 126),Z3753⟩,⟨(R u71 Z739 71),Z1562,Z2753,Z3924⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4019,(R u1 Z42 1),(R u1 Z42 1)⟩,Z932,(R u37 Z1909 37),Z3335⟩,⟨⟨(R u7 Z341 7),(R Z4097 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1183,(R (R Z2195 u44 44) u59 59),Z3572⟩,⟨Z529,(R u92 Z1433 92),Z2435,Z3806⟩,⟨Z771,Z1614,Z2821,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4037,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u52 Z989 52),(R u37 (R u7 Z1974 7) 37),Z3397⟩,⟨⟨(R u65 Z418 65),Z4117,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1221,Z2259,Z3617⟩,⟨Z594,(R Z1473 u61 61),(R u57 (R u50 Z2497 50) 57),Z3868⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),(R Z2908 u116 116),Z3963⟩⟩,⟨⟨⟨Z259,(R Z4055 u93 93),Z259,Z259⟩,Z1080,Z2051,Z3446⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,Z1288,(R u37 Z2291 37),Z3696⟩,⟨Z701,Z1540,(R (R Z2646 u113 113) u123 123),Z3903⟩,⟨(R u65 Z840 65),Z1765,(R u126 (R Z3210 u122 122) 126),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z901,(R u37 Z1874 37),Z3321⟩,⟨⟨(R u71 Z320 71),Z4079,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),Z2156,Z3525⟩,⟨Z493,(R u92 Z1421 92),(R u126 Z2375 126),Z3757⟩,⟨(R u71 Z746 71),Z1566,(R u50 Z2766 50),Z3930⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4023,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,(R u101 Z1933 101),Z3351⟩,⟨⟨(R u71 Z361 71),Z4103,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1191,(R (R Z2220 u105 105) u123 123),Z3579⟩,⟨Z546,(R u92 Z1437 92),(R (R Z2456 u44 44) u64 64),Z3823⟩,⟨Z775,(R Z1630 u64 64),(R (R Z2856 u117 117) u127 127),Z3949⟩⟩,⟨⟨⟨Z154,Z4041,Z154,Z154⟩,Z1025,(R u101 (R u71 Z2000 71) 101),Z3424⟩,⟨⟨Z443,Z4123,Z443,Z443⟩,Z1229,Z2263,Z3644⟩,⟨Z609,Z1503,(R u50 Z2551 50),Z3882⟩,⟨Z806,(R u50 Z1724 50),(R u57 Z2926 57),Z3967⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4060 u93 93),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1101,Z2060,Z3456⟩,⟨⟨Z470,(R Z4146 u127 127),Z470,Z470⟩,(R (R Z1311 u28 28) u58 58),Z2333,Z3710⟩,⟨Z705,(R u126 Z1544 126),(R u52 Z2653 52),(R Z3907 u93 93)⟩,⟨Z865,Z1799,(R (R (R Z3234 u59 59) u61 61) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z914 u114 114),(R u37 (R Z1888 u5 5) 37),Z3325⟩,⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),(R (R Z2167 u105 105) u122 122),Z3545⟩,⟨Z499,(R u92 Z1425 92),Z2388,Z3762⟩,⟨Z759,Z1572,Z2795,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,(R u101 Z1938 101),Z3373⟩,⟨⟨(R u71 Z367 71),Z4107,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1197,Z2251,Z3595⟩,⟨(R (R Z570 u28 28) u44 44),(R u92 Z1441 92),(R (R Z2461 u44 44) u64 64),Z3830⟩,⟨Z780,(R u92 Z1644 92),(R u52 Z2865 52),Z3953⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,Z1032,Z2026,Z3430⟩,⟨⟨Z451,(R Z4130 u127 127),Z451,Z451⟩,(R u57 Z1242 57),Z2267,Z3661⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1511,Z2594,Z3886⟩,⟨Z811,(R u50 Z1729 50),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨Z290,Z4065,Z290,Z290⟩,Z1124,(R u57 Z2074 57),Z3495⟩,⟨⟨Z477,(R Z4152 u127 127),Z477,Z477⟩,(R u92 Z1326 92),Z2344,Z3718⟩,⟨(R u7 Z714 7),Z1553,(R u52 (R u50 Z2660 50) 52),Z3913⟩,⟨(R u50 Z873 50),Z1818,(R u126 Z3302 126),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4014 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,Z919,Z1905,Z3331⟩,⟨⟨(R u7 Z335 7),Z4093,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1171 71),Z2183,Z3566⟩,⟨Z512,(R u92 Z1429 92),Z2404,Z3778⟩,⟨Z765,(R (R Z1602 u93 93) u127 127),Z2808,Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4033 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u52 Z977 52),Z1957,Z3386⟩,⟨⟨(R u1 Z398 1),(R Z4113 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1202,Z2255,Z3613⟩,⟨(R u92 Z584 92),(R u92 Z1446 92),Z2486,Z3841⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),(R u52 Z2878 52),(R Z3959 u127 127)⟩⟩,⟨⟨⟨Z187,(R Z4051 u93 93),Z187,Z187⟩,(R Z1046 u5 5),Z2031,Z3437⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,(R u57 Z1250 57),Z2272,Z3668⟩,⟨Z667,(R Z1525 u62 62),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3898⟩,⟨(R u1 Z823 1),Z1753,(R u126 (R u125 Z3192 125) 126),Z3976⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4069,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,Z2122,Z3505⟩,⟨⟨Z482,(R Z4162 u60 60),Z482,Z482⟩,Z1355,Z2366,Z3733⟩,⟨(R u7 Z722 7),Z1557,(R u37 Z2710 37),Z3920⟩,⟨Z878,(R Z1840 u44 44),(R u126 Z3306 126),Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
