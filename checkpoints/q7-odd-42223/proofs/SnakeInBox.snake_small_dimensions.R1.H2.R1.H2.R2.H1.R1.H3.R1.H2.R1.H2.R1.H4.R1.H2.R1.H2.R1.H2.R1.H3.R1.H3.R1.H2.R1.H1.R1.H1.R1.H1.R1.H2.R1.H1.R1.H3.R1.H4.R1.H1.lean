import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2296180 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (lf 4362346513) (lf 1441187619047604256) (lf 893005)) (node (node (lf 112710479126669) (lf 10469629980) (lf 112710479126669) (lf 112710479126669)) (lf 100617059360931) (lf 14027432133) (lf 8389615707)) (node (node (lf 83417800140907063963435012) (lf 13893107776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468971) (lf 972895731106496662) (lf 3391763)) (node (lf 1269787) (lf 1387137825643986964) (lf 6376054815) (lf 3506497))) (node (node (node (lf 4630585349) (lf 11275395112) (lf 4630585349) (lf 4630585349)) (lf 6644097059) (lf 581699) (lf 909359)) (node (node (lf 1695903) (lf 117659019165736) (lf 1695903) (lf 1695903)) (lf 10920940892388331913224) (lf 1958095) (lf 208915598770268)) (node (node (lf 117110136348821) (lf 14228774996) (lf 117110136348821) (lf 117110136348821)) (lf 26941189365801) (lf 1777817) (lf 3277083)) (node (lf 85837127537679366701088780) (lf 11437512780695877238806) (lf 876643) (lf 3424597))) (node (node (node (lf 73735) (lf 1695879) (lf 73735) (lf 73735)) (lf 3557072931) (lf 15503909063) (lf 1657385142991847472)) (node (node (lf 11879456905) (lf 102266661453876) (lf 11879456905) (lf 11879456905)) (lf 10994736874783114616866) (lf 14698602707) (lf 14093861976347205419070)) (node (lf 47832447049751) (lf 106114751766697) (lf 68725718605909) (lf 3457321)) (node (lf 4228128799) (lf 855786745484361882) (lf 1071984270166999238) (lf 3440993))) (node (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (lf 99517145063557) (lf 1794253) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 116560447045686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739125925) (lf 121510599237781) (lf 3547567)) (node (lf 13745439023113) (lf 3959840787) (lf 139103053717709) (lf 3359031)) (node (lf 12819095703) (lf 4228341791) (lf 109412288176133265261609002) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (lf 106113677893785) (lf 1441187619047604256) (lf 7315497005)) (node (node (lf 139271) (lf 15436316700) (lf 139271) (lf 139271)) (lf 6715398561535624495238) (lf 15906611405) (lf 1007675)) (node (node (lf 117108257235091) (lf 138551351017536) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 5973401685) (lf 3211543)) (node (lf 50031738724379) (lf 12148162724) (lf 6376103969) (lf 3227973))) (node (node (node (lf 4630683653) (lf 12080701492) (lf 4630683653) (lf 4630683653)) (lf 11476967587) (lf 1630403) (lf 131407344681134)) (node (node (lf 1140957193) (lf 100067101294636) (lf 1140957193) (lf 1140957193)) (lf 792726454291169416) (lf 5436448785) (lf 139105000063196)) (node (node (lf 7822230220957885309074) (lf 1884367) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35737416605737) (lf 104576584825608357357961242) (lf 3522845)) (node (lf 121506840682651) (lf 104465887019174) (lf 15772442787) (lf 3359063))) (node (node (node (lf 1122439) (lf 14362402902) (lf 1122439) (lf 1122439)) (lf 29139809902597) (lf 15638077639) (lf 974931)) (node (node (lf 1204243) (lf 12080242740) (lf 1204243) (lf 1204243)) (lf 129205167038635) (lf 1744981) (lf 3187075)) (node (lf 100615582834835) (lf 797232803100295312) (lf 8389369941) (lf 3260715)) (node (lf 6375596059) (lf 1126002723126591642) (lf 1071983720075411622) (lf 3539297))) (node (node (node (lf 10268844169) (lf 116558433779736) (lf 10268844169) (lf 10268844169)) (lf 810742502000967812) (lf 1794243) (lf 974935)) (node (node (lf 29139004465171) (lf 105565599039546) (lf 29139004465171) (lf 29139004465171)) (lf 130303739076749) (lf 972894631594852500) (lf 3326217)) (node (lf 10330573015638421454856) (lf 12148170899) (lf 1135028616763703500) (lf 3506487)) (node (lf 1318945) (lf 106115691405495) (lf 16846282987) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 864779649745649816) (lf 141300197630113) (lf 139104127639725)) (node (node (lf 9961593105864873607174) (lf 100066832859176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26940786663461) (lf 1695823) (lf 16980598971)) (node (node (lf 86321931657349) (lf 14228676692) (lf 86321931657349) (lf 86321931657349)) (lf 11745452199) (lf 14564384981) (lf 3375385)) (node (lf 102815008792731) (lf 12148048020) (lf 6241787937) (lf 3342663))) (node (node (node (lf 10000375941) (lf 12483354682) (lf 10000375941) (lf 10000375941)) (lf 15235113123) (lf 5704884293) (lf 7449944145)) (node (node (lf 5435957257) (lf 13087637548) (lf 5435957257) (lf 5435957257)) (lf 1044931881915957384) (lf 5839167571) (lf 7986864191)) (node (node (lf 1237015) (lf 15436775508) (lf 1237015) (lf 1237015)) (lf 3288702993) (lf 14967070931) (lf 3309861)) (node (lf 121506840682645) (lf 855784546461073558) (lf 7046996005) (lf 3490135))) (node (node (node (lf 1122313) (lf 16912539772) (lf 1122313) (lf 1122313)) (lf 3557138469) (lf 972891882010476680) (lf 1007667)) (node (node (lf 1812127763) (lf 15436513332) (lf 1812127763) (lf 1812127763)) (lf 1053937981860438178) (lf 51132995510293) (lf 3260675)) (node (lf 100615985488019) (lf 3691421747) (lf 8389369885) (lf 3457325)) (node (lf 86441664369572614550798358) (lf 35738356211743) (lf 15638257833) (lf 3457381))) (node (node (node (lf 1155085) (lf 92369446043676) (lf 1155085) (lf 1155085)) (lf 30239724199971) (lf 1679437) (lf 17181769944)) (node (node (lf 46731190542357) (lf 13893058618) (lf 46731190542357) (lf 46731190542357)) (lf 1062944631225090188) (lf 103367511432038939215151174) (lf 3162383)) (node (lf 88520954912905) (lf 12550824099) (lf 1135028616360984732) (lf 3506491)) (node (lf 35736342732825) (lf 106115691372703) (lf 1941613) (lf 3539315)))) (node (node (node (node (lf 1089541) (lf 10201653272) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 1153027620231053472) (lf 138554371571884)) (node (node (lf 1695889) (lf 13087604776) (lf 1695889) (lf 1695889)) (lf 10920940892388331929636) (lf 909391) (lf 1711436586065690716)) (node (node (lf 117108257235077) (lf 1884355) (lf 117108257235077) (lf 117108257235077)) (lf 16040452263) (lf 14564384921) (lf 3490073)) (node (lf 981871590655615122) (lf 65425170161703) (lf 1585318752055590944) (lf 3260747))) (node (node (node (lf 13221666949) (lf 1105987) (lf 13221666949) (lf 13221666949)) (lf 29139809902627) (lf 14295801989) (lf 7047094321)) (node (node (lf 82209907429036952849055752) (lf 117659287601196) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58827026571307) (lf 5839151123) (lf 1720442135784570942)) (node (node (lf 30238650343447) (lf 16913318012) (lf 30238650343447) (lf 30238650343447)) (lf 4362477585) (lf 1810525) (lf 3309863)) (node (lf 990878240020267148) (lf 11585104751532957909018) (lf 1603338648525766692) (lf 3277149))) (node (node (node (lf 9739988966106397196292) (lf 98966247473176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 99517145063587) (lf 1044953874766004360) (lf 13651140118577370775602)) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (lf 90673421184014633310388236) (lf 12544200348022960848916) (lf 3350935)) (node (lf 7895918115861830975622) (lf 3959873587) (lf 105181121517887267174711324) (lf 3424565)) (node (lf 14966595743) (lf 34638576148527) (lf 7449976939) (lf 3391851))) (node (node (node (lf 9887797112474236461060) (lf 102265050841116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100616656707747) (lf 5436448781) (lf 17181769944)) (node (node (lf 29139004465157) (lf 138550948364346) (lf 29139004465157) (lf 29139004465157)) (lf 3288719399) (lf 119311441748167) (lf 3293455)) (node (lf 972865490711134356) (lf 29140480991253) (lf 778327) (lf 3375425)) (node (lf 4362346525) (lf 864796144030826654) (lf 8389501035) (lf 3219847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910173) (lf 175926223028272) (lf 892973)) (node (node (lf 95118293049477) (lf 13892812828) (lf 95118293049477) (lf 95118293049477)) (lf 127005338427555) (lf 15906513101) (lf 8389615675)) (node (node (lf 83418980732527781374738436) (lf 116561118134336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 999917878962077846) (lf 3490067)) (node (lf 32437673631771) (lf 1387137825643986964) (lf 122610177917086) (lf 3522881))) (node (node (node (lf 2483134469) (lf 11543085063) (lf 2483134469) (lf 2483134469)) (lf 6644129827) (lf 680003) (lf 7449960495)) (node (node (lf 1695919) (lf 15436415016) (lf 1695919) (lf 1695919)) (lf 92919941079177) (lf 1712209) (lf 141304224768221)) (node (node (lf 117110136283269) (lf 14362001487) (lf 117110136283269) (lf 117110136283269)) (lf 35737416622121) (lf 1794139) (lf 3326235)) (node (lf 10478164982626875818004) (lf 11437512784544503480342) (lf 811043) (lf 3473749))) (node (node (node (lf 188423) (lf 14227767303) (lf 188423) (lf 188423)) (lf 29140078370853) (lf 8486466157489704943750) (lf 1657384043480219696)) (node (node (lf 11879587985) (lf 105565196386356) (lf 11879587985) (lf 11879587985)) (lf 10994736881380318601250) (lf 14430134419) (lf 17249050817)) (node (lf 84022336846697872777953286) (lf 97318390276241) (lf 51133398294557) (lf 3522857)) (node (lf 6375612447) (lf 1126004372998078634) (lf 1071984270166999206) (lf 3473761))) (node (node (node (lf 10268778629) (lf 13087473688) (lf 10268778629) (lf 10268778629)) (lf 99517413499013) (lf 1925325) (lf 1859763)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 130303739125901) (lf 121510330671253) (lf 3178761)) (node (lf 48929945346057) (lf 12282405043) (lf 121510330736797) (lf 3408183)) (node (lf 14966579351) (lf 4228309039) (lf 16040960235) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 106113677893777) (lf 175926222913568) (lf 8389501005)) (node (node (lf 253969) (lf 138548935098396) (lf 253969) (lf 253969)) (lf 8486285992611741450374) (lf 14832738445) (lf 8255266875)) (node (node (lf 99516339626131) (lf 1695811) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 48934106603545) (lf 3227927)) (node (lf 50031738707987) (lf 12148162708) (lf 6376071249) (lf 3211591))) (node (node (node (lf 4630814725) (lf 12214255623) (lf 4630814725) (lf 4630814725)) (lf 15235063971) (lf 1728707) (lf 131407076245678)) (node (node (lf 5435957261) (lf 102266124582956) (lf 5435957261) (lf 5435957261)) (lf 1044931881915957412) (lf 663569) (lf 140754468831452)) (node (node (lf 7822230218758660702340) (lf 16912449615) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 26941055115281) (lf 14967087323) (lf 3522847)) (node (lf 86322065875085) (lf 104465887019158) (lf 1053968771877191842) (lf 3408215))) (node (node (node (lf 1237127) (lf 1884167) (lf 1237127) (lf 1237127)) (lf 3557105701) (lf 14564253833) (lf 974899)) (node (node (lf 1543675923) (lf 13893009460) (lf 1543675923) (lf 1543675923)) (lf 102816082649251) (lf 51132995624981) (lf 3195139)) (node (lf 118207768879251) (lf 864788446912544912) (lf 6241820701) (lf 3309867)) (node (lf 4228112407) (lf 1564735) (lf 1908841) (lf 3375461))) (node (node (node (lf 11342585993) (lf 117657945423896) (lf 11342585993) (lf 11342585993)) (lf 1368103) (lf 1925315) (lf 974903)) (node (node (lf 46732801122323) (lf 12482797626) (lf 46732801122323) (lf 46732801122323)) (lf 792728653582860428) (lf 990909030104334484) (lf 3178765)) (node (lf 10330573015638421438472) (lf 12550856883) (lf 995415378645057692) (lf 3522871)) (node (lf 35736342749213) (lf 106115691405487) (lf 16040943787) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 864779649745649808) (lf 106115624206496) (lf 139104127393965)) (node (node (lf 1187975) (lf 102265856147496) (lf 1187975) (lf 1187975)) (lf 22542605918217) (lf 663631) (lf 16846250171)) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 14564384981) (lf 3408153)) (node (lf 102814874558611) (lf 1499191) (lf 5973352481) (lf 3162443))) (node (node (node (lf 11074117765) (lf 12885426183) (lf 11074117765) (lf 11074117765)) (lf 8338730055520019054755) (lf 5704818693) (lf 7449944113)) (node (node (lf 3288604689) (lf 11543371820) (lf 3288604689) (lf 3288604689)) (lf 1044931881915941000) (lf 6107603027) (lf 7986733119)) (node (node (lf 17044108140563) (lf 138552693194836) (lf 17044108140563) (lf 17044108140563)) (lf 35737416572945) (lf 14967070875) (lf 3211559)) (node (lf 720662262378037388) (lf 1531963) (lf 7315431461) (lf 3539287))) (node (node (node (lf 22541129293829) (lf 85772107743256) (lf 22541129293829) (lf 22541129293829)) (lf 3557072901) (lf 1044949476048404616) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 138550545711156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 12544200349672429731908) (lf 3285391)) (node (lf 118209782145171) (lf 3959857203) (lf 51132995575837) (lf 3522861)) (node (lf 10805829787) (lf 4362592311) (lf 15638257833) (lf 3506533))) (node (node (node (lf 15944059559941) (lf 94568469331996) (lf 15944059559941) (lf 15944059559941)) (lf 10846892702916925472774) (lf 5436448837) (lf 2097384)) (node (node (lf 29138736029701) (lf 116560715481146) (lf 29138736029701) (lf 29138736029701)) (lf 1062946280693858444) (lf 103367511432038939215151126) (lf 3211535)) (node (lf 119307817394325) (lf 12550824083) (lf 1826911) (lf 3522875)) (node (lf 2214830105) (lf 105015911309487) (lf 893035) (lf 3252619)))) (node (node (node (node (lf 872488965) (lf 10469212167) (lf 872488965) (lf 872488965)) (lf 2617548835) (lf 140750441808032) (lf 1957999)) (node (node (lf 1302663) (lf 11274936360) (lf 1302663) (lf 1302663)) (lf 89464347790445215167578120) (lf 1712335) (lf 208915598884972)) (node (node (lf 117110136316053) (lf 16912449603) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 1777877) (lf 3522841)) (node (lf 981886983952621714) (lf 11437260579116744491030) (lf 1585318751787155488) (lf 3342667))) (node (node (node (lf 13221798021) (lf 1597575) (lf 13221798021) (lf 13221798021)) (lf 2751766563) (lf 954875284410613892) (lf 1657385143260479568)) (node (node (lf 10805715085) (lf 15436447788) (lf 10805715085) (lf 10805715085)) (lf 32438613270563) (lf 14430150867) (lf 1720442135784439870)) (node (lf 47830836387863) (lf 97318524526761) (lf 6241869909) (lf 3375401)) (node (lf 990879889489035404) (lf 11585104751532957843482) (lf 1603340847549022244) (lf 3318163))) (node (node (node (lf 9740061023700435124228) (lf 100065759117336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 99517413499043) (lf 12175328519692063703106) (lf 2056419)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 11068532857727317475340) (lf 12544200349672429617172) (lf 3449251)) (node (lf 7896026205551422750854) (lf 3691405347) (lf 139103053766869) (lf 3473717)) (node (lf 10671579287) (lf 34638576148511) (lf 7315742763) (lf 3457387))) (node (node (node (lf 9887797121270329483268) (lf 105563585773596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127004935774371) (lf 6241755205) (lf 2056315)) (node (node (lf 46731190509573) (lf 12885450816) (lf 46731190509573) (lf 46731190509573)) (lf 4228259887) (lf 119311441649815) (lf 3326223)) (node (lf 972861642219094152) (lf 1387137825643986964) (lf 6376054815) (lf 3408193)) (node (lf 35736342700049) (lf 860289795624386718) (lf 7315742765) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (lf 106113677910169) (lf 175926223028256) (lf 8389501005)) (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (lf 127005875298467) (lf 15906480325) (lf 1007723)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 999917328870719638) (lf 3178773)) (node (lf 32437539397651) (lf 169328347742228) (lf 122609909481630) (lf 3547567))) (node (node (node (lf 4630618117) (lf 11543830572) (lf 4630618117) (lf 4630618117)) (lf 87650737709102135901454371) (lf 811075) (lf 131407411994799)) (node (node (lf 927837191354318982) (lf 138549740404776) (lf 927837191354318982) (lf 927837191354318982)) (lf 128104447402149) (lf 663629) (lf 140754468946156)) (node (node (lf 6641530511650192507012) (lf 14362992726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719401) (lf 6376087579) (lf 3391773)) (node (lf 10478164982626875768844) (lf 93696104730988573316399126) (lf 15772475619) (lf 3490133))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (lf 24741763391493) (lf 15637995717) (lf 1007735)) (node (node (lf 14027202705) (lf 12080144436) (lf 14027202705) (lf 14027202705)) (lf 102816082665643) (lf 14698569875) (lf 17249042624)) (node (lf 84023517438318590189256710) (lf 106114751766673) (lf 68725718605853) (lf 3195179)) (node (lf 2080595991) (lf 1126004372998078618) (lf 1044962122311188646) (lf 3490145))) (node (node (node (lf 11342520453) (lf 10201194520) (lf 11342520453) (lf 11342520453)) (lf 774711505958748292) (lf 1794255) (lf 1728691)) (node (node (lf 29138736029715) (lf 15436529718) (lf 29138736029715) (lf 29138736029715)) (lf 97318390243469) (lf 990910679573217476) (lf 3211529)) (node (lf 10330573015638421454868) (lf 12550840499) (lf 139103053717661) (lf 3424567)) (node (lf 14966841503) (lf 4228309023) (lf 15906726115) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 141300197744817) (lf 8389500973)) (node (node (lf 385041) (lf 94569274638376) (lf 385041) (lf 385041)) (lf 8486322024707362447494) (lf 15906480269) (lf 16980599019)) (node (node (lf 117108525670547) (lf 1695939) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 5973401625) (lf 3277079)) (node (lf 10404368998033204142098) (lf 99517749035156) (lf 6376071201) (lf 3227975))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 11476983971) (lf 1859779) (lf 7449976913)) (node (node (lf 2214731785) (lf 105564659515436) (lf 2214731785) (lf 2214731785)) (lf 8560081976655523119240) (lf 114912791199888) (lf 8255299679)) (node (node (lf 7822230220957683957892) (lf 16913129596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288703017) (lf 14832853203) (lf 3391779)) (node (lf 121506572230805) (lf 100617260679318) (lf 7047241797) (lf 3424599))) (node (node (node (lf 1368199) (lf 1884295) (lf 1368199) (lf 1368199)) (lf 2751766533) (lf 15637995657) (lf 1007715)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 129205167055019) (lf 46734814781461) (lf 3227907)) (node (lf 100615985504407) (lf 864788446912512144) (lf 8389369933) (lf 3326251)) (node (lf 6375596055) (lf 35738356244535) (lf 860201) (lf 3391845))) (node (node (node (lf 11342651529) (lf 15436283928) (lf 11342651529) (lf 11342651529)) (lf 30239321546787) (lf 1925339) (lf 7986667575)) (node (node (lf 15944596496389) (lf 13087752250) (lf 15944596496389) (lf 15944596496389)) (lf 1062946280693907620) (lf 990910679573102740) (lf 3195149)) (node (lf 88520954929301) (lf 12282388643) (lf 1135028616763703452) (lf 3359035)) (node (lf 2214846489) (lf 106115691405471) (lf 15772442795) (lf 3359091)))) (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 864779649745617040) (lf 140750441922736) (lf 138554371817644)) (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (lf 26940786647049) (lf 647239) (lf 16846119099)) (node (node (lf 117108525703317) (lf 14362894422) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 119311441764505) (lf 3424537)) (node (lf 120409073885339) (lf 30239992635415) (lf 1585318752055656528) (lf 3195211))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 11953868503918561476612) (lf 7449747505)) (node (node (lf 5436088337) (lf 13892943916) (lf 5436088337) (lf 5436088337)) (lf 1400875) (lf 5704933395) (lf 7449862207)) (node (node (lf 30238247673875) (lf 15436791894) (lf 30238247673875) (lf 30238247673875)) (lf 4362477609) (lf 14698569883) (lf 3227943)) (node (lf 990879889489084564) (lf 11584834533905444192282) (lf 1603340847951921220) (lf 3359067))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 88253503491431971867082756) (lf 1044953874094915720) (lf 811059)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (lf 11068262641749675245580) (lf 12544200349672429731860) (lf 3293443)) (node (lf 118209782210711) (lf 3557187619) (lf 68725718556701) (lf 3375413)) (node (lf 10805829783) (lf 4362592303) (lf 1908905) (lf 3539301))) (node (node (node (lf 24740957921293) (lf 98966515908636) (lf 24740957921293) (lf 24740957921293)) (lf 10846928735012479320070) (lf 6241787981) (lf 2097368)) (node (node (lf 46730922074117) (lf 117660227125306) (lf 46730922074117) (lf 46730922074117)) (lf 1433647) (lf 103367511405016791359471638) (lf 3244303)) (node (lf 720660063086346376) (lf 6863008549520194945170) (lf 6376087639) (lf 3277119)) (node (lf 35736342732817) (lf 105015911309471) (lf 8389501035) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (lf 2885984291) (lf 1597507) (lf 909419)) (node (node (lf 1433735) (lf 13892911144) (lf 1433735) (lf 1433735)) (lf 10920940888539839889416) (lf 1695943) (lf 208915598884956)) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959783715651750) (lf 14564368537) (lf 3195163)) (node (lf 1286173) (lf 11437512784544503578662) (lf 1585317652275527712) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 1695751) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29140078338083) (lf 1630279) (lf 1657385143260479536)) (node (node (lf 11879456909) (lf 138550008840236) (lf 11879456909) (lf 11879456909)) (lf 58827831877675) (lf 14698586323) (lf 1720442135247568958)) (node (lf 47832447000599) (lf 106114751783085) (lf 8389369947) (lf 3408169)) (node (lf 1302559) (lf 94905178124557991190806554) (lf 1603340847951675428) (lf 3375457))) (node (node (node (lf 84122371432581) (lf 102264782405656) (lf 84122371432581) (lf 84122371432581)) (lf 99517413531813) (lf 1695949) (lf 2056403)) (node (node (lf 14161207443) (lf 12214460470) (lf 14161207443) (lf 14161207443)) (lf 11068532859376786243596) (lf 121510330785989) (lf 3482023)) (node (lf 1253401) (lf 3691405331) (lf 121510733455517) (lf 3506485)) (node (lf 12819095707) (lf 4228341815) (lf 7449960547) (lf 3285391))) (node (node (node (lf 9887797121271134789636) (lf 10469531676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 100617059377319) (lf 5167947789) (lf 1024123)) (node (node (lf 46732801187861) (lf 13087801408) (lf 46732801187861) (lf 46732801187861)) (lf 7449485359) (lf 999917878962176198) (lf 3457297)) (node (lf 972865490711134344) (lf 169328347856932) (lf 778271) (lf 3440961)) (node (lf 2214797329) (lf 1581121) (lf 68726792478765) (lf 3391869))))) (node (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (lf 88521223381137) (lf 1441187619047604256) (lf 8389500973)) (node (node (lf 918820095555379332) (lf 117658213859356) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875364007) (lf 13758931085) (lf 1007707)) (node (node (lf 99516071190675) (lf 15436611648) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 1777753) (lf 3195157)) (node (lf 50029725442067) (lf 99517816152213) (lf 6376104017) (lf 3178821))) (node (node (node (lf 2483200005) (lf 12080021511) (lf 2483200005) (lf 2483200005)) (lf 11208532131) (lf 1614019) (lf 131407344877774)) (node (node (lf 1187857) (lf 98967589650476) (lf 1187857) (lf 1187857)) (lf 128104984289445) (lf 5436448785) (lf 140754468946140)) (node (node (lf 7822122132367603810436) (lf 1884239) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362477615) (lf 8255135771) (lf 3440925)) (node (lf 88521223397525) (lf 855784546461073558) (lf 15504007331) (lf 3539285))) (node (node (node (lf 581639) (lf 14362001415) (lf 581639) (lf 581639)) (lf 3020234789) (lf 13356277897) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102815948431523) (lf 8043744303020015894674) (lf 3162371)) (node (lf 84023517546408279781031942) (lf 106114751733905) (lf 6241820749) (lf 3244331)) (node (lf 4228112411) (lf 1126004372998013082) (lf 1071984270166769830) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 13892780056) (lf 92919001391241) (lf 92919001391241)) (lf 810740302977712260) (lf 1925327) (lf 137454121795762)) (node (node (lf 46730922074131) (lf 138550679928886) (lf 46730922074131) (lf 46730922074131)) (lf 130304007577765) (lf 990910679573217428) (lf 3227913)) (node (lf 10330573011789929414664) (lf 12148170915) (lf 139103053652125) (lf 3473719)) (node (lf 8191210140627843104918) (lf 96111964126363120197550110) (lf 15906726059) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 725166411895472272) (lf 141300197744801) (lf 7315497005)) (node (node (lf 647185) (lf 98967321215016) (lf 647185) (lf 647185)) (lf 1384489) (lf 8707854109071898083468) (lf 16980599003)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 5973385241) (lf 3326231)) (node (lf 10404369013426501156891) (lf 99517749035156) (lf 6376005665) (lf 3260743))) (node (node (node (lf 13221568645) (lf 12482723847) (lf 13221568645) (lf 13221568645)) (lf 15235080355) (lf 1613893) (lf 7449976881)) (node (node (lf 3288473609) (lf 11543273516) (lf 3288473609) (lf 3288473609)) (lf 1044928033423917192) (lf 1728595) (lf 8255299647)) (node (node (lf 7822230220957885309060) (lf 117661971955796) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4362477613) (lf 14832853147) (lf 3424547)) (node (lf 88521223348365) (lf 104465886920854) (lf 7315726405) (lf 3473751))) (node (node (node (lf 1630343) (lf 16912449543) (lf 1630343) (lf 1630343)) (lf 29140078338053) (lf 1044953874766020804) (lf 1007699)) (node (node (lf 3422724115) (lf 117659824472116) (lf 3422724115) (lf 3422724115)) (lf 129205167022243) (lf 48933972254741) (lf 3252619)) (node (lf 118209782161559) (lf 1466419) (lf 6241755165) (lf 3391789)) (node (lf 6375858207) (lf 4362592315) (lf 1908967) (lf 3424613))) (node (node (node (lf 6198790635083801870468) (lf 138548666662936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 30239724216359) (lf 1053962173398220994) (lf 17248887001)) (node (node (lf 29139004497941) (lf 12482895930) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693907596) (lf 1761367) (lf 3244301)) (node (lf 119307280507029) (lf 12282388627) (lf 1135028616763637916) (lf 3391803)) (node (lf 4362346527) (lf 106115691372719) (lf 9224444023324234498218) (lf 3391859)))) (node (node (node (node (lf 873787397950718084) (lf 10200743943) (lf 873787397950718084) (lf 873787397950718084)) (lf 864779649611399312) (lf 140750441922720) (lf 130307833036972)) (node (node (lf 1433745) (lf 11274838056) (lf 1433745) (lf 1433745)) (lf 10920688686960707141640) (lf 778319) (lf 2072701)) (node (node (lf 99516071190661) (lf 1884227) (lf 99516071190661) (lf 99516071190661)) (lf 12819226791) (lf 1777879) (lf 3473689)) (node (lf 120409073868947) (lf 34638307581975) (lf 1585318752055656480) (lf 3244363))) (node (node (node (lf 11074183301) (lf 1597447) (lf 11074183301) (lf 11074183301)) (lf 24741763391523) (lf 14295867589) (lf 7315529777)) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (lf 32438747504683) (lf 6107619411) (lf 1720442135784570974)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 3288670225) (lf 9224371956933029675162) (lf 3260711)) (node (lf 990879889489084556) (lf 11585104751532957909034) (lf 1603340847951921188) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 94568200896536) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552483) (lf 1044953874766020744) (lf 679987)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 11068532859376786292772) (lf 12544182333624451366932) (lf 3326211)) (node (lf 6715326495144419672198) (lf 3557187603) (lf 68725718491165) (lf 3391797)) (node (lf 12819112095) (lf 4362592287) (lf 1925227) (lf 3359083))) (node (node (node (lf 24740957888517) (lf 100066027552796) (lf 24740957888517) (lf 24740957888517)) (lf 96218610196643) (lf 7315529805) (lf 1900760)) (node (node (lf 46732801155093) (lf 15436562490) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 103367511432038939215052822) (lf 3260687)) (node (lf 7969714099905612644488) (lf 1482805) (lf 778331) (lf 3350935)) (node (lf 2214830097) (lf 864796144299262110) (lf 7315742765) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 11274616839) (lf 2483101701) (lf 2483101701)) (lf 2886000675) (lf 565315) (lf 7449960495)) (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (lf 10920940892388331929608) (lf 1827023) (lf 1711436586065690716)) (node (node (lf 117108525670533) (lf 14227767375) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 14564368537) (lf 3244315)) (node (lf 18143888236557) (lf 11437512784544503578646) (lf 1859683) (lf 3391829))) (node (node (node (lf 1105927) (lf 1105999) (lf 1105927) (lf 1105927)) (lf 3020202019) (lf 1468216364241534982) (lf 1657385143260282928)) (node (node (lf 10805715081) (lf 100067638165556) (lf 10805715081) (lf 10805715081)) (lf 10994520702001000833058) (lf 14295916691) (lf 1720439936224313406)) (node (lf 47832446984211) (lf 106114751783081) (lf 6241869853) (lf 3424553)) (node (lf 2214846487) (lf 138001528610971) (lf 128108608413863) (lf 3408225))) (node (node (node (lf 92918464454789) (lf 105563317338136) (lf 92918464454789) (lf 92918464454789)) (lf 95119098552453) (lf 1679555) (lf 2056371)) (node (node (lf 12013756563) (lf 13893025846) (lf 12013756563) (lf 12013756563)) (lf 97318390292645) (lf 117112149942421) (lf 3514795)) (node (lf 18143619768341) (lf 3959840803) (lf 139103053766813) (lf 3522869)) (node (lf 14966579355) (lf 4228341807) (lf 7449960491) (lf 3375473))) (node (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 127005875314855) (lf 7315628109) (lf 8389615723)) (node (node (lf 46732801122309) (lf 12885549120) (lf 46732801122309) (lf 46732801122309)) (lf 3154468903) (lf 999917878962176150) (lf 3490065)) (node (lf 972865490711117960) (lf 169328347856916) (lf 6376087639) (lf 3473729)) (node (lf 4362346521) (lf 35738356162593) (lf 1024109) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167249dc32f0805 0xe7a49ec4a50a9e 0xf4449fc4f30cae 0x5a1e8c1410af6) (w 0x9741c4446b88d6 0x250e3ff87569283 0x1e5a4a2c6db0eb1 0xc22d86cd0fe6)) (q (w 0x25263ff879e928f 0x1b843c1494b8ef6 0x253e1a8837e929b 0x1d6c4a8c7e70fa1) (w 0x1b324aac5b712a7 0x1b3e00186cd8d9e 0x24436587f90de5 0x6140c189578006))) (q (q (w 0x25660d281a300ee 0x1d824adc7f50ef9 0x257e3bc895d9016 0x1ff24b0c51f0ce9) (w 0x25963bd89638ffe 0x1dea4b3c4050d3a 0x259420249698ffe 0x259e0ff896692d7)) (q (w 0xdfa4b6c051018d 0x1b7c3d2496f86a6 0x25c64a288008dbf 0xe2a4b9c24b06f9) (w 0x252c26a497581c6 0x25de128837c9297 0x1bea4bcc24306f9 0x1e4437dc0910db2)))) (q (q (q (w 0x25f6090838e92f7 0x16c37887f70dc5 0x1fb432c497f8122 0x26062aa869c8fdb) (w 0x1c4a4c1c6df0eb9 0x261e3ab89858ffe 0x1d7a4c4c4bb09f9 0x202c3bc475f8dc2)) (q (w 0x26363fa87ac9317 0xc6c314498f901e 0xea42e285c70b4a 0x1d924c8c36304fe) (w 0x264e40787658fea 0x20524cac5650d51 0x7c420549978dc2 0x266e2bc85969333))) (q (q (w 0x26760ed80db02ad 0xeaa4cfc6910ccd 0x202c40449a186c6 0x152c0fc85969347) (w 0x1dae370876a934b 0x1e0e3c189970d75 0x1ae44c5c98b1011 0xda4087838a932f)) (q (w 0x26a64d187de934f 0x14024d5c9630fc1 0x1ffc3df49ad8976 0x26be2cb87fd8ffa) (w 0x1f124d8c51f0ced 0x26ce3c087c58f8e 0x1a9a4dac9650815 0x253420549b78aca))))) (q (q (q (q (w 0xeb40f081589373 0x1fe43ca49bb8752 0x26f6048845b0de6 0x1d863b0880b0e21) (w 0xf7435d49bf82ca 0x270e28986749383 0x1ef24e2c95d0e75 0x265c20149c79346)) (q (w 0x1cde3ee8736932f 0x272646186c311a5 0x1d2639087dd0e91 0x23b64768831002d) (w 0x2923e7c7f50f9d 0x5a4e5c8451242 0xd941c449119222 0x1d163fc8744939b))) (q (q (w 0x250c3bd49cf8e12 0x25a64b487cc93a3 0x274e1b481070715 0x1c723a7c7ff0e9d) (w 0x2756384871d8ff2 0x19da4ebc4410b89 0x1b6c3e049d98a42 0x1154240843a8db7)) (q (w 0x175433b448188ae 0xe224eec52113b7 0x9641c449df86ce 0x1f363ff87cc93c3) (w 0x1d424f1c33f0149 0x279640187518fce 0x115a394c6e10e51 0x1d6a4f3c49b093a)))) (q (q (q (w 0x75c05249e98dba 0x20124f6c30d13d7 0xfbc1d749ef8f8e 0xfb405249f184fa) (w 0x109c214845493e7 0x115421b84ac93eb 0x9dc15449f788ae 0x27ee3af838093f3)) (q (w 0x27f613c836d0759 0x19da4ffc6c30ce5 0x280e2ea8a018a36 0x1a6a502c7e71005) (w 0x12024f2c2dd13ca 0x193c34e49f793ee 0x2826341869c940f 0x19f4505c60d0d35))) (q (q (w 0x283e2208500941b 0xe123c7c7dd0f1d 0x284e2058a1193a2 0xe22392c7ff0e49) (w 0x96c1c74a1584b6 0x28663618674942f 0x27442054a1b914a 0x287e18980a4943b)) (q (w 0x1022510c9830705 0x260c26b4a2393a2 0x289e1f483aa944b 0xaca514c5490b39) (w 0x1fea515c2b1044e 0x28be35d8a2d9346 0xe9a518c66109cd 0xcec05243a787e6)))))) (q (q (q (q (q (w 0xf240eb8a1e9467 0x15e435d4a1f878a 0x27ce1f589f2946b 0x139a36cc6d90f35) (w 0x45451bc5650976 0x28ee16383c89473 0xf0a51ec3630715 0x1e5422d4a3f87e6)) (q (w 0x290622085048f2b 0xf1251fc2c5147d 0x294521c19107ea 0x194434e4a45947e) (w 0x19ac1ee839e948f 0x1e863fa87a09493 0xc3c1584a4b9002 0x254c1be4a4d8632))) (q (q (w 0x254e32686510b72 0x293e32586510d75 0x1af2528c689076d 0x13ca35ec6bf0c8a) (w 0x14cc2c146bf8962 0x2b420441df83be 0x25410b4533815e 0x19842e242118422)) (q (w 0xf0a10bc441141e 0x178c314831b062a 0x294e3fa8800862b 0xd4c1c189710d35) (w 0x295e33e869a94ab 0x190a52cc5d30885 0x1b2a52dc3390956 0xd4c1be4a5d8ff2)))) (q (q (q (w 0x1b243c9845a94bf 0x1e4e21b84e48d93 0x199a530c11909d1 0x202c3aa45e98bd2) (w 0xf4c20148099012 0x1b1c3fb870494c7 0x292081c0030206 0x1f743ba47058186)) (q (w 0x14bc0cc47758dee 0xfa41e2452f81ae 0x202c3d44a6586d6 0x299e07b83848f53) (w 0x26d60ff89b50d35 0xf0434a81db0331 0x192c4cb4a698786 0x193434d49978ca2))) (q (q (w 0x1141d04a6b8b6e 0x28bc34d4a6d8086 0x28be34183dd0cd6 0xeb210bc5cf042d) (w 0xd4c4bc4a6f829e 0x29ce16482f094e3 0x29d634f864d0b6d 0x100453bc95b0e29)) (q (w 0xf2c53dc16514f3 0x29f61d683a90262 0x66a38cc7c70e31 0x1b4c3cc419b83b6) (w 0x91415046d388b6 0x1e6613c83a8848b 0xeaa53fc0f709ad 0x1b0c3554a81829e))))) (q (q (q (q (w 0x2a160fc840a9507 0x102a543c5190ce9 0xcbc2054a89866a 0x2a3629086749517) (w 0x135a547c5170ce9 0x19da548c5b90ca6 0x36c0cd4a938a32 0x143c0ff81648337)) (q (w 0x2a5e2c48164952b 0x1e7a54cc14f0a01 0x1f9c38b4a9b930a 0x101254ec16b0e82) (w 0x1e5c22d4a9f83e2 0x256e4ad873e8f2f 0x1672550c2a10812 0x1fd439f49b39366))) (q (q (w 0x2a8e4ad82a08e7f 0x2a961d680d50715 0x26ea553c0e309a9 0x9fc1d44aa9844e) (w 0x152c4a5840a9557 0x1b743a0494b866a 0x2ab62e786708dbb 0xe2a557c1210715)) (q (w 0x1bcc0484ab18236 0x1b86370871a8de7 0x1a6a38ac7f50e29 0x28143e8471b8bfe) (w 0x1672502c6990fa3 0xcf40524ab383e6 0x6441e04ab5868a 0x19b41cf43ed87da)))) (q (q (q (w 0x26ac3214ab7827a 0x9ac14f4ab98d36 0x1d064f487409577 0xe044f4c65709a9) (w 0x1d5e3ab879f157b 0x92c3cfc3510701 0x4e409a8956957f 0x2b0e1a8837c9583)) (q (w 0x2aea562c64f09a9 0x115c2e38ac780a2 0x10044af8ab688af 0x1352200c3cd06b2) (w 0x1f442db4ac98a92 0x194432a869f1597 0x12ac0578642959b 0x2b463e0859c959f))) (q (q (w 0x1a72569c69314c9 0x27aa56acac91496 0x27ae1d683ab062e 0xe8256bc56509cd) (w 0x17c43544ad986a2 0x5ac4c3837e95b7 0x5ac4c2875695bb 0x1d5e28780f70a92)) (q (w 0x261612585cd0541 0x2b7256fc6c50ce9 0x1012570c50f01ee 0x1e6c22d4ae392be) (w 0x2b962a8869c8f37 0x260c26a4ae78d06 0x160a575c37f15d3 0x2bb628085030982))))))) (q (q (q (q (q (q (w 0x1b6e2cb86db0f59 0x1eb609e81f309e6 0x14842ea806d08b1 0x1b9e3f986e695df) (w 0xa3c4c7f30f11 0x6ea363c7f70d8e 0x1aea578c07f040e 0x200434c4af38cfa)) (q (w 0x12dc2ba84f095eb 0x2be603582b095ef 0xbaa57dc2c70465 0x13fa57ec257058e) (w 0x1a7257fc1310ae6 0x2923acc75914a6 0x4c427f4a539062 0x2c0e3ac837e9603))) (q (q (w 0x15b62b884610ad9 0x13522b8c4b109e9 0x193c2694b058c92 0x1e944f786a0960f) (w 0x27be32385b68f4b 0x171a584c34713c5 0x113a585c04d009e 0xfbc0524b0d885e)) (q (w 0x19f43ac4b0f87e2 0x128424e85c68eb3 0x2c4e25884d49623 0x16e258ac14b09fd) (w 0xbc2266c653099a 0xa6258bc08304be 0x13f23a0c3810e82 0x109c21d4b198882)))) (q (q (q (w 0x2c6e2bc88f48877 0xf061e3865f0781 0x2421e3c7dd0ded 0x1b243c346f78eea) (w 0x2c7622085028eeb 0x1a7258fc26b0739 0x3f45814b218cfa 0x2c8e0cc83c49607)) (q (w 0xf0a592c24b10a9 0xdac593c6930592 0x294e4788a529653 0x122e244848b05dd) (w 0x4b2595c9e906fd 0x5541d54b2d8012 0x63400082c0965f 0x2cc62b984fc8003))) (q (q (w 0xb0422d86d90e99 0xc366871e88b7 0x1a4c1e146cd831a 0x1c7e16383c28db3) (w 0x1fb23a6c0eb12ad 0xd0c05247ed9016 0x27b606189ec9667 0x1d543b6c80b0ed9)) (q (w 0x1dce3c28772966b 0xa59bc0e30369 0x1bdc1f346cb8d96 0x18f40e7833707cf) (w 0x1ae431e83250d6e 0x1bde2aa8b02839f 0x29760018a5d0e11 0xf1c0484b03828a))))) (q (q (q (q (w 0x12c409e84f2878f 0x2cee22085c09673 0x249259ecac50d39 0x12c4ce4b3f8a0a) (w 0x77e24f81de933b 0x110a297c1ad0a5d 0x127c2c244438852 0x16ae21685aa8b0b)) (q (w 0x18a2315c4a10c55 0x128431346298942 0x131e21584c68c4f 0xa222c1c49f0b05) (w 0x1341454289809a 0xa36026828c8517 0x56a0abc04b02ad 0x12c0ac415b8096))) (q (q (w 0x12b624d84ac82b3 0x2852037c04900dd 0x10c0a24b4186ce 0x51e0218146828b) (w 0x16221fc047087d 0x10402d40598082 0x10d620f843480b7 0x50a139c04504e5)) (q (w 0x11413a41438086 0x29261ac8a4884eb 0x28fa50bc367142d 0x10a452c4a3f86d6) (w 0x29ce3088a7294b3 0xeaa10bc517042d 0x142c59c4b4386d6 0x25fe020897e9673)))) (q (q (q (w 0xc52240c9f50901 0x19b41e843158942 0x29161b58a4487a3 0x27da560c0431581) (w 0x178c31449f593ea 0x1b5e36b800293ef 0xa368c6d10005 0x1bd404840038daa)) (q (w 0x1bc637880908dab 0x2e2048c6f90121 0x1bf405c46f58dfe 0x1be638080d28173) (w 0x742069c70301a5 0x1cb411241d18e56 0x89639782248dfb 0x14a237fc7b70a51))) (q (q (w 0x1f642f045298f6a 0x1c0e3ed85e08e03 0x19622f0c7d70bc1 0x1fc432c472b8fde) (w 0x14a640585288cb3 0x1f922f0c80b0bc1 0x1f9c05c472d8fce 0x1c0e3f387028173)) (q (w 0x1bd2397c7c70f61 0x1f1c06946f58f8e 0x1bfe3e386fe81a7 0x1be23b7c7ff0edd) (w 0x1ffc37e46f98ffe 0x1c063ff87008dfb 0x892395c7ff0e55 0x1e143a942258fea)))))) (q (q (q (q (q (w 0x1d0e3c287428ea7 0x1bc20e8c78503a1 0x1fe437646f18fee 0x1c1e3fc87068ddb) (w 0x1e52365c7f90d95 0x1fcc3c647858ff2 0x1c2e3f9870a8f1b 0x1b4239ac7f30e69)) (q (w 0x1eec00146d18fba 0x2463dd80908007 0x1c3a374c7770dd1 0x1ddc391470f8eee) (w 0x1b5e3bb86d68e47 0x5a216c42d002d 0x117c00b4427884e 0x10ae215801688bf))) (q (q (w 0x5a20ec41d002d 0x11a400b44298852 0x1dde41b801688d3 0x5a3cac90d002d) (w 0x226400b47b19162 0x1ede43f80168f6b 0x5a3ddc919002d 0x231c00b47c7922a)) (q (w 0x1f6647e80168faf 0x5a3edc8db002d 0x247400b47dd90c6 0x4e009846e802f) (w 0x11ba005c00b08dd 0x20ec2374015802a 0x1254210843e88df 0x1e564208794887f)))) (q (q (q (w 0x27da221c49d0885 0x20e420e47e58636 0x10a60278428883b 0x11ba3bbc03f0eed) (w 0x127452c446f9082 0x1ec641287b08fcf 0x1eda3dac8210f69 0x21343dd47b7903a)) (q (w 0x1f1e42487c68f77 0x1f5a3f7c8451221 0x20d43ec47d79052 0x1f6e41687da8fb3) (w 0x5a3eec8190fb9 0x19b459c401790a2 0x1fce3418a548fe3 0xb243fac0130fb1))) (q (q (w 0xb240058901058e 0xd404347f79202 0x13ae21384ea8ff3 0x11a23ffc0130fdd) (w 0xdcc1e44197832e 0x20861a8839c9017 0xf2241ac351073d 0x6441e0483786e2)) (q (w 0xd1441dc9f3014a 0x17c0634841867a 0x6441fa83c0818f 0xd541ab86ce908b) (w 0xdcc1b8846890c7 0x226634a853690ff 0x20d41bf89430ec5 0x2c9c00948b186a2))))) (q (q (q (q (w 0x1b6400a48c786e6 0xd0420948db858e 0x19c1a182a891fb 0xea40a683f3014a) (w 0xdac12b8279075a 0xc9c2fa89bc8553 0x244632e84e6921b 0x255a48ac07f05d5)) (q (w 0xeda48cc89b112e 0xadc48ec39d0c8a 0xe724fbc35904de 0xd9c1c54a558cd6) (w 0xe2252cc1270fde 0x2964008836904ca 0x2c9e135821694b3 0x29241ce8b398262))) (q (q (w 0x145c4974b458cd6 0xfec04a8348968f 0xfee20b841b061a 0x29644664b498d86) (w 0x1bf632386fc94b3 0x1e6a53bca7702d5 0x193c34584d50aa6 0xadc1da83b70a4e)) (q (w 0x3c41ac86d71582 0x107c56043b5826a 0x152c2ce84db0926 0x191c112452781e2) (w 0x9b411b82bb073a 0x25741ac89f70a4e 0x1dec4a487790eda 0x1540b287810f8a)))) (q (q (q (w 0x1df438a816b00ae 0x7c407883290816 0xe74324894a844b 0xb5a345c1f101e2) (w 0x1e5c12382b90bf6 0x195c26a85530a86 0x2b04367826f0d16 0x23ac09a832901e2)) (q (w 0x9b4345454391de 0x2574112854306b6 0x1dec4a4874f0ef2 0x5ac02b80550082) (w 0x102c3be871502ca 0xf4c07881f10652 0x173c22084808a87 0x5ac45c88bb00a2))) (q (q (w 0x1df44ae8715156e 0xd641e68a9f0ef2 0x3c40f885431156 0x12ac2ef89bc8aa7) (w 0x29442be85770d72 0x16742cb866b0d12 0x27dc2a581f9127a 0x25743b689a30f8a)) (q (w 0xf3420187790f02 0x205c432832906b2 0x154c42b885d10c2 0x1a2e2a581a48aa7) (w 0x1dc345494b80ea 0xaec138891c8d17 0x252c34583b512fe 0x1c540b2816b0272)))))))) (q (q (q (q (q (q (q (w 0x25743b687251292 0x7c43bc877b0efa 0xd641e68a9f01e2 0x226c40f889710aa) (w 0x9c62a9888d1126 0x2adc4438b451111 0xf34201877912ba 0x214c438832906b2)) (q (w 0x9c6138887310f2 0x154e2e582470541 0x21b42848b4510d5 0xf34201877912ba) (w 0xca4287885d06b2 0x1a2c28788568d17 0x1a2c28788548d17 0x864365427184e2))) (q (q (w 0x51c261842b0e12 0x15cc2be80d109fe 0x238c2a585970346 0x2476098882b11b2) (w 0x15448e854b1335 0x1c94078816502d6 0x1f143be87150ef6 0xca40f8840b0f02)) (q (w 0x224442d88770a1e 0x9c652c82711152 0x10c29383d90769 0x136c20f859d0926) (w 0x1f8a1dac0f10a96 0x1c5456845278e7e 0x23a450c88f8923b 0x59c3b08a489297)))) (q (q (q (w 0xe74593890695a3 0x5ac098871112ba 0xf74335835915a2 0x2d2e1368ac0964f) (w 0x25743b6839d13ee 0x2d3602b805506b2 0x167421784a308b1 0x2d3e3ce87bd09b6)) (q (w 0x2d3c4ae8b4d1491 0x2d461ee866b00a2 0x2b44593813d1209 0x2c9e2e7890695a3) (w 0x152c0f98ad116a2 0x23ec47f887b01e2 0x154c33b4b538d86 0x154e0b587170dba))) (q (q (w 0x2d445aac5cf1271 0x152c0f9832d0aa6 0x222c48d892b01e2 0x154e4a5867516a6) (w 0x25624a5c2b712ad 0x2d460d2826d00ea 0x1db4392839d13ee 0xd64388871312ba)) (q (w 0x21bc50c885e96a7 0x22f450c88ac96af 0x286e50d889496b3 0x235a2a9c50f0aa5) (w 0x286c2a988e71432 0x29641388b5716b2 0xaec29286cc84e3 0x1a2452883b90d76))))) (q (q (q (q (w 0x1bf22a9c3590cd6 0x2d3413682370576 0x248c1ac83cd076a 0x15c09e88f51226) (w 0x1f140b5816500aa 0x1e043b689490e2a 0x102c3bc877b0efa 0xed619480f103e2)) (q (w 0x21e444381ff0801 0xca42838517076a 0x10061fd8904876b 0x23e237ec3d913ed) (w 0x21ea50dc8e91692 0x15e43d64b4d87f6 0x12c4336854b0f5b 0x141c5a685170802))) (q (q (w 0xf645a883a08803 0x1c4c5a9895d0e4a 0x19b409e81650e22 0x145c49b854b03e6) (w 0x213c48d892b01e2 0x286c1ac85071116 0x241425887ac87b3 0x152c28b866b0f5b)) (q (w 0xf6420086c310f6 0x9bc5a543d98a0e 0x29641da83d88803 0x256407d86ce876b) (w 0x4fc13684ab0daa 0x19b42ce839f073a 0x21ac2a581f907a2 0x205c43085070a2e)))) (q (q (q (w 0x1dec39287a910ca 0x1db44fb87810f8a 0xca4201877912ba 0x217a1ecc3cd06b2) (w 0x217442983d91692 0x9c452c83b510de 0xf662a58b12876b 0x1dec4a4851711c6)) (q (w 0x141c19481f10816 0x2d2446b4b4b81e2 0x239c42d88771696 0xed61388a59076a) (w 0x22e438a813d1529 0xf3454f85170efa 0x2d2e43980f11156 0x22a45a58b491159))) (q (q (w 0x29641da88bd10ae 0x145c45043b584e2 0x1de44ae8ab71697 0x21541ac83cd153e) (w 0x2d345a48894969b 0x224c4488871114a 0x1ffa138c271076a 0x1a3c30983b5802a)) (q (w 0x1ffe35386ab0d1a 0x2adc4978b451261 0xf3454f877912ba 0x23cc434888506b2) (w 0x1004582839c968b 0x167426d8493083e 0x59402a80570a96 0x143c582c0f102d6)))))) (q (q (q (q (q (w 0x1e043e2877b1292 0x1c541ac877912ba 0x7c41e68a9f0efa 0x10bc25784d696a3) (w 0x1440988455141e 0x2d4e220816b02ca 0x4c3db4b578a1e 0x2ce44444b59802a)) (q (w 0x2adc524839d110e 0xcd4204877912ba 0x2d6e5a881ff0cd6 0x23b25aec359079a) (w 0x1a3c30980150026 0x23b635386ab0d1a 0x2c6c5afc44108a1 0x23dc21780510946))) (q (q (w 0x136c0b5859d0b2e 0x1e044a487150f8a 0xcd4204877b0efa 0x7c4287854b07a6) (w 0x2d765ae887901e2 0x184c00a80130fb9 0x1a9c355868d0d1e 0x15e44e7814496c3)) (q (w 0x6140c185df0582 0x1ae435d826f04da 0x29241ce83b9076e 0x1de44ae876d1346) (w 0x19ac344833514c6 0x21744298359079a 0x273e5a282d316ba 0x177c136818908b5)))) (q (q (q (w 0xe741dc86b90602 0x24f4335868914a2 0x25743b689a30f8a 0x7c454f87790f02) (w 0x247c4428359079a 0x116e16988f3121e 0x252438a87c51609 0x1dec3be878112ba)) (q (w 0xd640f88a9f0ef2 0x145c4434b45879a 0x10243bc895d156e 0xf345a281ff066a) (w 0x2c6a5aec50706b2 0x1f142cb8b638a2e 0xf4c19a84090f02 0x2d7443c81f10a96))) (q (q (w 0x116e283845b0a0e 0x60c055802512ad 0x136c2ce826f04da 0x38c1ce83b9034a) (w 0x1db439289490f8a 0x1dec3c0838b12ba 0x298c06483690ef2 0x7e43358689066a)) (q (w 0xf345a087dd0a96 0x205c432885306b2 0x217442c886910c2 0x116e4e7850708b6) (w 0xd6452484010739 0x1eb24e7c3dd0cd6 0x19ac2a585070a2e 0x143c11247ad8d86))))) (q (q (q (q (w 0x20c440e8819079a 0xe4c52c8271104a 0x9c61948402844b 0x100c1dc876f0ef5) (w 0xcd4204481d8652 0x12ac05c482583fe 0x1c841e3805703f6 0x14940db818d00e2)) (q (w 0x674194881d0302 0x22ea52cc4990d12 0x9bc52c88b9042e 0x4c409a813904d6) (w 0x29b41ce86b90d76 0x2adc33586891492 0x25744d183cd06b2 0xf3441287790efe))) (q (q (w 0xe7c59c88f496bb 0x13f25b2cab7073a 0x2da62e08b678cc2 0x2c6c30d8b6b8882) (w 0x194452786b90ae6 0x268c47b85cf16ca 0xf4c204877912ba 0x22ac19481ff0cd6)) (q (w 0x27540a24b6d96ba 0x2dbe2bb80d1031a 0x1aec40e81cd0af2 0x268c33586891492) (w 0x100c5b8c77912ba 0x21741948359079a 0xe225b9c19d10ae 0x2db45b94b75846a)))) (q (q (q (w 0x25743bc882496db 0x4d409c8a5896e7 0x292453686b90d76 0x27dc1ac866b0d12) (w 0x2dc413849f7879a 0xd641e68b5d10ae 0x2c6c5274a59833a 0x268c47b851716ca)) (q (w 0x19ac204877912ba 0x21741e9832903fe 0x8945b68a591156 0x296643e8552844b) (w 0x24c25aec4a30c85 0x29645a8892f042e 0x4c409a813904d6 0x19ac5248a6d073a))) (q (q (w 0x257455b89a30eda 0xf341ac88250ef2 0x22dc3458b4494b3 0x251a52cca5910e6) (w 0x294449e826d057a 0x1f140c28189073a 0x1e0440e895d0eda 0x7e433586890ef2)) (q (w 0x219442982710d16 0x215c4348861102e 0x641ac83cd14b2 0x1a2c2a1481d844a) (w 0x21e445588f310ba 0x27dc3bf468b903a 0x1de44d1876d12ba 0xe4240ec3cd04e2))))))) (q (q (q (q (q (q (w 0x27de08e81bb0066 0x216240ec81d114e 0x230240ec81d13ee 0x894345881d13ee) (w 0x1a3c309800a844b 0x1a2e35386ab0d1a 0x2076001874b0581 0x4d4046826d0bbe)) (q (w 0x273c1ce8a510d72 0x25743b689a31492 0x2a7c33586890ef2 0x210c487891f110a) (w 0x645ad83cd06b2 0xf341ac82d308b6 0x15e4581408d844a 0x1aec0e680d104da))) (q (q (w 0x268c524839d0772 0x298c3bc895d0eda 0x643358689066a 0x234430881708b6) (w 0x2361128359079a 0x1c543e289e91609 0x1df43c0895d1292 0xcd420487790ef6)) (q (w 0x3c42a5850f07a6 0x21e4479885d03e2 0x7fc204408d811a 0x21e64ae877908b7) (w 0x17242c1809f0c51 0x1f1c3dd826b0a0a 0x292455b839d0262 0x21e4214866b06b2)))) (q (q (q (w 0xf340098015066a 0x2adc0988b3e90f3 0x10243bc895d1492 0x127c24e833503fe) (w 0x21e24f4c3cd06b2 0x1a3c30989e90d16 0x1aac32d865d0d1a 0x5421548798d4e)) (q (w 0x13fc02784c10986 0x12944de49e98a06 0x17343218a5b13ef 0xcd430e89e91226) (w 0x12642f886110c26 0x29662e785c293d3 0x196c32e84ff126a 0x15cc2bb89e90d52))) (q (q (w 0x1cb435c86bb0c36 0x20943bc877f1346 0x4c409c826b04de 0x1a24524839d14da) (w 0xf341ac8ab70cd6 0x33409a816493d3 0xf345b94b3f831a 0x2d460988a48968b)) (q (w 0x249424f849d0a06 0xd645a28ab713d2 0x42c1c549e9879a 0x2d125adc369168b) (w 0x2d042e187c70cc6 0x186c28b88cf126a 0x9ac3bc89a30d72 0x2adc3358689073a))))) (q (q (q (q (w 0xf3419a840906b2 0x10243bc895d03fe 0x27a433781ff066a 0x15c0b549e9879a) (w 0x1df44ae8715139e 0x143c19a84090ef2 0x231446488cd03fe 0x20c0dd80e3023a)) (q (w 0xf3443c89e90032 0x27a63458b6090f3 0x1f725a2c43f09e1 0x6ea5b0cb4116b6) (w 0x2d845b6c083023a 0x2daa43cc87910b2 0x15cc58d861b0a2e 0x173c3288a4f0d72))) (q (q (w 0x25744d188f716ca 0xf4c19a84090ef2 0x23b25b0c1ff0cd6 0x2d8442e48ed8d16) (w 0x894046887916c3 0x8961b38016811b 0x37e0da838b01be 0x37c0858b41002d)) (q (w 0x145c5ab487996da 0x2adc49b89390b9e 0x1df44ae89490e2a 0x3c454f87790ef6) (w 0x21bc43c888b03e2 0x21e649983cd06b2 0x19c62e785170ce1 0x2adc49b8b579272)))) (q (q (q (w 0x154c04589ce96cb 0x173c5a980e701ea 0x24ac48d884f1266 0xd6455b8939126e) (w 0x1db449981ff0a1e 0x1c543bd89491346 0x9c43bc895d0efa 0x145c0ce886f079a)) (q (w 0x1de44ae8ab7126e 0x21bc1e6835904e2 0x222c28785428aa7 0x234c43c88bd0aa6) (w 0x234499886f11f2 0xdfc0c08b36811b 0x1dec3b689430772 0x1a2419a8a630ef2))) (q (q (w 0x100a2a1c3cd06a2 0x250c3bd8553866a 0x214c07e837f10f3 0xf341a888690a86) (w 0x2cde0ff84048a87 0x2d4e1bf89430ef6 0x14940c687490581 0x4e4137826d0bbe)) (q (w 0xee435d86b9026a 0x268c524882114a2 0x1a243bc895d0eda 0xd440ce88250cd6) (w 0x1d262a182d3079a 0xdfa43cc3cd10f1 0x3bc1bf4b6b81ee 0x1d2443c8b6b110a)))))) (q (q (q (q (q (w 0x25e22a1c3510a86 0x9c43a4c77b1286 0x22da5b8c85716db 0x2dc443c8b6b12f2) (w 0x150e1a883cd0a86 0x2d8243cc8f111d9 0x27a2046c08d0a86 0x4c095454390ce)) (q (w 0x6d40db8031091a 0x1a3434783b90302 0x23b635586a70cf6 0x217c36185431691) (w 0x264c35c45438726 0x19ac1378621073a 0x12ac2a3859c93d3 0x15dc30e83c70da6))) (q (q (w 0x203c35d86b90afa 0x2d863b487650f8a 0xe744828b39120d 0x2dce55b8a4916e3) (w 0x273c4ae8b27169d 0x2b44028805500ae 0x1eb607887ad0a96 0x1ae429285df0001)) (q (w 0x203c1dc8a510d76 0x1a243b187650ede 0x1c843a58b730003 0x7b40fe83c70122) (w 0x19ac47f883303e6 0x2b461ac868913d2 0x1aec0e48525167d 0x1c6440787210772)))) (q (q (q (w 0x1da43b28b610ede 0x19ac28783590ec6 0x23ec4198b730d12 0x1a244f4866b11fe) (w 0x143c56887ad06b2 0x1eb636188fb11fe 0x240434580150fe9 0x1a3c35586130c22)) (q (w 0xb9c1c447f58d4e 0x1a9c32f87f50836 0x1eb448147f58d56 0x1eb616987f50d86) (w 0x2b4600a80130fad 0x1a2c30886130d1e 0x27244658a830d4e 0xf743d64b3f9186))) (q (q (w 0x173c5b447ad967e 0x241448385170882 0x1ae42b985790c36 0x2dcc3b2880f0d76) (w 0x1b0c3358689167f 0x2c3ec4b4f86b2 0x2cfa5b0c0150026 0x2cfe344866b06b2)) (q (w 0x54009800b0fad 0x2cfc1c98b4896d3 0x13523d6c3dd0f5a 0x145c4824b3f896a) (w 0x2dac3aa895d156e 0x2d3c1ac89030cea 0x15c19b82a096e7 0x16f420f8433139e))))) (q (q (q (q (w 0x254435d84970b9a 0x1d6c4ae89a30dba 0x17c412583810eaa 0x1a2433583591506) (w 0x7cc5824b7781ee 0x1a2c3ff4b058a1e 0x3bc44247ff9242 0x250c3b7837b11da)) (q (w 0x24c21bdc92106ee 0x2924410892f1672 0x90c1bd8763156e 0x19ac5bb87ff116e) (w 0x1d416e437b86b2 0xdec5b940758656 0x15414e432b969e 0x1eb41ee832a86f7))) (q (q (w 0x2b02195c08d0a86 0x150e0b5816500ae 0x18742be84ab1379 0x1d942bb880f0d72) (w 0x2c1449e85970b3a 0x19ac388879d0f7a 0x152c0f989e90a1e 0x15c0fe816a8f5b)) (q (w 0x15dc2be89bc960b 0xb040c683bc969f 0x2441e3874b0e42 0x2dce30d8a588583) (w 0x21e450d4b778c7a 0xe4c19588e90d86 0x1c84000432b811a 0x15f404883c70e96)))) (q (q (q (w 0x1eb44078b050d76 0x1da44ae87650e32 0x1a244f4850f0cd6 0x24e2000c35907ba) (w 0x29241ce89371672 0x213c0008091956e 0x19ac1ac892b1236 0x145c33b474b87ba)) (q (w 0x129432185cb1437 0x187449b8b4f0c12 0x2c1435d86b90af2 0x1d943968719101e) (w 0x246c42787670ed2 0x1d2c048832d1256 0x1a244f4850f0cd6 0x6ea3a5c35907ba))) (q (q (w 0xe4444580df0066 0x1d2c06fc0e301e2 0x162459f474b9392 0x15dc30e85430582) (w 0x1ae411c82490afa 0x203c1c08b050d76 0x1dbc4a487190f5a 0x1da44ae87651286)) (q (w 0x27a4287866b0ec6 0x3dc1ac83dd0d12 0x19ac1ac80908583 0x250c538409187ba) (w 0x213c04887630582 0x2463a5892b1236 0x246c427800116c9 0x61ee83591256))))))))) (q (q (q (q (q (q (q (q (w 0xe4c00082d307f5 0x234c06f88f91212 0x1fc454b84d48003 0xb06125838081bf) (w 0x1ea438c86df01bd 0x12c428787550eba 0x24dc16080df827a 0x24cc07b835916ae)) (q (w 0x10fa1fdc8f910de 0x23a5c6d50f1a 0x21bc47c809107f6 0x6046832b1266) (w 0x145c046c5cf0ced 0xcae3348a348123 0x21b21fdc61d0f09 0x3441dc47ad8122))) (q (q (w 0x188436a4a3586c2 0x1c343c7843e94e3 0xf3c3448a350286 0xeb418b83f7037a) (w 0x1afc27881310756 0x205440987730e5e 0x19a428485790d76 0xf3c3d6886b0962)) (q (w 0x2174361885f0d12 0x21b20a1c85b06c6 0x2aa23c7c6730b9e 0xe2401b82650022) (w 0x50c3c74a358716 0x2c9452f414390b2 0xcd4201877b1286 0x2a5e361885f079e)))) (q (q (q (w 0x80411c82490e99 0x14ec2a3879a9553 0x1adc4c784f096af 0x50c54b878e96cb) (w 0x128c22b414390ba 0x115e31e86430c36 0x17042e283190c51 0x1aa432d868d152f)) (q (w 0x11042e684570be2 0x238a22bc5cf0a2e 0x1cb447284570656 0x1df43bf89a30e7e) (w 0x1a241e784090ef2 0xe2222bc33503fe 0x25d454a4b7986c6 0xa6413583ad0262))) (q (q (w 0x100c3be87150e7e 0x2dee4688363066a 0xa6436e877f0815 0xea413581ff16fb) (w 0xd8c19a8b7b0796 0x2de25bdc5cb11a2 0x19dc5bd8b7f846a 0x2dee04888d10a2e)) (q (w 0x19a42bc87830805 0x2e064678689079e 0x9ac5c1caa51375 0xd8c42485cd0532) (w 0x2e1e344832a970b 0x1df44d1873f170a 0xcd45c084030ef2 0x7fc2e68b7c970b))))) (q (q (q (q (w 0x2e141e583a904d6 0xcd45bd8b8106c6 0xcd45bd8b8116fe 0x2df618b828a96f7) (w 0x115e0a18b7b08ad 0x143c078854b09a9 0x2e0608587d896f7 0x6dc5bc838b0066)) (q (w 0xa140ee8b7b10f6 0xeac1d6831707ee 0x252439786bf0262 0x143c361880d1026) (w 0x15e433484b106c6 0xdc06a87d8970b 0xea41428b790716 0x2e1419583cb1342))) (q (q (w 0xd8c3618091120a 0x5542c184fc970b 0x1a245c2890682ab 0x50c22b88d71392) (w 0xa2a22bc6c30002 0xeb418b8b85844e 0x2e2e04888f69713 0x13cc5c6c7a90e21)) (q (w 0x2e3e258850f152a 0x9ac204895b0531 0x4c41d583ad0796 0xe2c11a80e3171e) (w 0x256e0ff836316f2 0x256a5c8c94916f5 0x2c6c33483350b9a 0x23a44608b8b11ea)))) (q (q (q (w 0x40a1845711aa 0x4c3ed44578d86 0x256e46f80150016 0x2e1a338c67111c9) (w 0x22a413887791346 0x1a3c4ad83cf0c26 0x238c35586a70d1a 0x184c56846718ce2)) (q (w 0x1a3c34686ab0d16 0x2092345c8cb0d4e 0x3540ac4825879e 0xea41d681e115a3) (w 0x1cfc14c826b1727 0x8d42e588250efa 0xcd45bc86730716 0xcaa412c6a70cbe))) (q (q (w 0x229c13887791346 0xf3c41288cf0d16 0x24d2345c6a70cf6 0x16da412c5cf0656) (w 0x232c5b44b95848e 0x2e5e0ff840a96d3 0x2e6634483cf0655 0x1a2a5cdc6010c85)) (q (w 0x19c60a18671151e 0xd8c41888791469 0x19c446a88c1151e 0x1a2e3fa8b488ce3) (w 0x6da418c8bf11ae 0x89c09383ad0336 0x185c132848d0022 0xe2c346868f006e)))))) (q (q (q (q (q (w 0xd8c35586a716f2 0x19c4418819b8fea 0x1fd62e788d08ce3 0x433888318ce6) (w 0x1dec5cb445788ae 0x2612338c96f1286 0x85c47b4a35953a 0x9ac38c8a950262)) (q (w 0x17341c087410eba 0x2a7607b83350496 0x2d261ea83d70da9 0x1aec54a857d028d) (w 0x1de43be89a30e2a 0x1b443868b490812 0x19441aa835710c6 0x15402b8a9d0c96))) (q (q (w 0x20bc19a80f7146a 0x143c0ff88ef11d6 0x90c5094a9d89de 0x2e7e2e788f6973b) (w 0xe043aa87a91689 0x1af25a2c78d10c6 0x102431087791346 0x15c5a28b490daa)) (q (w 0xcd41258a3500aa 0x12c409d866903fe 0x2c6c47a8669171e 0x23ac477850f153a) (w 0x3dc19a8671105e 0x10f430d85c08ce3 0x2a762208906946b 0x26f25a2c51708aa)))) (q (q (q (w 0xf7c1f085a10a76 0x19a45c387ed09aa 0x10c45a289050962 0x26145488051085e) (w 0x1b7c36e8951160a 0x1d743ad89a30e32 0x92c2e683810eaa 0x23fc47d883301ee)) (q (w 0xd4c344850f0d86 0x255a5a2c6c3164e 0x1fb41f081370b46 0x19a42bc8b8709e6) (w 0x10cc50d89050962 0x268c36f89511522 0x1d543ae875b0f52 0x3dc12585cd0702))) (q (q (w 0x143c47f88fb1066 0xcdc19283530d12 0x1402548c6c3168a 0x2c9c548415582aa) (w 0x19c6361867111d2 0x284a548c9d10809 0xcd407b81ff0496 0x10c0208166968b)) (q (w 0x2d660058b589743 0x2a425d1c4b116f5 0x24a2548c96f079e 0x24045b04ba58b92) (w 0x2e9e09883b096c3 0x105c28b83cb1049 0x2096353867b0cea 0x2c9a5d1cba31269))))) (q (q (q (q (w 0x1d5433989a3104a 0x19c45a2824b070a 0x2ad20a1c14301ee 0x19c620d841707e2) (w 0x29fa412c1ed02c9 0x1d7c36f83810cae 0x2d162dc87d50fa6 0x50e000814308ad)) (q (w 0x115e49780911261 0x10243bc89a31732 0x240c0ff83cf066a 0x1dd421a4ba98d86) (w 0x2eae048892e8eeb 0xed25d6c4ab0b35 0x27441be43b58016 0x19cc2e78930975f))) (q (q (w 0x50c47988691752 0x2ea64d4863c8287 0x2ec604f80950699 0xa642cf826b0b85) (w 0xf8435d4bb38b6e 0x18742f9863c976b 0x19042c786bc976f 0x12cc29d84d49773)) (q (w 0x17cc2d085b69777 0x2efe31a86bc977b 0x7fc5484bc18b36 0x151c2ee89bc9787) (w 0x196435b83e107be 0x19a45c3857909aa 0x17765dd86890962 0x196628b808d1271)))) (q (q (q (w 0x2c142ee8bc5926e 0x1d7c4d187190dbe 0x92c1c087550eba 0x3dc495891b109e) (w 0x21bc499850f06a6 0x2daa2eec8f911a6 0x24449b4bc786a6 0x1a241958bc49793)) (q (w 0x2e0e1b18b82978b 0x4c45e5c3cb1341 0x1ea44d186bf178a 0x5a5e2c5790cd2) (w 0xe2c11380370216 0x2dec4458b79179b 0x2e0c2588bc50f3a 0xd8c4288659126e))) (q (q (w 0xa6232cc86f0a1e 0xd8c53e826b16fe 0x1df439f850f0b9a 0x25d419a81ff0816) (w 0x177432c89329707 0x40a188e711f2 0x50e2e788a28003 0x2f0a2eec6c30ce6)) (q (w 0x21542ee889501ee 0x42c3da45dd913e 0x2de41c58227006e 0x4c42a583ad10e2) (w 0x1cbc3e284f30b2e 0x2e642bc86691026 0x1e5a32cc3630962 0x2444514bc38c02))))))) (q (q (q (q (q (q (w 0x7fc28786591142 0x2f1644986c3112a 0x145c45081ff0cb1 0x215444f86750a0e) (w 0x2f140cd85dd111e 0x1774447889f10aa 0x3dc548419b9126 0x9cc39b87208bbb)) (q (w 0xc1410f8525031a 0x1aec35c81350272 0x29241ce8a510772 0x1de44ae876d1346) (w 0x19ac1e68359080a 0x15e45c7421f8d12 0xe42139c66b027a 0x196608e852584c6))) (q (q (w 0xc142ef80ab169d 0x1ae40d2893d0b3a 0x1f141ce8a510d76 0x25743b689a30e4a) (w 0x2a7c3bc877b0f02 0xf341ac80f10a96 0x1a2433581ff0a1e 0x29243b08a948bbf)) (q (w 0x7fc2ef821e8e43 0x207c44d86c3112a 0x23b22efc855112e 0x3dc44e837f166a) (w 0x1cde42a889f111e 0x2dea476c13d1695 0x23b459ac4ff095e 0x1b7c45086bb0ae6)))) (q (q (q (w 0x1d74098813d1346 0x21c41bf88b10eaa 0x215444780f70e6e 0x19ac44f85df06b2) (w 0x2254345868907ba 0x227c0cd88910bbe 0x15cc59a45df9126 0x2adc35d81311142)) (q (w 0x25744d189491492 0x2d3454f87790ef6 0x19ac34481ff043e 0x22441e6835910aa) (w 0x227c452819b0bbe 0x1e12000c0011126 0x66e5de85bd0862 0x1ae21e6c4330d95))) (q (q (w 0x1a241ef85df8c42 0x18f425283fa8d17 0x15f45da43fb8c86 0x12ac37a47378d12) (w 0x1fb237ac057066e 0x1ada476c423084a 0x1aea54fc499092e 0x51a0e1c1c10386)) (q (w 0x15dc2944a5d94ba 0x1bd259ac4b30a76 0x15e40a346f583fa 0x2ed638c816a969b) (w 0x2f16211841f09ad 0x11ee26a847b09ad 0x2f3e25285470b29 0x2f4624984970b35))))) (q (q (q (q (w 0x190c18285b30531 0x18f25e9c3250c82 0xc0c18382990b66 0x10b43334bd5864a) (w 0x11cc26d4bd78856 0x1040b44bd988ea 0x14ec2cb4bdb8086 0x23b41ac88d897bb)) (q (w 0x2f861e7827097bf 0x2f8e085811d0fb9 0x1bca5f2c1f90809 0xfee32183fb0956) (w 0x5aa0fbc1f70b39 0x2d225f3c05703f6 0x8ec2db4be98d9e 0x2fb6431879697d7))) (q (q (w 0x2fbe1f283e30de5 0x2fc619683351159 0x2fce309861116d1 0x2fd6346868f16c1) (w 0x154a1dac9210769 0x15cc35d4bf7879e 0x2c009801697f3 0x135a5fdc92d002a)) (q (w 0x1e6c36b84b501ce 0x2ff630085f30b66 0x2ef40cd86010f09 0xf6e1ed839e8337) (w 0xa7a30fc61f0c79 0x86c14f4bff84ea 0x9341504c018542 0x10041cf4c0380aa)))) (q (q (q (w 0x9b414c4c05873a 0x1541224237846e 0x301e11383a8848b 0x30265d08bc51379) (w 0x18ea5f5c5a317d5 0x134a605c4930932 0x1f6a606c423083e 0x125c2ca4c0f86d2)) (q (w 0x88c1de4c118926 0x7141dc42238fda 0xccc0fd840a9827 0x30561ee86b883f7) (w 0x170a60bc3690fb9 0x100a60cc5a7050a 0x26f260dc32307aa 0x177e3c28bef0bbe))) (q (q (w 0x30763cb85a30d9d 0xf6a30fc3250c3d 0x26021edc3590272 0x168c3954c1f8d06) (w 0x42c3f74c2186be 0x7342cb4c23823a 0x16845ca4c25837e 0x222408587ba984f)) (q (w 0x20043d084da9853 0x259e2a489669857 0x135a616c50f1591 0x8d4329839101c6) (w 0x1e843e785bd0b6a 0x30c65878416985f 0x38c2db86531591 0xd8c5bc838b046a)))))) (q (q (q (q (q (w 0xdc12d8b809867 0x2e061b18b790716 0x20043d087cf1865 0x2ada619c5490d32) (w 0xf741ac8b871326 0x13cc0af8596986b 0x12c433485791592 0x7f4514415f8a92)) (q (w 0x2c4a514c50f0956 0xcd44cc4b138a16 0x152461586989333 0x130c5074c378a1e) (w 0x4743ed4c3982a6 0x4746144c3b90ee 0x2d6c3d84c299112 0x1f140af4c3d90e6))) (q (q (w 0x200440287a90f42 0x142c2a486990ff6 0x26a64d48640987f 0x2ae2620c72f0ed1) (w 0x1e6a621c607065a 0xee42ed818d0e46 0x176e1dc80d1076e 0x17142e083190511)) (q (w 0x31163068b948633 0x3c42aa8c2b183d 0x13c451a86b69857 0x28d633487a91346) (w 0x311e34d897106f9 0x312633485790d6d 0x312e4a888030d35 0x308a626cc450c1a)))) (q (q (q (w 0xd8c1c58b7904b6 0x31461b4838a989f 0x18f2629c7150f81 0x1fc262aca571356) (w 0x1b2a36dc50f0db6 0xeb262bc35b06ba 0x17ec6134c5986c6 0x309e32886b88bf7)) (q (w 0x3b602a80ed02d5 0x268262dc1d502ad 0x2bfc2cb4b899712 0x317638c87c502ca) (w 0xe025a2c24b1689 0x19543298a25944a 0x289a5a2c24b168a 0xdc0934a2786d6))) (q (q (w 0x318612e89cc98bf 0x318e1a883d3073d 0x1fc2632c22d05a1 0xf12620cab71882) (w 0x1c7a633c3730326 0x84512471f86e2 0x94c1c04a25803e 0x31961888c6498d3)) (q (w 0x284c205801f14ed 0x144c4c44a7781e6 0x2e065c088ac9313 0xdfa635c72d0efd) (w 0x81c09649839306 0x1012096c17d02f6 0x146c2744c6d83de 0x2a8e551840a98df))))) (q (q (q (q (w 0x592638c1f302c9 0x2d125c6c4f3171a 0x3dc4584b4581ee 0x31ce4a18b6a9163) (w 0x31d607b80df157d 0x13c463bc9490f55 0x217263cc4b109aa 0x31f64798c7b8a3e)) (q (w 0x2a3a63fc62f0b6d 0x28f44604c818d86 0x106a642c0f71907 0x1052643c20b068e) (w 0x30c4587820313c6 0x1c09749e3990e 0x148450c41298252 0x30c65cf89fe825f))) (q (q (w 0x19ca644c51b1431 0x252426a4c8b973e 0x21e643c88aa991b 0x18f2455c35112e5) (w 0x27441bf49738c06 0x323e0fc80fd0816 0x257e204895f1069 0x2daa648c5d10ce5)) (q (w 0x324e1a880f701be 0xc6264ac5d50ce5 0x10f427b4c97844e 0x13cc327832a9933) (w 0x1de43d489a31937 0x16ea64ec50d166e 0x195c2794c9f8ca6 0x4f4650c50d156e)))) (q (q (q (w 0x27de25589f69947 0x1392530c43914c1 0x156c2734ca58872 0x32a65cf8676994f) (w 0xbc0bd4cab8a0e 0x199a656c11909d2 0x18044de4caf8b4a 0x32ce089838a9963)) (q (w 0x139265ac6871379 0xd3c1d44cb78976 0x2f0e2f98bc29973 0x32ee1ea83270811) (w 0x23da65ecb631951 0x230265fc2b104fe 0x5ac09880f71342 0x146c42e88f302d2))) (q (q (w 0x224c65f80510a42 0xf4c18f833511aa 0x268c35e86410796 0x1f0c39686e10f7a) (w 0xe7265fc59b0f92 0x235433583d3149e 0x13c2660c26b04fe 0x23cc3348cc38962)) (q (w 0x331628b851b11ea 0x224a663c5c7087a 0x23dc6638cc11512 0x268c4a68cbf0c36) (w 0x1ef43e4895d0f52 0x188435e4cbf8b36 0x1e443c686fb1692 0x32d63428cb49983)))))))) (q (q (q (q (q (q (q (w 0x1afc09d8cc1087d 0x23bc3d489a3198a 0x148442e84ab105e 0x23d4334851b11e6) (w 0x4ec4bd4cc78a2e 0x23bc66286bf087e 0x23cc290885d105e 0x145c47a86690a36)) (q (w 0x1a1430e8b6492f7 0x19a466089bd087e 0xf5c5df84089983 0x25ec4c6880f1982) (w 0x1ef465d85970a76 0x23cc2588cc70ef2 0x129428b851b11ea 0x23ac4778cbf0956))) (q (q (w 0x26a435e4bbf905e 0x26a61ea8621064e 0x2efc0ff852110b9 0x32ac61888e9197a) (w 0x2efe6458ca90cde 0x32f62048c6b0c7d 0x32ec2cd84ab0da9 0x10fc4a687c50f1a)) (q (w 0x31245b288151026 0x32fe33486850c3a 0x1ef465d89f70b35 0x33143d987a9129a) (w 0x32fc3cb878d087e 0x7fc41788eb11de 0x23d4258852110ba 0x32fe28d88f30a2e)))) (q (q (q (w 0x32fa660c3390815 0x30c447485171636 0x2f7265fcca91956 0x146c42e88f303fe) (w 0x15dc66387bd0a42 0x332633183aa998b 0xf4c47b88d5146a 0x13cc19581310796)) (q (w 0x15dc34387a91346 0x31f2665c4b70cd2 0x166c2ca81ff0a76 0x332c28b88f498fb) (w 0x15dc6628c7d0f7a 0x19bc6558c3111d2 0x235263ecc8b1952 0x21743f880f71906))) (q (q (w 0x12c423d80e30a42 0x32a4655851711ea 0x1efc4a487bd0f52 0x320c28d88f29907) (w 0x7fc63d4c839952 0x320c5e7859b11e6 0x32a46558c3111d2 0x2d8e6548b63094a)) (q (w 0x253435e86330811 0x2f3e3de87c91346 0x18e466387790811 0x15f40f78bcf0b36) (w 0x31f45b18cbf07ae 0x23a46558ca9177e 0x1bac03c4b639862 0x145c22146eb8de2))))) (q (q (q (q (w 0x19940f28b2e977f 0x2bb6281850115da 0x1d94397880f1935 0x11fc2ca4c318ed2) (w 0x1a1c4de83fb13ee 0x7bc10086210c3a 0x203c20486bd0656 0x31ee3be87c10fc6)) (q (w 0x18d44fb86850d71 0x78c06a815698fb 0x20d2641c50109fa 0xa141d849bf937e) (w 0xf4c4b54c8b86da 0x4c46644c9b94ae 0x19a42798a350796 0x2c6c47984b10656))) (q (q (w 0x141c28b851b11ea 0x19f44d187a90b9e 0xfda65fcb6311f2 0x13fc1d6831703ca) (w 0x1a643fe8594998b 0x32a62908ca8998f 0x23d2664c94306f9 0x145c4ed4b8b9716)) (q (w 0x323664687be9997 0x171a666c31b07ed 0x146c2734ccf8ba2 0x334e2d2862899a3) (w 0x2b524d7c9af0d39 0x335e2588cd58a92 0x3366310861d1379 0x23cc66dcb9f1401)))) (q (q (q (w 0x1cbc3e2815f19bb 0x1adc40688131292 0x19f4654885d1956 0x15e43348b6311f2) (w 0x10fc63c4cdf9716 0x1e3466d88f30a92 0x15e466f861d0f2e 0x23e447588ef0cd2)) (q (w 0x337e5c58cab16c6 0x33862fa867f0d35 0x1ef447b8cbf0119 0x19da671ccab0b2a) (w 0x1a642e787fb197e 0x2d8c47c862d11ee 0x25245648cdc997f 0x338c65f8c49101a))) (q (q (w 0x12dc2ba86811956 0x2d8c47c853d1716 0x2d8c35088f8997f 0x1f1458d859499bb) (w 0x18142528cdd100a 0x32ac5b188f90a9a 0x23ca66ecb8b09de 0x32160718cdb190a)) (q (w 0x3374654885d19be 0x33746428cbe99bb 0xa62642cca910ba 0x312a654c5cd0496) (w 0x254e12585bd12a6 0x2ba2625c5f90f2d 0x291c34e8b6b0c9e 0x1e845954ae981ee)))))) (q (q (q (q (q (w 0x2ba440388010ebe 0x193434c4ae981ee 0x337630386a0997f 0xdfa48ec91d02d5) (w 0x1b2c66fc86301ca 0x218a671c6f30daa 0x33961c2837d01e6 0x15d62bd85751379)) (q (w 0x15ee1ce829106f9 0x1a6c23f853d0f2d 0x276442e447f8d3a 0x23d666588f499cf) (w 0x1a825cfcb9f19cd 0x4542764ce78a7a 0x1dac2bd840299d3 0x15ee1a8894d0ebe))) (q (q (w 0x1b2a675cc570741 0xe8a676c0e701ea 0x1ae24e2c29f138a 0x14ac2c14ba99752) (w 0x26b464181e309ce 0x320e25d85131312 0x271e35d89c70b2d 0x204c3b5872f1941)) (q (w 0x13bc58d832b102a 0x23545cf813d0cda 0x2d8c47c867d190a 0x143c2a485969943) (w 0x31dc5894cef83fe 0x9b421f8ced0ae2 0x59a63bc13d0742 0x315c5f74cf192ea)))) (q (q (q (w 0x1b84678805500ae 0x2c6c2798ca10f66 0x20bc47588ef0a1a 0x230432b864b069e) (w 0x2e7c09e84ef06a2 0x33c65c58c8511aa 0x59a0f1c1e302ad 0x15342ca42938526)) (q (w 0x12dc30e8cd913ee 0x5a42798c4903fa 0x1c6439787c5101e 0x19f428687690eca) (w 0x9bc1368956896f 0x1cbc02b897a99e7 0x23ac4778769096e 0x19b45b188f9105e))) (q (q (w 0x2c6c33b8507027a 0x32841f283e309de 0x321446a8b9f1716 0x23cc2a48c76896f) (w 0x2d8c47c88eb0a36 0x19dc283866d19e2 0x1b543c68bef096e 0xf941f1882f11de)) (q (w 0x23545cf8b8b1942 0x152436d44b7990a 0x12dc28d81fd11e6 0x2d8c47c86771636) (w 0x23545cf8b8b09de 0x1cb438b44b7990a 0x7f419b81690c86 0x23dc2e784b68e2f))))) (q (q (q (q (w 0xce4302890c896f 0x15245038c2c8c0b 0x295a417c9631292 0x152457448eb8fa2) (w 0x19fc2fe869a91df 0x12ec28984e68bfb 0x25ee2ea82b2921b 0x336c479815f11e9)) (q (w 0x12dc4498b9f1956 0x20043d087fb0f52 0x19f434d88050f8a 0x23e42ff8b6311f2) (w 0x844bf44b796c6 0x23ce30e863e9127 0x23d605880ad0b35 0x281e10582030149))) (q (q (w 0x1b3a574c24b0b79 0x3a41bf4b1b8482 0x5fc0ea817a96c7 0x1b1c3c384349717) (w 0x15142ab8c4a8d8f 0xd5452386cf0d36 0xdf407480f90ca2 0x14544d640e9870a)) (q (w 0x168460e4515829e 0x14fc2bb85968aaf 0x2ff425984d68f0f 0x194c2da4b9f8b66) (w 0x3941c04c1d89ae 0x1b1a625c24b06ae 0x1b1e62583810052 0xe8263bcac50d31)))) (q (q (q (w 0xdd45eb42938526 0xdd6009800b08de 0x321626280d70a6d 0x8ca1bac01506e9) (w 0x2fea650c313062e 0x14da5fdc6910d2a 0x14de257864f17f2 0x174c5fcc4410b8d)) (q (w 0x1c160e987049957 0x19da66dc64f0d6d 0x220c5ac4cf18ba2 0x2d661b283c49107) (w 0x2a9613f83631549 0x12c2e889d91375 0x33d613f8363075a 0x2a9467a84fb1321))) (q (q (w 0x9fc5888363075a 0x2924c8c5d10cee 0x2f5c0f0831b00be 0x198c2d383ad0752) (w 0x2c4466785c50cb6 0x17e024827f0ba2 0x170c27d86630759 0x13ee13f85d1199e)) (q (w 0x333412f80950695 0xdb41b5840d0852 0x334c2f48628881b 0xea418d83ad01ba) (w 0x19f457240dd86de 0x2a9613f80dc8bd3 0xac4134830d1665 0x2a94667844b055e))))))) (q (q (q (q (q (q (w 0xdbc1d683a903c2 0x2c44003800d0022 0x26442e8867704fe 0x198c29089ba84d3) (w 0x9fc2e885c31616 0xac420689ba954b 0x13c2258521055e 0x9fc18d8cd30b8a)) (q (w 0x174433b8aa51922 0x3f40778868881b 0x24cc1ec893695cb 0x251436f880115ce) (w 0xf6657283830eba 0x233c3448603187d 0x229c46689c910b2 0x152463c43d987b2))) (q (q (w 0x222c334857901ee 0x221c429888510ea 0xd2c1fe86c307b2 0x56411a825f012a) (w 0x280c15782b1149a 0x12dc21e844b0a42 0xdb41b585c50852 0xea41d78663069e)) (q (w 0x2441348aa5081a 0x324433b85071322 0xaba12fc27f0ba2 0x10a2134c2ab0182) (w 0x155458942af86da 0x1b7c4008b3c87b3 0x10ea206c75d128a 0xa141d6402f805e)))) (q (q (q (w 0x76c0ac499186da 0x87417b8956954b 0xbde10083ff076e 0xeaa1ffc50713b5) (w 0xbc227415182a2 0xbe22e849b093a 0x2b9e434850910d5 0x2b9c287850d125d)) (q (w 0x2cce285890495cf 0xe961ac83dd0749 0x26ba63cc9631419 0x292666c55103e6) (w 0x30fa0a8cb0f02a2 0x23344678cd38bfe 0x5461b7815099eb 0x271a67bc6c50ce5))) (q (q (w 0x24cc44285790aa2 0x332c4354cf98cd2 0x1a6431b859499f7 0x203440989630f8a) (w 0x18d43178cc699fb 0x19f42bc8cfd1892 0x18d664685968c5f 0x1bcc646c57d0d75)) (q (w 0x3332663c66b17de 0x1afa666c67d0af2 0x1341584cfd8f52 0xc4c1684cff8092) (w 0x43c2134d018bda 0x24ca681c4e709ca 0x281a682c9030d86 0x233a683c413063a))))) (q (q (q (q (w 0x10341c14d099996 0x171c06e805e9a17 0x19dc13f82b10896 0x281c209405f8baa) (w 0x240c19788b681bb 0x343e242843a9a1b 0x214a688cccb11c5 0x96461d4d138aa2)) (q (w 0x21dc5ad83890716 0x345e13083909a2b 0x34541b387db1876 0x2d6268ac87716b6) (w 0x155456a4b598d22 0x1e9426a4d1981e2 0x22da68dc0f10aaa 0x17fc62a4c4f989e))) (q (q (w 0x347e236856a9a3b 0x345a690c3dd170d 0xd9c4f04d23823a 0x22140f98cf893c3) (w 0x34662588d1899f3 0x1a642ca862d1891 0x19f440087c1101e 0x349628485490af2)) (q (w 0xe2c12c8261182d 0x152c31a4c178722 0x120c256463583f2 0x18f44d586989a4f) (w 0xb424d5c5ff0a92 0x29441d81db15a6 0x9e406e8341068e 0xfa41d583a904fa)))) (q (q (q (w 0x1ac58740dd86d6 0x1ae67f83a90562 0x1f1a06dc0db1549 0x9fc1d641db9996) (w 0x1e661b68798954b 0x33fe155802d0561 0x9a615582690695 0x15442ce87fd0d41)) (q (w 0x1341d6434b83e6 0x9441c147fd8096 0x34ae1b781589a53 0x34b6025804d075d) (w 0xea268fc4631a3d 0x13c2697c3ad03c2 0x34c62bc832b0c9e 0x19da699c1930371))) (q (q (w 0x54c28244fb89f6 0x31e44064d358986 0x105c19f8a0698f3 0x1b0c4f14d37882a) (w 0x34e633284fc93c7 0xeaa69dc0911141 0x29961b58a6501b6 0xdac13e83f30751)) (q (w 0x2c3c59780a484fb 0x26ee3fe89ba9a7b 0x29961f4869114c9 0x34f269fc75f0f91) (w 0x9045cf4d3d8cc6 0x9fc2e9806a973f 0x9fc2e989d70cc6 0xd1c19f8d3c80d7)))))) (q (q (q (q (q (w 0x9fc220806b0b8a 0xdac1d4406b8ba6 0x15e462049d787d2 0x79429885829883) (w 0x34f62ff89528a63 0x5f26a0c50f11dd 0x56e04a806702b6 0x31c2571cae31041)) (q (w 0x1a926a1c13d0a1a 0xb241e44d458c22 0x35263e585b89a8f 0x352e08b82610719) (w 0x110a6a6c22d0515 0x13c3f34443809e 0x121e24387f88fcf 0x2fea3fcc04f177d))) (q (q (w 0x44c5f14bbf8d26 0x2fee0908c2297c7 0xe9259ac6871669 0xbc4f343a58cd6) (w 0x27ae3fe89ea805f 0x246246dc37111b5 0xa3c0004919903e 0x335e2848cd69847)) (q (w 0x27d20a8c00d02a1 0x125c5a749f593ce 0x2d963348b64969f 0x328a512c0ff1449) (w 0x1146794ca38cda 0x24fe336893e99e7 0x27da2bac4970ae9 0x126466c49f78926)))) (q (q (q (w 0x34c63348d3099b3 0x2f5229bc6490a6d 0x17345e94bd58b9a 0x57e284815e97a7) (w 0x1c5a64ec5791939 0x2a7c2ef47178956 0x73e54f81ce8bbf 0x186263dc57918f5)) (q (w 0x1d2a30ac61508c6 0x10c2cb8595016a 0xc1c35f81cb0932 0x13c440287c50656) (w 0x1ea425886690af2 0x1fec4d18c490a12 0x18662a4867d0d3a 0xaa227dc5d109f5))) (q (q (w 0x19a464e42a9801e 0x1c5e02b8716993b 0x31f22efc66b0bbd 0x19c0ba44938926) (w 0x22660ca889880cf 0x3f4258850915d5 0x19ac6314c7d8a96 0xab605f82ac98c7)) (q (w 0x1d860b487610745 0xdc42d3825715f5 0x96c131801695f7 0x278469180169a9f) (w 0x8e43674d5196b6 0x14f44de4d538492 0x338452b869d0c16 0x1c340a3453d8cfa))))) (q (w 0x16bc1504ce1878e 0x1afc26981610b66 0x2c522d7c4b11626 0x179c36c45b38986) (w 0x158c2ae895a8db3 0x20de3498836962b 0x6aac9491579 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,14942159955973048942596),(5,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,1134996176338190460),(23,127557846073551),(44,1188963496839159812),(45,1188972292932182020),(47,127005875372201),(51,6235720156976914792593),(53,69823399110544168339185798),(55,756688309946753156),(58,90673421170501635002310673),(70,1892568),(72,1892567),(92,128451320029296518781566984),(99,62870636635070970534658181),(105,129660319644891343849947155),(109,117658147291287),(110,62266800995639601359200390),(111,11400479697453019504660),(116,7708078258233644407648668629573638),(118,84628054184646193965113349),(129,1703885825068828578298268649308164),(148,954862087519273109),(150,4381525415372725074774249677324420),(151,16980123801),(161,15637741608),(162,10256777031044749778962),(163,10256777044239291965458),(168,7600927853713409859728),(170,8043753311868471001271),(171,819742003801809042),(172,963857191877664914),(173,534854781218009700555769921681),(175,106398091230326383329320985),(203,8080516166485946712196),(205,973128469113582736099789783076),(225,1720442135783940127),(231,4259943248836577173884191713515345118100791302),(232,130869688240410236721250326),(237,761197407266439254),(239,1826971),(241,1004402782663532690),(251,12986922207441122992145),(253,1441187617638129681),(264,105563922071704),(267,127008022773910),(271,19647221532258393701711897),(273,68627764261104864486028861264128925722),(274,9297974263098257735804),(283,89464347821974261319671843),(290,89464347790447414392070149),(303,127005875314844),(308,70124781871093701105991844),(312,1441187619047579689),(313,3210116310531607568404),(314,1324087980348203042),(318,102816619552937),(324,819750800968704162),(325,1035923583082487970),(326,1035927981531660455),(329,421996660355358394052522362193109764456468),(340,62266579616690820777009305),(342,70124191552762045393019025),(343,896316943174353028),(352,1387137825644027924),(379,234973840050218156577256988285099744626166611094585348),(394,1126031314388476082),(396,70126220951332925597876386),(405,210014908899390),(421,4612172455571024486425),(442,619040749846845863079555023028),(445,89464347758918368374235141),(466,1396148323769171990),(467,6899906540167461388438),(474,1053962173800874068),(480,104466155389082),(483,14794640053176776130566),(486,118780098034414507492786182),(488,103374594954741094686318623),(492,102763306745121806009704468),(493,11437512782895235981337),(499,1582186424452580546205703156662278),(502,7121285483450149888157),(509,61146678563862056414270676876946292742),(511,1384537),(512,1582191373794258791633498526580740),(518,11400650838089365364756),(526,89070240825411),(531,887298196832829572),(532,109412279795844),(533,950348591616016516),(534,1022406185653944452),(538,1459212463857246212),(541,116561924366468),(543,2670663),(545,15436792007),(555,14227783764),(557,1441187619047604249),(559,923326993851793540),(564,986377388634980484),(565,1058434982672908420),(567,128657491853447),(573,12544182333624451440660),(575,119697676230361338299924546),(576,8560262144282265190532),(579,108312365498509),(581,995408229403304106),(585,63473030345916654082731926474348281862),(598,14027423888),(603,1523770),(611,981902380739747986),(614,13134550201577261793301),(629,544758000333823975430472908932),(637,1071983719337091241),(650,968391031162069145),(658,99517413359749),(659,3023145),(660,124826092304153396034289690),(663,121506639339669),(664,14967005375),(665,1441187619047350281),(667,115461640136146265840443454),(670,940872211666741304449921318918),(673,3122224120148755144278218918196238449356472324),(681,175926223028265),(683,245139331487481008941919420420),(694,138553297895580),(696,103367511405016791560798230),(698,262472003526792244405626601478),(701,130870573697653067947089961),(705,14967062686),(706,14967029918),(725,128658297348258),(727,31243389027545730840882199955136363775229644054553),(729,999917878961709203),(749,28683330126454147512456834814838538996538088325143),(750,3136239258945552908313),(751,63473111515171870398592823145930031110),(752,124826092376219787239112746),(756,25502392349),(765,1603340298195673129),(766,208915598762029),(770,2535571098588731946571302363709446),(778,16913375404),(780,8389320789),(783,13577290085840837795881),(787,16040935654),(788,16040935598),(789,16040902830),(791,563000536862482481),(794,28413003770751811152224276),(812,99517413433477),(824,77378853383189980524052614),(837,210014640234543),(862,210014103650366),(863,103367511432038939215175702),(867,3434429108078067008763682363340529051459854342),(868,14352044320389790793794),(869,14499438098204019703812),(870,1825580282690812405835944039596036),(871,14647012050793696116740),(872,14794586003383372529668),(873,14794766178158820032578),(874,14610172612439680614406),(875,15089733908562725355524),(876,1067482317055287474),(877,28413151353713248679755801),(878,3481897),(879,3514709),(880,3547417),(883,3252489),(884,3350793),(885,1582216129874555527191914881269764),(886,3219725),(888,14351918195407746891782),(889,14462598659850004201478),(890,1932066781808173068),(891,4612235504314728464413),(892,126033542186047456325828627),(893,15089787958356128956422),(894,94912114086816707875545129),(895,129661795582611912733114394),(896,126035018195834416413818922),(897,128452869835063674763231274),(898,7600855791170697257094),(899,3219733),(901,3252503),(903,3350807),(906,3449113),(907,32644834448701628178677777),(908,3514649),(909,25502392442),(910,3219739),(911,1126004372998037667),(912,25692072009283068466741268),(913,3350811),(914,3416349),(916,3547421),(917,15385134061506068627506),(918,3481969),(919,3514711),(922,3252519),(923,210014640234527),(927,3449129),(928,257507548283359593711190442004),(929,3547433),(930,3219755),(932,1445684620799877161),(933,2878011856363014193158),(934,115708966064848249896384116220079342927876),(935,3416365),(936,3481901),(937,3547437),(939,37782068048160265940967432),(940,20737663068),(943,3547445),(944,2393542229418190853983397860261896),(946,3449143),(949,3547447),(950,3383611),(951,3416379),(953,3547451),(954,262470492258846274375257702404),(955,89070240825351),(961,1445722558514839614),(962,14499618272979467206722),(963,1585317102519320605),(964,3252549),(966,3252551),(967,17181114392),(969,990910679573217485),(970,113810326306948),(971,14610298737421724516418),(972,104465886945443),(973,15053020595190753755202),(975,1387138925356941332),(976,3449173),(978,187475122028636),(980,3383639),(982,14429650968),(984,774708206148550700),(986,756693807639068712),(987,729668911339962396),(989,126454710026372),(994,3514721),(995,963859390498111574),(998,3416421),(999,3449189),(1000,3121509),(1003,810737003167514676),(1004,864780198695960640),(1005,819744202422255670),(1006,729666712316706840),(1010,16040960191),(1011,128107467563177),(1014,15237560108916392214578),(1015,954852191243370580),(1016,12617996332616766644249),(1017,4612172439626294001684),(1018,15637839924),(1019,65893984305373307922112576),(1020,15436816583),(1022,12282380423),(1023,9445872497405522714708),(1028,3137845),(1029,1126002722589589651),(1038,2150098839976533167854894152990724),(1040,11437512784544503603238),(1042,10330573015088665640980),(1047,1878069769794691092),(1048,17181343796),(1050,11437512784544503603222),(1051,1058448728179105946),(1053,510089633756239082487679156358),(1056,510089633756252594936701231238),(1058,842273747042033821),(1073,14647012061241271173124),(1084,9445872497403776942124),(1087,986391134744920196),(1089,1053962173263609884),(1097,23576599340355015929888777),(1100,8191345281055680061597),(1109,169328482099241),(1112,35666447904377508301316118),(1123,65894058146394448495747219),(1133,65894058146394448495747235),(1141,23958888556),(1142,1860053724232704050),(1143,562998337637621785),(1145,1657384043681546288),(1146,1585318751786639369),(1150,869299193298362528),(1158,120960709206164),(1160,1130524467246309524),(1162,6494033130150792765585),(1164,415961757322706005379592093700),(1166,27808540838399007952896008),(1181,175926223028269),(1182,1585315452513681437),(1183,846844682090604492249562013718),(1184,99517749108905),(1185,3416373),(1186,3449141),(1187,2150158270771006118228631549427716),(1188,3416405),(1189,106179065807071620372715647736749119029252),(1190,3547457),(1191,169328482099220),(1192,3481957),(1193,4612172464366312398889),(1194,1391671665465507876),(1195,1582191371073917402547305542893572),(1196,25942680003081725013854013281011702741382419578886),(1197,1053962173263822902),(1198,3383607),(1199,292173496603562474860051693590),(1200,17181614233),(1201,3416445),(1202,3121473),(1203,4612235504315533869081),(1204,2924865),(1205,209461327675424),(1206,7674638256168252833801),(1207,169328750534676),(1208,3121461),(1209,1657385142991585325),(1210,12148162581),(1211,169328347856941),(1212,1387137825644060713),(1213,96768365985928),(1214,959366238378950813),(1215,23575750763100529028571140),(1216,1711436586065502237),(1217,187470289715220),(1218,1333094629981364232),(1219,2531609),(1220,122060220833990),(1221,3137857),(1222,3449175),(1223,3137879),(1224,127005875265686),(1225,3137847),(1226,1139548160517644445),(1227,495431697299824688),(1228,1441187617638162457),(1229,1585317652275585056),(1230,100065961246871),(1231,1139534964633067698),(1232,104465887043734),(1233,3383679),(1234,12986931214640713572381),(1235,14295670931),(1236,468426043662278703),(1237,4612235518062046650416),(1238,972895731307823254),(1239,4612235509265148346400),(1240,15571001497),(1241,1445706063827042336),(1242,4612235516959917473817),(1243,1153060609606721693),(1244,238048629882912),(1245,7896030720147173081234),(1246,2150158270771006118235229424582662),(1247,2393542229418190921537392270819348),(1248,14093861976346131390519),(1249,17181630677),(1250,2393581843499448031193139580682248),(1251,36876591353236533696512032),(1252,1157524068602740788),(1253,954858789118541908),(1254,12550840484),(1255,6287740115727599337909132443385860),(1256,2629941),(1257,12147957907),(1258,2318615),(1259,106115422937254),(1260,1900697),(1261,1769641),(1262,1384601),(1263,12148048035),(1264,12148088995),(1265,76472159018479008374562950),(1266,37783433354926297895436300),(1267,127557846032520),(1268,4501284807401953157161),(1269,7600882814967484694672),(1270,927846538478362758),(1271,1603346895534358564),(1272,869295345141883030),(1273,7600927858112328761478),(1274,8560262136582059917444),(1275,32039854998548797636984838),(1276,6494042136800291741832),(1277,1950087779065298964),(1278,100616656674966),(1279,16980443329),(1280,1900757),(1281,1745065),(1282,1607853794636169308),(1283,7600927848764735201414),(1284,208915598639163),(1285,208915598884909),(1286,25502392365),(1287,1040450275608510614),(1288,176475173322772),(1289,2398315446753187594260),(1290,99517749108899),(1291,99517413482644),(1292,16980312257),(1293,1900759),(1294,169878908960800),(1295,619032286222284303674125713542),(1296,1535756613347213332),(1297,1391648023146528800),(1298,26599504347338682325344261),(1299,106115422937238),(1300,1585335794015608849),(1301,1044931881915932808),(1302,3137917),(1303,563009333357928503),(1304,1022438076189417620),(1305,62266210636771150550663302),(1306,8377209640310172862094757023375442),(1307,9335025397028340605076),(1308,9335025397028340605081),(1309,9224214307853240131738),(1310,12282405012),(1311,1126002723462176941),(1312,1040453574143393942),(1313,9224214310602354712733),(1314,619032286222306828269533659270),(1315,208915598639155),(1316,170428262178838),(1317,3121493),(1318,1076487866035806344),(1319,210013029646387),(1320,1414164371814629418),(1321,837765198806908986),(1322,1396149973036711974),(1323,25502392428),(1324,130857387704486),(1325,1657384043480096785),(1326,1744450650320982405170890815881220),(1327,169328750534692),(1328,972894631594500229),(1329,175926222970928),(1330,9335016377732713341080),(1331,1387155418031357977),(1332,57430876315712655801376914),(1333,14021128846213328470052),(1334,1396180759362289671),(1335,968374537145335961),(1336,14610321248819569885190),(1337,9335110950025413558412),(1338,114861087508179586827124772),(1339,26598766346968594762637317),(1340,1265547233580154912),(1341,217897094246408121622296969236),(1342,3712121714295909716684660910792724),(1343,102761941677051505598177305),(1344,968378385771675801),(1345,139104060408001),(1346,175926222913565),(1347,17181630617),(1348,175926222856224),(1349,175926222888992),(1350,2097305),(1351,2097367),(1352,292766414929133588),(1353,15571017881),(1354,10330559522981481201684),(1355,1053969871657517254),(1356,7969961829224420925593),(1357,2793753),(1358,118210856222784),(1359,210014909153359),(1360,257511175503540295367609548808),(1361,31434469602905265302405128),(1362,1040432131183288470),(1363,12544457057050414456914),(1364,947887850003480269401210233474581643500101638),(1365,1040435979809603753),(1366,17181761752),(1367,117110136520861),(1368,117110136520857),(1369,12986922207441122992153),(1370,7600927850414807957638),(1371,11437373172956055093273),(1372,4612235516962534981680),(1373,10921224649951651635208),(1374,841892317396766186440424194068),(1375,1387138925356982292),(1376,1582191373794443236556237485244420),(1377,169328482099236),(1378,12544339963460102823956),(1379,10921224668097351647273),(1380,12544348968460132958228),(1381,1715930838636183588),(1382,4612172464367922995236),(1383,1657384043479703561),(1384,963857191877664917),(1385,1058452027855003802),(1386,37783433282890696774795284),(1387,9335025395928627650708),(1388,11437512780696078565398),(1389,139104999932013),(1390,26598323611591230288461832),(1391,16913203392),(1392,3136185210800812793864),(1393,35665710034614559919357984),(1394,954846687443263509),(1395,117661972496473),(1396,13134568226420125245481),(1397,27808540860944495759736852),(1398,7969961827025397670038),(1399,114362364010649),(1400,8117346601489669456017),(1401,1720443785051881534),(1402,1891580571160510556),(1403,12618104421207048380486),(1404,1044931881915957393),(1405,8523238030303229690019),(1406,6899875012220888047756),(1407,972895731105652759),(1408,999917878962176023),(1409,1744450644276205706123557501714436),(1410,10330573020586223763473),(1411,12544339963460102824004),(1412,7600927850414539522182),(1413,130857454854279),(1414,1044953874766020677),(1415,7600927858112060326022),(1416,127558852665510),(1417,12544200349122673451028),(1418,8634071639123922493494),(1419,8707642418996274503813),(1420,1040453574210543826),(1421,119988322805680797674160132),(1422,1040453574210543766),(1423,11437733491713040113714),(1424,25502392412),(1425,619035913110464153746670846098),(1426,756688303839027224),(1427,15637938240),(1428,1058450378587562157),(1429,102770058275972434868215828),(1430,7822230224806444441746),(1431,968378385771675807),(1432,972895731106496607),(1433,7896071203610115440665),(1434,227055258738714),(1435,175926223028249),(1436,127008021733399),(1437,1071984270166999255),(1438,114860497212360430954651668),(1439,12544200349672429223955),(1440,12148121763),(1441,104466155495574),(1442,31435318319780686702387225),(1443,119311239397460),(1444,14610172622887255670790),(1445,119308286607400),(1446,10256817576635938299922),(1447,32040039443471536595533830),(1448,170434436227127),(1449,2398355981899552464916),(1450,16913342588),(1451,15053020596840490975298),(1452,1139515171880214682),(1453,12147990675),(1454,1657439569086054448),(1455,8523368657784785109128),(1456,1053962173263904832),(1457,1387137825643929619),(1458,36876296205329155253485638),(1459,1022439175701061830),(1460,1053962173263806516),(1461,1387155418031472665),(1462,2398355981899552628777),(1463,28715161190951504738189335),(1464,6288022381773588224325912562647063),(1465,127008760971375),(1466,12148162597),(1467,111229698818212720385261616),(1468,12282405028),(1469,1531270608053313561),(1470,1035932928931324066),(1471,12282404901),(1472,7084373982552615551020),(1473,55315034770411434879033369),(1474,1035923583082487973),(1475,210012559884347),(1476,69519986951421555606069398),(1477,972864940955304072),(1478,2393557092557860895820887300947988),(1479,292182262238226999191393189908),(1480,1878047779360841753),(1481,7896030720147173081237),(1482,13134568226422138445865),(1483,175926222913561),(1484,210012559908923),(1485,1657381842846326832),(1486,19647000139807061178581012),(1487,3791275061485415614820122491671457896708751364),(1488,1261056275853246471),(1489,12544821915690238976025),(1490,1071980970021273766),(1491,855784546461073431),(1492,36876591425302924901204016),(1493,127007820791892),(1494,1585318751786762257),(1495,176475173437476),(1496,105564995911839),(1497,59156649995001022158925769904367149092),(1498,15827702749603867820040),(1499,202317321011248),(1500,115465993072288474190970913),(1501,1531273906991308820),(1502,195720251244580),(1503,138002401026172),(1504,115465402704411725354377248),(1505,1783485381862867010),(1506,1531272257522393108),(1507,1387155418434150425),(1508,138553968263254),(1509,100617461874751),(1510,76169005158808874831290492),(1511,13023874245681226432544),(1512,193519952715808),(1513,13578136747725027663913),(1514,13578136741677311057961),(1515,9224173766658688598148),(1516,12544182333624384331796),(1517,1261056276323049479),(1518,12986931216290182504480),(1519,15237830327094399754299),(1520,1441187618846253097),(1521,815240603533221912),(1522,175926223028253),(1523,84628054292737532555853841),(1524,1582191376817384974887467786223620),(1525,1603340847951454243),(1526,2150158270771006118239079124484100),(1527,14462598669197530759174),(1528,105564659392553),(1529,9335119974267568365620),(1530,1139548708125802560),(1531,175926223003689),(1532,1071984270166909094),(1533,815240603533221972),(1534,3791275061817783478329950221978200104230764548),(1535,6004321182858058023628419872604168),(1536,10920940892388331905032),(1537,10920940892388331823109),(1538,421969742677092898114105378711087295365124),(1539,855784546461065379),(1540,31060032041904160473561125012703293039438213578768),(1541,202317388120143),(1542,1531274456747122755),(1543,6715430092779994251318),(1544,193520221225039),(1545,94905178124557991190716439),(1546,14093861976347205132343),(1547,815244451488366616),(1548,1071984270166646947),(1549,175926222905385),(1550,881516070650823141874752585748),(1551,1711436583582261277),(1552,15385134061504994697251),(1553,66498742336049359281422377),(1554,1585317652275126295),(1555,1720439936224051251),(1556,1035927430970384412),(1557,37782178872757490272149529),(1558,12544348966810663723028),(1559,127246120722240343762444356),(1560,93998336330025563111014422),(1561,453140762884022259545769967701),(1562,47832715681817),(1563,37783433354946640403963924),(1564,1040450275608289427),(1565,55012803243485373355442204),(1566,6678496062888065990684),(1567,4612235516961394171929),(1568,3210116308882340331545),(1569,4612235514761900826665),(1570,13134644787615803744297),(1571,4612235516959112183844),(1572,210014909087831),(1573,1387137825039917075),(1574,4612235514763108786217),(1575,7822243745500997779500),(1576,12147916947),(1577,2892057),(1578,563010433809449008),(1579,14499438109751106387972),(1580,100617462005910),(1581,819743653069250706),(1582,8701688575051048747328949752897556),(1583,7822162666963474751634),(1584,102816485318825),(1585,1396151622304178198),(1586,128654404575399),(1587,1126004372997906579),(1588,1387137825643855877),(1589,3023169),(1590,175926223028255),(1591,117112082825364),(1592,10330573013989154013204),(1593,1878047777414856729),(1594,3210116305033915342873),(1595,940937193163728710173769506836),(1596,25703718957),(1597,69786579367210607029966856558033108998),(1598,391859900382593053),(1599,13134581737221020590116),(1600,16980304065),(1601,968391031162060952),(1602,9224371956933029175443),(1603,1153027618821611665),(1604,16980287681),(1605,1040435979809480854),(1606,1720442135784177695),(1607,3136239255646816829469),(1608,17181761705),(1609,391859900516835353),(1610,2097321),(1611,574474002033319326497803395237),(1612,103370499912668569821437974),(1613,563009331411738656),(1614,391848905870090262),(1615,1603340846542389284),(1616,8338788606713825362083),(1617,103374594981762692249215001),(1618,990910679573217413),(1619,9335038908376978964628),(1620,1333094629981364262),(1621,1071983719336976550),(1622,7969952822022146015365),(1623,1126029114962755762),(1624,2211045117290069507496050312740870),(1625,99517748977817),(1626,304556826521888394964130463750),(1627,990910679707459780),(1628,104465886920755),(1629,175926222905376),(1630,33249444896445932046254112),(1631,1711436585126092892),(1632,175926222782481),(1633,103367511432038939215175750),(1634,4381532852081343464872944732618902),(1635,970660447716868197602820227078),(1636,229251731570724),(1637,1761449),(1638,562998337771642905),(1639,1071983718196125862),(1640,120960574963860),(1641,563017029469773849),(1642,4612235505966143651860),(1643,563017029469773844),(1644,33551012250549084894658566),(1645,1720439936224313427),(1646,208915598639149),(1647,983017480915911186971438923780),(1648,1744480360882367976155257424183302),(1649,419240837358325359305714266051415610802180),(1650,119997251088368065554096134),(1651,208915598770267),(1652,8117540287062857719961),(1653,7971754532725210308949869229817860),(1654,118780098020886115820675078),(1655,12987070829527696941081),(1656,15503917225),(1657,1582191373794258791636246970105860),(1658,64685353579586574287798297),(1659,16913334464),(1660,5111692153849486314960389098946585),(1661,92918933798936),(1662,124825944730198607066210326),(1663,1044931881915957381),(1664,1022422130317680802),(1665,544758907139085341769740632196),(1666,1157541660788949056),(1667,4827723575302964489453575601365126),(1668,98967388602420),(1669,309512818362205997277420748820),(1670,954868685662224433),(1671,130306356584580),(1672,100066900230198),(1673,702645113142878232),(1674,819754649325584412),(1675,99517144924293),(1676,37783433264875748509065241),(1677,37782916756040584928665625),(1678,68726859563056),(1679,129207449059484),(1680,210012559859767),(1681,99517144998021),(1682,230905831153749),(1683,15906513040),(1684,1387137825644060692),(1685,7896030720696392024215),(1686,12752183431),(1687,100617260679327),(1688,14094852751771008811070),(1689,8117409651884117090444),(1690,999917328065290387),(1691,77378853383193828546289798),(1692,999917878962077875),(1693,127004868001832),(1694,563007132589793321),(1695,2892085),(1696,68725181423641),(1697,10330568524683446263828),(1698,1153060609606901933),(1699,9224430485583491866778),(1700,1855540227658514468),(1701,815249400431583365),(1702,1035923583283822759),(1703,9297974259800998035580),(1704,1135006623242363004),(1705,119988322805682997972582406),(1706,1032535083446714748774889324564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296180,get4 s2296180 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296180 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31de4a4896318ed 0x355e0fe805702d1 0x356635d83070d6d 0x2792607c367181d) (w 0x6da6adc60d048e 0xd9c61d4d5d832a 0x23926afc3910712 0x238a6b0c6730b9e)) (q (w 0x18646b1c8e50122 0x35866b086c311ce 0x1a9a6b2c3490825 0x17ac3144d678d86) (w 0x8cc15585c3067e 0x31ba155c27b0ba6 0xe2c3328c0f0076 0x23844d381211abe))) (q (q (w 0x9d22f5c19d1ac2 0x18b42ca4d618e66 0x35a634385770d6e 0x35ae19b8325169d) (w 0xe026b6c0e7167d 0x2e7e07b8c69173e 0x65434a887f1475 0x3e607c88629477)) (q (w 0x31a62ad856112b5 0xdfa6b7c3650715 0x291e4a18963148e 0x1a9a6b8c3dd14a9) (w 0x22aa6b9c6a50912 0x35de2018d7593a2 0x7c607781f11425 0x8b414189151075)))) (q (q (q (w 0x158c2724283844e 0x17fc2de4437886e 0x35ee42083f89af3 0x35ea6bec5cd1145) (w 0x1a4c3334d7b861a 0xdc421b80150b52 0x35fe00780091476 0x2924bec25b12f9)) (q (w 0x26ec1f98227122a 0xdc40078011108a 0x184400a4915858e 0x15943548d818c26) (w 0x3c0048a3b0d22 0xc6c17485ee9b07 0x77452283f91942 0x27cc2d488370d26))) (q (q (w 0xdc4042807f002a 0xb1c00780091476 0x36161a88ab6948b 0x361e25d85131afd) (w 0x1b126c4c67d0655 0x223a6c5c96107d2 0x2b341be4d8d866a 0x2b3635088070ebe)) (q (w 0x137626f84dd0375 0x28042e7844308a2 0x137e05280c1018a 0x3c1758ca113da) (w 0x29141e481dd1b0e 0xdc4163865d0786 0x363e28d8d7f0cc2 0x116422885cf0885))))) (q (q (q (q (w 0x27b418684de9b23 0x170c22144df8a36 0x2afc47244498892 0x6ec0718d9391a2) (w 0x1d7c4b186990a72 0x19f41958815101a 0x36564518939126a 0x362c48a4d978796)) (q (w 0x178c22485c91b2e 0x360c6c88483002a 0x280c0048a3b12fa 0x17c46c782270cc2) (w 0xf240ee84df05de 0x291426e800f1b0e 0xdc4163865d0786 0x100a224c51b1afe))) (q (q (w 0xcd4150873f0efa 0x13766be83cb120e 0xf2c26e83e91b29 0xbbc22480510be2) (w 0x280c6c7823509be 0xf0c1e481dd148a 0x361c6bf865d058e 0x3c1b8897d1b06)) (q (w 0x112650188a30a36 0x13762e787e50b85 0x1374224840f0d89 0xf240ee84df05de) (w 0x29146c782271b0e 0x35fc32e83c30cc2 0xdc46c182c70a36 0x112628d8675001e)))) (q (q (q (w 0x16da26fc691136d 0xbbc17585f1046a 0x2bf41a18a32922b 0x9ec57d497d801e) (w 0x21452288da936f 0x28ce00780091476 0x1dec3e6896314d5 0x6ea522c5cd0aa6)) (q (w 0x2afc34c80e30a72 0x25b257dc94312c6 0x8d432182a10946 0x25b617782eb0be2) (w 0x1df43f18bb90811 0x303407586ca9773 0x2d7e28b8b5e9aff 0x18ac6c1c667098e))) (q (q (w 0x159c21d80150bde 0x11240048a3b0022 0xd3406280c10456 0x95c1b883c3061a) (w 0xbbc420869105e2 0x1aa4163800f1466 0xc3c3144d878d22 0x2bfe57f86ba9b17)) (q (w 0x26ea6c7c6930c51 0x118c21d84590a42 0x240088d7b1b16 0x363c1e18449001e) (w 0x3141b882c7061e 0x11041a680950182 0x173c2e185c5061e 0xbbc420822b044e)))))) (q (q (q (q (q (w 0xb1c1788257001e 0xc3e6c389391466 0xf4c47382851271 0xf2c38f865b0466) (w 0x239a6c3c2c706e2 0x8cc13582851042 0x16dc49c859f0c8e 0x1cec39e895d0f9a)) (q (w 0x169c49c473b8496 0x1cec14c826b0466 0xb1c1b8824b1b0e 0x191c1ce473b8b9a) (w 0x4f427a4d878caa 0xdc41c444f58962 0x242418f873b11a6 0x365624481b68e77))) (q (q (w 0xf041e489ed177e 0x1cec452897d0322 0x17c41b8884105ce 0xb1c519830f1b02) (w 0x1cee004800f1476 0x6e4095817315bd 0x365e0048011036e 0xa6439983d304e9)) (q (w 0x1d0c3e6819b0812 0x1fac3f08b35129a 0xc7430d863d0fbe 0x3c57880a505ea) (w 0x173448d892b0432 0x24e2578c1e9066a 0x25c6c78d9994b2 0x17c40d38af1042a)))) (q (q (q (w 0x8ac11382351266 0x60457e88a51212 0x122c6cb83bf0322 0x1cec175825b177e) (w 0x28ec1878d81058e 0x28cc224800f0012 0x2bc63628a8c877f 0x122c1df81bb0256)) (q (w 0x96c2248011177e 0xb1c519873b05d6 0x2451d830f1b02 0xc5452c43bf801e) (w 0xbac115822706e2 0xc3c1638a330e76 0xc3c6c08939077e 0xefe00780091476))) (q (q (w 0x24dc21e850b09e9 0x24e42e782170b8a 0x3dc55f87550f52 0x122e473886f02ae) (w 0x82420987e51b31 0x275c473866b0916 0x96c46983bf07da 0xbac45282270456)) (q (w 0x3604499873b15fa 0x28cc1b88011061e 0x3c0048a3b058e 0x362c52c430f8892) (w 0x8ac6bd871f0d26 0xbbc42082571762 0xefe163800f1466 0x236a1f6c5391409))))) (q (q (q (q (w 0x3c0048a3b1af6 0x122e1638a3305de 0x27ba39dc5cf1831 0x19f43f08ba90f9a) (w 0x17bc1e5861b0c7a 0x17342ff86931652 0x19543e785b68fcb 0x362c39d49ef9002)) (q (w 0x8ac177831f0fca 0x233a39dc2c7046a 0x1cec1df47e58cd2 0x33da1dfca33061e) (w 0x28164eb873b8b9e 0x1cee18786970e75 0x150a5d8ccf510b1 0x31dc49188e30e26))) (q (q (w 0x59267ac549187e 0x15467a4987930e 0x3dc61f87571226 0x1f343638d788eaf) (w 0x312440a880d0ebe 0x238449785cd06a2 0x1b1e3ab890f1086 0x17342a4862f1355)) (q (w 0x1b1e363886b10d2 0x227c42a8c3f1141 0x1b1e5738bb10d8e 0x20043af87a11579) (w 0x15242878699100e 0xec4363475781ee 0x19ec2388b5f01b6 0x1c7c46d83c10c36)))) (q (q (q (w 0x1bc17a83eb063a 0x824503820b1a4e 0xdc4187821903d2 0xbbc68785f10506) (w 0xbac12d82350892 0xb1c42089b71466 0x1b1e00780091476 0xa0c2d384dd0825)) (q (w 0xb1c519884105de 0x33ca141c6c7001e 0xe7c06586bb039a 0x107c01486471b0e) (w 0x1f3c6058d79122a 0x20043b187e1101a 0xbbc2f8869915f6 0x6ec29c82eb046a))) (q (q (w 0x7361a885cd01c6 0xa1418786971409 0xce4013891889bb 0x253c1be80cb060a) (w 0xe7435c81c30806 0x268c4a6875f18c6 0x295c3fd880712ba 0x19f41e9866b1936)) (q (w 0x26dc10c85ff06a2 0x137418788951122 0x1cea363c283136e 0x89c1df473b8506) (w 0xefe51982c705e2 0x25144a8880114d5 0x134447049b78eb6 0x254c4db88ab070a))))))) (q (q (q (q (q (q (w 0x17c42e684d1959a 0xc3c26e86c7077e 0xefe363824b0892 0xd32363c94d08b5) (w 0x254e17582330616 0xe6e1d1864b0735 0x173412684331af1 0xf2c11a8a448747)) (q (w 0x28ec18785f111b6 0x2342502c00f0012 0x2de45228a6b8496 0x28141198ca1051a) (w 0xf2c2d483710e76 0x20dc0c8897d11b6 0x542f88a33058e 0xc3c00780091476))) (q (q (w 0x3140088d828467 0x96c17589530182 0x8cc45183bf111e 0x16a4224843b06e2) (w 0x20dc0c8897d0d26 0x28ec00a8a33058e 0x3161fe800f0012 0x23946c9867d0399)) (q (w 0x73646887d50ebe 0x20344b68d6b0d75 0x10c457d873d0fc2 0x245c42586470c9a) (w 0x16f447288d11262 0x82c05381cd122a 0x210414183e913e6 0xf2c2eb830f0892)))) (q (q (q (w 0x17c451982c711b6 0x3c0048a3b002a 0x230c1df8906839b 0x230a0e6c0c5039a) (w 0x8d417588410496 0x3c06285cd039a 0xe720e6ca33058e 0x28540e642338ca2)) (q (w 0xa0c45141cd86e2 0x25f406281cd112a 0x28ec00a88370322 0x28cc163800f0012) (w 0x64426e848a818b 0x2451d8015106e 0x18ac06282c7001e 0x31417785ef061a))) (q (q (w 0x5446d85a90d26 0x2451d82c71466 0x17fc26840c5801e 0x1124468828f1afa) (w 0x164c32141cd861e 0x29ac0e642838812 0x15242878c76839b 0xdc450a81cc851b)) (q (w 0x6444be88a2839b 0x7341638a330782 0x122e57e88a2877f 0x228a268c9d1129d) (w 0x6446ca44dd839a 0x137412b897d05e2 0x7341df848b13da 0x31400782c71466))))) (q (q (q (q (w 0xbac1138d06839b 0xb1c519800f1082 0x2914483425787d2 0x29ac45143bf9146) (w 0x137607f88628917 0xefe24585ff077d 0x95c1df825b16f1 0x314231830f0c4e)) (q (w 0xb1c0e6884512fa 0x301c17543bf9466 0x7341df83cb06e2 0xea2245c2c71466) (w 0x1c6a185c7050616 0xe14315c9451002 0x3c18581bb01c6 0x3642185c8d10796))) (q (q (w 0x4ac5a1814f02de 0x120c06080c30376 0xbc44a98d0f0912 0x196c1b88011046a) (w 0x95c1df83cb0e3e 0x122c22484630c4e 0x734422897d018a 0x30616380091466)) (q (w 0xc2c2448c0705e1 0x19ec1e083710182 0x122c1df83cb0e3e 0xb1c0e68a33018a) (w 0x72c0b240c1861e 0xdc450a80c0818b 0x173c59d40c18e76 0x100c4b28a0c839b)))) (q (q (q (w 0xf0c0c883f884af 0xb3c41b85ef0c4a 0x1aa42968567002a 0xc2e2d383710cba) (w 0x293411483471075 0x3c22582ab1456 0x17142e18b1106e2 0x174433b85a704f6)) (q (w 0xd1e3628c908557 0xc5418543bf8556 0x199c29084f91376 0x441df86910cee) (w 0x17142e18b1106e2 0xaac2d3827b0ba2 0xaae665893684f7 0xc2e64389f31a6d))) (q (q (w 0x1aa21dfc27b1271 0x1a4400a855f0c2e 0x332c263444b8182 0xab2244c0111406) (w 0x4ac0dd821513da 0x2400885d515de 0x2802156c3fd001e 0x64415684e50cde)) (q (w 0x8ac11883c30792 0x120c2448667045e 0x159c354848d090a 0x27841b884611ae6) (w 0x11b424442ad8d22 0xdc434885a90cce 0x9ec49482ad0896 0x1b0c18542ad877e)))))) (q (q (q (q (q (w 0x106a185c00f120e 0xb1c1a083c90352 0x1b0c35286a70c2e 0xc2c22e84671202) (w 0x9ec1df8691055a 0x157c00a427b86e2 0x259452b42ad8ace 0x90c16b430b94c6)) (q (w 0xf4c52a43bf8652 0x10bc229444b86a2 0x10e403744618b76 0x126c28d844f13ce) (w 0x114a037c49d0132 0xa22229c02d0076 0x12842e08b110b4e 0x28f2144c49d0146))) (q (q (w 0x1e52241cb7918be 0x28f2244c25b04c6 0xd646b8448b8242 0x13e610086fa891b) (w 0x1b52296cb670b91 0x2b40f780590dce 0x196e1b28cb28c4b 0xb442978229071d)) (q (w 0x28423383c3078a 0xbda382c3650146 0x9c2018405019a 0x25bc1e786890772) (w 0x12441a9873714be 0x1a44478890b107a 0x24a42e78288819b 0x1cee2e786728513)))) (q (q (q (w 0x1e563e785cf1765 0x1b5c41bc6010f35 0xd5c00e85b70aee 0xe1432a8a4f06aa) (w 0x92c4c28bb706fa 0x268c485883d0922 0x1dec3e689430ef2 0x1dfc396877d0e7e)) (q (w 0x24a200ec3350806 0x31ac320483b8e76 0x182630483be9083 0x1d264cb87490805) (w 0x27fc422c5cf1251 0x2456546886691b7 0x1a624a9c5171249 0x145c4dd496d9496))) (q (q (w 0x1ea4651497d844e 0x279e22d877912ba 0xa224f6c5cf1709 0x28361c98a05851e) (w 0x2aba50ac1170721 0x2b9c6194a2b86ca 0x34d42e685ff1242 0x127c24489d3021e)) (q (w 0x1b0c496867d093a 0x237c51e8b791076 0x8ac5d24a33941a 0x12742508265044e) (w 0x28ee5bc8a3d006e 0x28cc50688df051e 0x142e2858d18941b 0xcd4185c5ff0615))))) (q (q (q (q (w 0x12c42bc86349467 0x24945738883148b 0x34d4083810b1242 0xe2c24480e3021e) (w 0x1174502836316f2 0x12742328467093e 0x1aa2244ca0d1202 0xfdc34883c90a5e)) (q (w 0x99411482270752 0xd8c5bc838b006e 0x117430b80a30142 0x2834147828908ce) (w 0xc2c46f42898912 0x1224144892d1476 0x28344808335051e 0x9ac1e58cb88513))) (q (q (w 0x32a400e837d11be 0x1cfc2e6824b1156 0x102c3bd877d1286 0x1b0c48081f9066a) (w 0x220c14488cb1076 0x7622e846508ce 0x26dc07489ef06f9 0x12442e6824b0bfe)) (q (w 0x74496890b107a 0x117423284671106 0x19da00ec2891196 0x18c0bf40e9908a) (w 0x32a45f582748617 0x17fc354892c8913 0x23d44de452f8be2 0x3a629080e89157)))) (q (q (q (w 0x16bc29785651241 0x1d7c3a18949019a 0x1db43d489a3129a 0x165c3de87c90f7e) (w 0xcd40ff86690af2 0x24b436189010a1a 0x219c00e883b0bfe 0x7614488cb01d2)) (q (w 0x7fc2cb89b90f91 0x20ec3618901066a 0x3a443385790a1a 0x24a43a18794819b) (w 0x18bc34c88071002 0x92c066892d0cfa 0xa2446584a10b9a 0x3a4433850d003a))) (q (q (w 0x1af45f38cd8803b 0x1de43be89a30e2a 0xdac1d583cb08b6 0x2e3c00081310276) (w 0x1b0c4808215066a 0x152429d8547125a 0x28404c892101ee 0x20ec147890b107a)) (q (w 0x7429c82891196 0x19a407488670a1a 0xa3c337806f0af2 0xba00ec0e91076) (w 0xa3c00e884500de 0x24a200ec92501d2 0x145c0aa8661039a 0x7424e84650942)))))))) (q (q (q (q (q (q (q (w 0x44c51e401d940a 0x1be07c8384805f 0xb6204cc5790d7d 0x1c3c5ab40cd8be2) (w 0x556254864281f3 0x255a144c0830371 0x1b1448a44658436 0x12a61fe869703fe)) (q (w 0x227413f85d11621 0x17fc64d452f803a 0x12a4494852f11be 0x237c29789288953) (w 0x7600e889c8b5f 0x956001873104a9 0x237a317cccb0039 0x273447883dd16f2))) (q (q (w 0x1c3c19589528e1f 0x19dc4e688f10d06 0x17fc52b87fb1346 0x1182387c01d0baa) (w 0x167c52b88010f9e 0x333c2e885c10546 0x128438782351252 0x17fc00e849d0936)) (q (w 0x7a42bc8bac8547 0xd04209892517de 0x22d412085050d96 0xf2c09880cb004e) (w 0xe844a7897706fa 0x25743af87c51042 0x295c3fd8807100a 0xd4433b85070cd6)))) (q (q (q (w 0x237c13586610bfe 0x14bc66785d10b82 0x128415188cb1252 0x20f424e8491093e) (w 0x7425489011216 0x11861308a148547 0x1e42248c20911f9 0x7c4bf449b8dae)) (q (w 0x7de25581f6893f 0x3302254c6890771 0x1874381470f8402 0x117463086168e07) (w 0x1aa2233c01d08ce 0x232c63084670e0a 0x28448083f90896 0x2efc496801d0146))) (q (q (w 0x28646f82a308ba 0x28e15188db1259 0x2492151c8410811 0x15e4618445d8c5e) (w 0x2841d288f088cf 0x333c135845d08ce 0xf4c00e849d0942 0x2404494852f11be)) (q (w 0x17444d8401d8146 0x143409e801c8143 0x24a429788df08ba 0x740748866803b) (w 0x7433585ae803b 0x28e1b583ac803b 0xf3c20240e98262 0x156c2b08882874b))))) (q (q (q (q (w 0x1a44354445d8aca 0x128628b8b1c893b 0x11d62cb84750b35 0x14be3258baf0815) (w 0x21da2d7c5cf1401 0x18be47388e10aca 0x7fc297c3350a5d 0x24d448689308e0b)) (q (w 0x1c1612587048e63 0x1cc23c8c08d1261 0x51a3cac0e301ee 0x20ee068818d13aa) (w 0x20f630185cd1729 0x592420c5cd0b6d 0x191c41e484583d2 0x1cee361873a907b))) (q (q (w 0x289a433ca8f1269 0x244482489d8262 0x1c1433488b5920e 0x30b439d8bc89197) (w 0x19a4324875d0dbe 0x192c16080f71196 0x25541c042c181ee 0x192c12585cd0bfe)) (q (w 0x19a45d5473b8c8e 0x320449c42c18582 0x24d449880f70e76 0xb0633488cb0582) (w 0x24d449c86c31385 0x236e20783aa9197 0xb042d788cb120d 0x24d2382c6690e0a)))) (q (q (q (w 0x24433482c10b5e 0x1e541f685b68583 0x29ac6be873b0bfe 0xddc32386450582) (w 0xb06382828f0cd2 0x24d21f6c75906f9 0xb0404888a119e2 0x1b0c49c47058cd2)) (q (w 0x24d23acc5ff0e77 0x228c33487959996 0x1c1446fc2c11197 0x23c64b68c2c8e0b) (w 0x23f61978a1d16d5 0x1c1416086691695 0x1ff469780a49203 0x22e41b5827d0686))) (q (q (w 0x7fc2ee88fd096e 0x2d1c325890500be 0x17444ff827f1402 0x7433487051202) (w 0x335202fc7050a2e 0x2294289889f01ee 0x19a432486451142 0x17c38285070582)) (q (w 0x19a4500892e8583 0x1c1428b82c10ba2 0x191466a89368583 0x1c1428386690c92) (w 0x17c382851701ee 0x145c49a405f8582 0x17e02f88de8583 0x1c14334851711c5)))))) (q (q (q (q (q (w 0x2b5202fc05f0cd6 0x2d22325c5490a1e 0x3dc54a4705814e 0x1174164887291bf) (w 0x2c5eb48fd8aca 0x240600e8b29118e 0x16da485c1df09fd 0x241248ac24b0bfe)) (q (w 0xdf2490c8d70cda 0x74052492592aa 0x24a600e89f2814b 0x27aa496c01d143d) (w 0x745874953803a 0x5600e801492ab 0x2ad2154c01d0551 0x74463496d803a))) (q (q (w 0x4e00e8012918f 0x19c2005c01d0015 0x745034671803a 0x26c600e8aec92ef) (w 0x3720a8c01d02a1 0x741ba40dd803a 0x26e600e89e286eb 0xc3a224c01d0891)) (q (w 0x746bd430f803a 0x278e00e8b0893ab 0x302035c01d00d5 0x7415640c1803a) (w 0x78e0f184fc803b 0xab6128824b1119 0x2e5a4f5c56116c1 0x13c28049ef865e)))) (q (q (q (w 0x152447849f38096 0x280621c84ec91e3 0x9d2142c2851375 0x26dc1be47398e72) (w 0x24563238914936f 0x4c00a800b0f75 0xabe1b782ae940b 0x10de25d8511086d)) (q (w 0x6e40ea80bb0429 0x33fc15740bb836a 0x281e331827f0b8a 0x37606e804d13ad) (w 0x28362af856712b5 0x285600680050f75 0x170e2e487e70b85 0x1f9e334809110d5))) (q (q (w 0x19a449a4a1d80be 0x16fc1578a6e943f 0x145625d8515195a 0x287451dc5210119) (w 0x241c535852e943b 0x5f40f483771146 0x53c33b89b1089a 0x28744368a1f0a32)) (q (w 0x19a4435452f80be 0x53c28a8a1a943b 0x29bc2df8a988a2b 0x292e0fc8a908b7f) (w 0x2874526c52119e1 0x33c44364a55943e 0x17c52a851700be 0x2ad428c89da956b))))) (q (q (q (q (w 0x14be297805f14aa 0x238a52ac66b10b5 0x2a4c55ac66b0cd2 0x29562e7805f14aa) (w 0x2954549c66b11c9 0x81c0bf452f8a5e 0x2b3603480a494ab 0x295217bc1ef05ed)) (q (w 0x25c109406980d2 0x2bb62b28ce894ab 0x1f721bac61106e9 0x148450e4aef8026) (w 0x2bee3348936943b 0x228448a85ff11d5 0x19dc67885cb0cd2 0x289a475c6c315f6))) (q (q (w 0x2444754915829e 0xab42ff87f291d7 0x23ae475852e8fe7 0x17c47580911439) (w 0xdc17587f291d7 0xebc15783110062 0x236c20880e3014a 0x5ec1068205081e)) (q (w 0x19dc665844d02fa 0x26c40278915096e 0x2a4c49c8519029e 0x1b0c475886d143e) (w 0x1e3a297c52f00be 0x17e2978a8d00be 0x14be10682050149 0x24023c7cacb0d35)))) (q (q (q (w 0x81c0bb47f388de 0x2bba02ec11100ba 0x6ea475c00b002a 0x3f431a40818102) (w 0x24560c980e09203 0x1f1a3f2c05f0fc9 0xe2c08e8a1d8cd2 0x221a565c7e516b6)) (q (w 0x441424aef8cd2 0x2bf6334892e850b 0x382584c68d195d 0xdbc26181531216) (w 0x259c35989ae86df 0x7fc322850f0a92 0x176e60985da9217 0x2f82143c287074d))) (q (q (w 0xbda1d3ca5f13a2 0x15f45794b0f81d6 0x1b2c36786f31692 0xe14067835501fe) (w 0x1d7c3fd89a306fa 0x19f42a4869d100e 0xe9e12183a69623 0x2fa25a3c3291739)) (q (w 0x33e067835501fe 0x2e625a5c4b11201 0x1fba4c5cbe51316 0x1f1a5c2c1050222) (w 0x33f25c7c1050222 0x18745ab4b9d8262 0x2fdc4e88a5e974b 0x228430c889e93a3))))))) (q (q (q (q (q (q (w 0x2ebe34886a49757 0x100a5d8c1ef0b2d 0x2aa44b742f785ee 0x100c1248b0e9553) (w 0x2e62587ca5f12de 0x2e6447c4be79346 0x1bc1be4be9926e 0x11c2b8884680df)) (q (w 0x34c448945718086 0x301e4d187a90842 0x330a3a5c4950e95 0xf5c6364c138af2) (w 0x1be6a9806e9863 0x7ae0f581f50da9 0x170a0fac3331691 0xf2c30d83a90cc6))) (q (q (w 0x15e413f832b0d6e 0x317e06581028b87 0x1a2427980e911d1 0x1ea44d185c30c9e) (w 0x3a6482857904fe 0x2f5a2e1c579126d 0x28f4635c107022e 0x31b61b187fd0d22)) (q (w 0x24ca640c3290815 0xa2a04cc9370132 0xa2e1d883c30622 0xf0a643c55f0369) (w 0x2b32116c3b1045a 0x11c27b4acd8092 0x8b414544f78086 0x244c2bc84f0845b)))) (q (q (q (w 0x3532145c4210846 0xdac1e183a90622 0x250c52789788623 0x100c3bc877b1346) (w 0x252459544218652 0x2df41d54b2b9286 0x335a5bec36b0146 0x326e07e8c7d0ca2)) (q (w 0x5bc62c822718d9 0x31661b1838b0712 0x1f1a275c42b09d5 0x1fba650c25904c2) (w 0x1f62657c25904c2 0xfda65cc25904c2 0x24b252ac1d714aa 0xabc54c4bbf977e))) (q (q (w 0x15dc5ee4cc18cca 0x30c45548a5e97bb 0x25343af83a51836 0x1012554cb99102a) (w 0x2c3c202458d8b1a 0xd4c4a6875f0ee6 0x8b61b5822c961f 0x5da618c45d1109)) (q (w 0x14ac223858303b2 0x111e27f84e709d2 0x14ae0a789ad0976 0x330e2b289110d51) (w 0x254a667c57909e5 0x53c0bd8179017e 0x5ec03182ae92a7 0x5ee0a789b112a6))))) (q (q (q (q (w 0x29456683890259 0x24140822707ea 0x2df405183ab0022 0x4b61b5814f0ffa) (w 0x1ff45eb822f133d 0xdac0a784bb0146 0x33141d5422f8d22 0xabe0a784bb1982)) (q (w 0x7ac20281f50815 0xd5c5b141eb9836 0x7ae0f5806f80de 0x139a0fac5310789) (w 0x14c62648b091862 0x212c48b892703d5 0x2c3a566c75f129a 0x2e644674b0f879e))) (q (q (w 0x26442144b639182 0x9c260dc14f1362 0x131a508c2431422 0x14d633383c90a6a) (w 0x242d382291836 0x31b434883890022 0x45c2144c1b86c6 0x254c4d88991020e)) (q (w 0x27aa618c363029e 0x1ff45eb49eb8ab6 0x33061b586910182 0x2342662c14f1361) (w 0x11340be81e91522 0x5ec66284b701c6 0x5ee33b814f025a 0xc441f980690149)))) (q (q (q (w 0x2b1c0be4a919486 0x81c35f81310146 0x31ec052873f131a 0x290c18883cb07e6) (w 0xdac34888890ffa 0xcd42bc84b71202 0x24d455485090962 0x245c49388d11262)) (q (w 0x19dc2e5817b1096 0x50c29086770b9e 0x2cb20bdc5210cee 0x5ec56f42078022) (w 0x8bc157417b8a42 0x12ec2958cad0212 0x454661422f829e 0x1a4408a8a90855f))) (q (q (w 0x293a1f9c36b0ffa 0x1bc1be82130e0a 0x1444a1817f1716 0x2a8c40a877b01c6) (w 0x7e4566840b1426 0x245c4938a6b1112 0x84e2bc83351096 0x268c4a18a4f06f9)) (q (w 0x14ae20287790ef6 0x172c49a83f30425 0x25345fb421393b2 0x2e1c35fc81507e7) (w 0x84c25b83cf126a 0x148411785cf11a2 0x173c451817b13b2 0x5ec4b086c513b2)))))) (q (q (q (q (q (w 0x1484593867682f7 0x14d20bdc17b0427 0x445bc822b0452 0x306c6368691025a) (w 0x29540be412d86c6 0x33144d0817d889a 0x2692117c677029e 0xcd444f444d8a12)) (q (w 0x22240fc8407089a 0x2054409894d0f8a 0x8bc49a85790656 0x12dc34483cf0b9e) (w 0x5ec0178677025a 0xd8c558422f8a42 0x14d41178b268a6b 0x1b14290817b0cee))) (q (q (w 0x24920bdc5210cea 0xfda117c6510c9a 0x26c04e8d2d0146 0x2b5a1fbc04b009a) (w 0x276c0bd4705822a 0xb146a6417b8a42 0x130e26189149203 0x23561e983cf11a9)) (q (w 0x267a48ac4330b71 0x325c2e2492586ca 0x29560ca8c86934b 0x10fa548c1d707f1) (w 0x52c261449b8936 0x804067414b86e6 0x1d7c640837d070a 0x119c53640cf929a)))) (q (q (q (w 0xca412b44c38086 0x10c022839a94db 0x2aa658386b89547 0x13e24b5c96b1641) (w 0x3f44a744f983de 0x2b1e0718d6e9563 0x2b363448635096e 0xd943488c6b0715)) (q (w 0x52e082814a95af 0xa22583c0b10b39 0x19940fa42898222 0x7d658e8a0f03be) (w 0x1ae42b9861b0a59 0xe7c1358651149e 0x133c2dc452d8736 0x2cb613187ba899f))) (q (q (w 0x2c74296c1310a59 0x2c041cf4b8b8882 0x2e2a580c34f0cca 0x9c25c5c9a312ba) (w 0x93448a47838f06 0x13e627c879a922b 0x134607e84d10809 0x1132029c0530171)) (q (w 0x309c1ce40b98af2 0x1aec5878814889b 0x258c5904b0f8d12 0x239c2a48af3101a) (w 0x2cac26e89789837 0x12d457544dd9286 0x354c4318d7f18d7 0x1bcc58882390492))))) (q (q (q (q (w 0x200410087a11692 0x2364415869d135e 0x19f41ea83d711ba 0x22fa588c8e70a92) (w 0x2c465888c6d8cb6 0x4442cb81e90615 0x66c0f786f28617 0x102434386210402)) (q (w 0x25343e686bb0d7a 0x1ef43e487bf1346 0x6d41648a0c990f 0x4141b981930792) (w 0x165c18581e90fb6 0x2a4264bc6910182 0x319c1e481b50626 0xa243ed887f020a))) (q (q (w 0x184c308895b032a 0x321c64b85390d52 0x30434883350b9a 0x92c58788a9096e) (w 0x237446c882b0842 0x1e0c4544b0f905a 0x303c25b82630d12 0x44c1c8838b06ca)) (q (w 0x1e0e60d8b0f117e 0x1cf42e686030911 0x33c39a84dd0faa 0x325c10088a91692) (w 0x237446c882b0b2e 0x92c46a833507aa 0xb8450686a88913 0x1caa170c6910592)))) (q (q (q (w 0x27dc2ab86410d5e 0xf0c0c0834f166a 0x20c01e82e10782 0x134c3ed842f0862) (w 0x3fc26680510182 0x22a45de80e301d6 0x1f343968abd130a 0x1d7c3a180cf1292)) (q (w 0x1ef43e487bf0f86 0x237446c882b0912 0xf2c63383d507ae 0x235434885cd066a) (w 0x2ef4455403d8496 0x1d0c3e687c5130a 0xfec3f587e10fd2 0x151c29d86a90be2))) (q (q (w 0x20ac125803d0a72 0xf541eb88dd11b2 0x235434885cd066a 0x235458888d518da) (w 0xf6290817b0f06 0x1d0c20486251309 0xe02067c335129a 0x1aec527864d099e)) (q (w 0x26a2244c7cd1286 0x253406784090b26 0x13e2266c5cd066a 0x1dec2dc84090862) (w 0x122432686870c42 0x20545de86bb0d7a 0xcd42e684cd0faa 0x14246b144cf8032))))))))) (q (q (q (q (q (q (q (q (w 0x182201ec17b007a 0x13763a387970586 0x218c310861d0e9e 0x1d243bd80ff06aa) (w 0xcd41388a1116da 0x5ec2bc8d6289f3 0x5ec4708877007a 0x108404888ba807b)) (q (w 0x264c580462587a6 0x275430d83c30d7a 0xb242d282ef0bde 0x77c0c8800b0c22) (w 0x6ec0d985670abe 0x2a0c8c0830d22 0xa243098611032a 0x1a4418585390d52))) (q (q (w 0xa2604887ba83bf 0x2574067826f1041 0x640ef87bd0f92 0x574060814b0512) (w 0x244493430b87a6 0x1142e689c48b4b 0xc2c2f7c0430082 0x18941e983350b4a)) (q (w 0x1d9440784888617 0x4c42e688350ec6 0x1a4415688bb03ea 0x7bc1008cd88c4b) (w 0x16e4204841f0862 0x122432686870ef6 0x1f5440a86bb0d7a 0x92c2e68019099a)))) (q (q (q (w 0x3040a5815d0512 0x17bc1e985a5066a 0xc2c31283d3066a 0x4a144c3d30842) (w 0xc2e1b981931a8e 0x9b451288f50e99 0x261455f83d104de 0x25143b2898d1952)) (q (w 0x17346438c7b0e7e 0x12c41a883d3066a 0x208c45988b907a3 0xf4c21082ad115e) (w 0x173464381de8913 0xf4c48987c70496 0x3522266c3350182 0xf4420f8425180e))) (q (q (w 0xf4c266824b0b9a 0x130e261884687a3 0x248c609898f0d79 0x4a266c4950932) (w 0x6cc0da80850abe 0xf2416482c51522 0x4141b9819318ce 0x13341e881b38d22)) (q (w 0xd441e984890986 0x92c26787c687a3 0x244c45c80c10366 0xf442848923108e) (w 0x5ec0ae84210512 0x2342144c3d30a42 0xf342de43d18122 0x17341238603046e))))) (q (q (q (q (w 0x1e043e281de879b 0x3040d984030fae 0x10fc3c583cd114e 0x1f3c49f8c13027e) (w 0x31ec39f8765131a 0xf4446785090b9a 0x209c46288c91b1a 0x14840bd82890cb6)) (q (w 0x23420efc03d07a6 0x1afc35d4217842e 0x77c25b83d30d12 0x2b6c1fd41df807a) (w 0x33c49687eb0352 0x4c4137805d02ee 0x57463188211602 0x15dc24b857307a6))) (q (q (w 0x6419a86910afa 0x14cc379405d8222 0x2ee40cd89850c42 0x1f3436e8779101e) (w 0x1d8c3b3895d0eca 0x2854031805d0353 0x245c53580c10f76 0x125c6be88bb1096)) (q (w 0x2db41bb857d0aee 0x52c19a83d306a2 0x2afa02ec5210122 0x1c244a1814501d6) (w 0x1f54204819b0ef6 0x9bc0bb80cf03d2 0x57463188210262 0xcd42e6824b07a6)))) (q (q (q (w 0x92c2e680630352 0x6cc5c787c70032 0x211c48988b90182 0x14840bd833500ba) (w 0x15e42be8577092e 0x1761e9835116da 0x2072067c6610631 0x29241dc83b701a2)) (q (w 0x25743b688ed1546 0x18743bc82390492 0x2db45fb89d113d2 0x1ae434483d306a2) (w 0x1a240d4c57b102a 0xf4c02e8289896e 0x233a02ec1df007a 0x15e432d83cd87a2))) (q (q (w 0x23421e8c05d03be 0x4c46598573163a 0x15cc1e98a491602 0x34e401684288913) (w 0x32cc1c8817f06ce 0x17345cd402d8226 0xb441388c5137a 0x7a4100858f0c3a)) (q (w 0x1de440784090d72 0x1d9c4ae87650e5a 0x125c2b985b30912 0x27a419a857d0aee) (w 0x12dc1ac83d30d12 0xb40468934805b 0x77c02e83d10af2 0x317a016c03d0a42)))))) (q (q (q (q (q (w 0x250c4108abf04da 0x10243bc877b12ba 0x640c881e912be 0x3045c287ef000a) (w 0x5740a58b6d116e 0xcd41a8890f1086 0xf4c32d88cd1262 0x7a45118abe80bb)) (q (w 0x4fc13681770206 0x57463188210262 0x32c4321410387a6 0x9bc29981ef0d0e) (w 0xa8420486bb0b26 0x203c63d8bbd1952 0x1f3436e872d0ef2 0x1d8c3b3895d0eca))) (q (q (w 0x1fbc00c80630206 0x22dc06081b3170a 0x24bc12585cd16da 0x14840bd833500ba) (w 0x247c487884307a6 0xb432d88cd06a2 0x33c27e405d807a 0x22dc06084410b9e)) (q (w 0xd441e9893116da 0x15e4497865b119a 0x14840bd805d0ae6 0x1de202ec02d007a) (w 0xf4c5fb80cf9716 0x2e642b9892f1262 0x1a241f988150d76 0x1484016805d096e)))) (q (q (q (w 0xb6578803d07a6 0xb4290808d1111 0xf608b8524805b 0x1f6a02ec08d11c9) (w 0x148402e41038452 0x7740cc405d82f6 0xf0c1e484c10297 0xe2411582290cce)) (q (w 0x5de348836515ae 0x323c295829115c5 0x6461e981f906a2 0x1620efc217119d) (w 0x107c010879b0dd2 0x38c11a84d90542 0x77c1b2838b0712 0x1294098826b096e))) (q (q (w 0x193c34486870956 0xe7424c861d0c62 0x1aec05c8599073e 0x1cfc3e28a4f0d7a) (w 0x1e044ae89a31292 0x10243bc877b0efa 0xf4c0fc815d066a 0x1663c881910a96)) (q (w 0x233c6c680cf0811 0x8ca067c3d311a2 0x12ac4fb85df04de 0x15f42bb893d0b3a) (w 0x2cb41c441919546 0x190c30188bb1682 0x245c5db81910b16 0x15cc2d98b010b9e))))) (q (q (q (q (w 0x268c4ae86770b96 0x1f143bf872d0ef2 0xf4c19a84090f02 0x173c49a419183f2) (w 0x15e433b854b0322 0xf4c0fc84d1019e 0x1e4402c85790ae6 0xb6290802d00ba)) (q (w 0x51202cc0eb167d 0x112a02ec4b1096a 0x3362067cc631672 0x64635e86bb0d0e) (w 0x77e66c8cb50d71 0x7e44e3864f1599 0x50c33b42178a96 0xb61098521005a))) (q (q (w 0x50e0bb801115ad 0x5de50784410a59 0x8ce0fc855112d5 0x267a148cb5109fd) (w 0x92c29542a186e2 0x31a41a78b0887a3 0x38c4a1890d06fa 0xcd42058a130ef6)) (q (w 0x7e425d824b11ca 0xa821f9ca3910ee 0xec539444b8b4e 0x11741b987b7006a) (w 0x112c48684e90a62 0x4643db40358976 0x222422580350212 0xd651c84bb10e6)))) (q (q (q (w 0x4c407184470a01 0x25744a18c63129e 0x7e420287790ef6 0xa22223c3d30976) (w 0xf4c5b68447006a 0x148401683f306a2 0x3634204403582f6 0x2342144c87503f2)) (q (w 0x1de44ae89a302ee 0xd445f83d30512 0x148451c84bb02f6 0xd9c2134035805a) (w 0xe444d3838b0076 0x12ec4f9811b09d2 0xb4290803502ef 0x6cc21c842a806b))) (q (q (w 0x6ce3828aed0892 0x238c2bc81f907a1 0x12f4309837487a3 0x1c1415781b31222) (w 0xf4443b862f022a 0x1a5c26484211152 0x238c2bc882d06ee 0x1b64242861686eb)) (q (w 0x15940d986650d52 0x1a44416870515da 0x1e5c2f888f287a3 0x14e429f854f0d52) (w 0x1bc5a484ab0b32 0x1a4446e88d91056 0xcd44a181f911aa 0x1dfc3c0872d0f8a))))))) (q (q (q (q (q (q (w 0x21dc0fc8a890ef6 0xdd41e588d507a2 0x14840bd88e30af2 0x31ea037c035005a) (w 0x1f3c4a687e30506 0xab42e685bd0faa 0x208c45788b3066a 0x184423742839172)) (q (w 0x121438284bd0366 0x2bb434885650d52 0x6cc5b682828367 0x159421786a90be2) (w 0x1a441a883d315da 0x15e4156852a8507 0x2db443988b903f2 0xf221bac35107a6))) (q (q (w 0x220a0a5c3c30296 0x23f416486a90c26 0x199425e84bf0296 0x29843db43d18d22) (w 0x112c22e8b0906e6 0x4243db43f387a2 0x112c1f984e7194a 0x2f921e8c88907a2)) (q (w 0x2db41ba83d11aea 0xa0e141835107a6 0x12dc34483d30351 0x14840bd806f0506) (w 0x35ba037c035005a 0xc5c52c41a98236 0x179c1e481dd07f2 0x121430b88d10db2)))) (q (q (q (w 0x198433286a9062a 0x1c1457685650366 0x14a141c1a90d22 0x33643cb86cf00e6) (w 0x5044fb85990a9e 0x188419a826d027e 0xe741cf86850d0e 0x1f14527832b0d7a)) (q (w 0x1e040fc895d1346 0xa2443a87790efe 0x23242bc83d30506 0x233c45f8827118a) (w 0x2fcc15740538352 0x20544a68be1114e 0x199425e8cb316c6 0x24d2039c4b70e0a))) (q (q (w 0x25345f042839476 0x2e644c5881510e6 0x98c3e342898506 0x46c50b8391134e) (w 0x98c3db42af919e 0x46c50b8391134e 0xa24157898b10ea 0x14c25b88d500e6)) (q (w 0xb4290817b00de 0x111c4474035806a 0x14e51c817710e2 0x24ec3bd82ad1991) (w 0x22441a881b3111a 0x7a40c081b480df 0x25343b983a50772 0x12dc3448b99102a))))) (q (q (q (q (w 0xf4c08a856500de 0x1662037c89106a2 0x24643cb854f094e 0x253c10d80270d9e) (w 0x1a1434383051586 0xcac35e813f0282 0x268c4a187c518c6 0x1de43bd878112ba)) (q (w 0x21c40fc8be515c6 0x207c44b889b00de 0x1be2bc889107a6 0x21c438286651965) (w 0x223c0d484b71316 0x148402988a100de 0xd444883d3005a 0xb62908adf02f6))) (q (q (w 0x20d201ac5a90541 0x14e4ae89a315fe 0x253a016c02d0425 0x1f44574406f92e2) (w 0x1ce2ff85cd0d32 0x50643b8b5b1abd 0x5ee29089db0059 0x6a62bc85091695)) (q (w 0x6ce24c84970d79 0x86e52f88091731 0x40418280291551 0x1c243868707078e) (w 0x4060d980cb028a 0x1ae43868305078d 0x40426a864f00ba 0x2dc2ce405d8366)))) (q (q (q (w 0x31aa080c2010812 0xbf4249428981d6 0x297a150c4090b3a 0xab634483a505ee) (w 0x1aea157c57d1761 0x318c1dc873716de 0xf4c4ae876d1346 0xe7a17bc68906a2)) (q (w 0x221a02ec39d00ba 0x332c48243759996 0x1d7c3b982ac874b 0x7741fc42ad929a) (w 0x11844e987c687a3 0x134a1f9c8cf13c2 0x111e3e787a1193e 0x315c564802909a5))) (q (q (w 0xbf402e86f30cae 0x25745518a630202 0x1ae40d98807129a 0xf4c33e87fb1346) (w 0xabc40087a1181a 0x152459088050f8a 0x25342c68af28053 0x1763fd88071346)) (q (w 0x2b7a080c4471001 0x7642c144498a32 0xbb41a180868897 0x117630882c914e6) (w 0x1192242c4bd194d 0x101441080b305f2 0x9c41a80cb0806 0x210c46f8816804f)))))) (q (q (q (q (q (w 0x29fc43040cb8086 0x108e211841f121e 0x119634385770d75 0x1f7430882c9162d) (w 0x159c2af830b11d6 0x122634b830f0d22 0x16c0458b4d11e9 0x10cc36586e50e12)) (q (w 0x195c1aa835714fe 0x15f431183c6894f 0x1b4c34286bb0d72 0xf1e23285590f72) (w 0xa22150c2a10d71 0x13060a3828986ae 0x1672261c9431aa9 0xf02266c2af0926))) (q (q (w 0x1fc171821503ae 0x75e0ca8a550372 0x1aa4309861111d6 0x276c42a44cf8d22) (w 0xb8c40587dc89a3 0x23ac0ca81b70106 0xc3c35486130c22 0x1aa2171c6910d2e)) (q (w 0x135227ec5670c26 0x1dec4d189490a6e 0x1f04266452d8ef2 0x148c29b84d50f42) (w 0x1641578956899b 0x203440989490f8a 0x32ec2048339099a 0x2d7c43540598a5a)))) (q (q (q (w 0x10fc10a8c13017e 0x33643c581bd10da 0x190c31e87850946 0x10bc2d88a5b176e) (w 0x2524396853709ae 0x1dec3bf87a91346 0x218443284090ef2 0x133629181e9102e)) (q (w 0x6f410a80bf0565 0x219443685d103be 0xce418f881710c2 0x168438042b3864e) (w 0x14b665a89bd19b2 0x6f410a80bf12f5 0xad4159880d0a5a 0xc7c19c832705d6))) (q (q (w 0x219402c8547099a 0x8d442b881710c2 0x148c0f482530482 0x11cc2eb879680b3) (w 0x157c2ce84d311d6 0x218443285390ace 0x188416182d6817f 0x1aa42f8832f0c3a)) (q (w 0x218c35c8747017e 0xdf4328865706aa 0x1d3c4a189490f8a 0x1dec3c085771346) (w 0x2184202852b0ef2 0x2fe34883b3102e 0xdf44318a71132d 0xcbc49d877b1286))))) (q (q (q (q (w 0x2fc0f78201037b 0x3fc40b886110ca 0x2e9205fc85704a2 0xd5c4cb824f0dae) (w 0x2cac1bf838506aa 0x205c4308865017e 0x24ec3bd8943065e 0x33c442a40bf90ae)) (q (w 0x293c2bb886d09f2 0x205c430886506fa 0x1dec4a187791346 0x90c26841ef9276) (w 0x215c05f850703de 0x332c42a40bf8766 0x6a4508886b03df 0x2fc429824f95ca))) (q (q (w 0x216a05fc17b10ae 0x21ac17b861b09f6 0x21b44d18b870d72 0x2154344893b0ef2) (w 0x186c27d42b3874e 0x2172175c6b910da 0x215c12780bf0566 0x2f9c17b40bf82f6)) (q (w 0xc140018738849f 0x3fc0758355132e 0x1cfc1c2837d1952 0x1dec3be8d771286) (w 0x21545928553066a 0x2b9a001c81710c2 0x16442d865105d6 0x250c1c2894f06fe)))) (q (q (q (w 0x10143bc877b1346 0x7a40d781a711d6 0xb8c2f8861101c6 0xc244849d099e) (w 0x2fc34882d309fa 0x11f43cd400382f6 0x136436b85770c3a 0xd541ab8a4f0d72)) (q (w 0xdfc01186510cae 0x250c4a481a5070a 0x1de43bd89a30e4a 0x2b940fc854b17ca) (w 0x2184432800310a6 0x216a001c17b102e 0x21544d1824f05d6 0x297c4e8886b0eaa))) (q (q (w 0x21aa011c6890436 0x1663448b8705d6 0x257a05fc3530559 0x1b5442d82010672) (w 0x1cdc3458059028a 0x1c3405f8815170e 0x3fc07586d10d9e 0x2fe40b886110ca)) (q (w 0x268c127805910b5 0x90405f896f0eaa 0x292a011c023164a 0x2174011805995ca) (w 0x1baa001c17b0006 0x1d6c3a882d50c12 0xf5c5a4886312f2 0x8e121832f07aa)))))))) (q (q (q (q (q (q (w 0x18241be85f717d9 0x2cd43a7894305ae 0x8c38787790ef6 0x292011c243065e) (w 0x7a400e88eb0102 0x2d1c00782cf0596 0x6407f812b0fba 0x218443283770046)) (q (w 0x6041e182b5102e 0x6546338a43033a 0x216c1b583cb078a 0x21b200ec69107a6) (w 0x7442a83a904fe 0x216c1e784b706d6 0x7642b83cb07a6 0x68c392877b1515))) (q (q (w 0x2b940fc80238a96 0x60442b801d10a6 0x216c1b583cb078a 0xf3c25b869107a6) (w 0x13f40ca88ea803b 0x7ac0f740818d22 0x1c9c39289450ef6 0x6a42a581a310d6)) (q (w 0x2044298ae503f2 0xf140c0801d1652 0xf2c40b886110ca 0xf3c25b836b0d22) (w 0x5ec00183d310b6 0x762be8cd88007 0x15f45e040818d72 0x2fe65d840903be)))) (q (q (q (w 0x3ae19385871979 0x3fe2e8827f04d1 0x33640ef80eb0321 0x151c252859c81d7) (w 0x51621884da8257 0x2a542be802b14b9 0x29fc53384230196 0x252438a832b0d76)) (q (w 0xd541ab89a31286 0x1df4328865706a2 0x10145a987790ef6 0x68e0ff850f01ee) (w 0x1c020d7c00302f6 0x19543548cd90be2 0x14e42a38b570ca2 0x2eec4a184c30702))) (q (q (w 0x332c0ac41eb9292 0x7ac125888d0756 0xdac1e18a43056a 0x3dc45988a90df6) (w 0x12dc3488c670a1e 0x26f20acc1ff0bba 0x2a7c2f882b50e02 0x19543548cd90786)) (q (w 0x14e42a3834f0ca2 0x250c34884c30702 0x1fca0f5c9491776 0xdac59483c5032a) (w 0x7be34884fd0182 0x1b3c29685471ad9 0x1bcc3a28bfd057e 0xf541eb850f1692))))) (q (q (q (q (w 0x6412088dd1292 0x3040f581ef0fb6 0xf541eb83d302b2 0x143c07b89491776) (w 0x12dc1e5869118ce 0xea20acc1ff0bba 0x14e435486d918ca 0x2a546328ba683d7)) (q (w 0x1f2433386e10bda 0x143c26a859d095e 0xdac1e181eb03fe 0x252434880f71152) (w 0x80630e870083d7 0xf0c3cb85f1056a 0x194432a88630d52 0xe0429c8547069e))) (q (q (w 0x2eec4a186910986 0x76444c421b9292 0xf140db8665042a 0x29cc506895b032a) (w 0x64041821b046a 0x30427e81ef0fb6 0x23c05384ab03d6 0x108c1e980f702b2)) (q (w 0x319c0bd850f1292 0x12dc0d783cb0d22 0x56600181ff0bba 0x56441581ef1045) (w 0xc0ff85dd096e 0x5660d783d30796 0x6de1d58ccb01b5 0x25fa0f5cb431151)))) (q (q (q (w 0x2edc41b421b8b9a 0x86e37d821b07f6 0x299a127cb4310ed 0xc4a1815904a2) (w 0x1f6c00c897e82b3 0x4c40f580c103de 0x2a540b58bd1066a 0x1efc5cb870f13de)) (q (w 0x319c0ac877b0e26 0x12dc348850f01ee 0xf2c00181ff0bba 0x6bc1ea83d707a6) (w 0x218c100879682b3 0x29fc2f882b50056 0x1aa440d88810786 0xd3c32886550cae))) (q (q (w 0x2eec29c854b0a8e 0x2cac5b58a670846 0x143c07b89431292 0x152c260402b8d22) (w 0x4c4385824f0352 0x32c54a8bd11692 0x1dec38987bf0e1e 0x3dc0bd81590056)) (q (w 0x7fc2ee84b70a1e 0xf5c1e983cb0006 0xcd4253402b835e 0x7fc287840b16d6) (w 0x5ac211894907a6 0x25243e280cb152a 0x204c4a6875f0dc2 0x5ec0158815101a)))))) (q (q (q (w 0xc0ff850f01ee 0x157c6ae4003835e 0x184416482ec8057 0x1e9c3af879e8197) (w 0xd542bb84dc82b3 0x18845b6842119ca 0x210c12187490c3a 0x1d3c686891f121e)) (q (w 0x22dc4f7877b1286 0x8d407f89308353 0x15f40de40ff86fa 0x210c07f8379149e) (w 0x1de44d1891f121e 0x22dc4f7877b1286 0x29f413f893081ff 0x34340ff8a7701fe))) (q (q (w 0x9f44e580a707fe 0xdac52181a9113e 0xecc0bd800310d2 0x35dc44f40ff8d22) (w 0x33c49841a991c2 0x25741a88ab7125e 0x238443489ef0ef2 0x5ec00188b701fe)) (w 0x13ec1d3889e819f 0x268c5c3892f1262 0x7fc9ef0ef2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,76472380374868553496010805),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1134996176338190460),(14,33551196781045716747419654),(17,25692071946220029568303124),(19,29233489522750069109102477161628479718023365828614),(20,20771580976375983366819910748496691224),(21,9335038892430503157900),(22,105564391809142),(23,100617461932185),(26,1139539912435392675),(30,99517413400709),(41,8377170021392622155670277241364533),(44,7822104070134297960477),(45,1188972292932182020),(46,14056981998997258903614),(47,974901),(51,6235720156976914792593),(52,972863841443676305),(53,8523364142088851890310),(55,209460656513044),(57,4612235508164025819177),(58,90673421170501635002310673),(64,63473111544883943015270344139579981830),(70,1892568),(72,1892567),(76,846827157093997124515338584086),(80,127007888580761),(81,102816619479190),(82,95668115996806),(92,1585314903295008797),(93,66498004335678723170951316),(95,285878492840028456215836358755813964301387393851850758),(96,102815948365981),(98,84628054283725385901482004),(99,62870636635070970534658181),(101,9335110950025614958756),(102,90678180443985650374705164),(103,42041135712959437348752875946951295029),(105,129660319644891343849947155),(109,117658147291287),(110,869297544702009501),(111,11400479697453019504660),(116,8377207159290905454135831952031808),(117,285857116014669472479516653965183988998942845227368454),(118,84628054184646193965113349),(124,10293760625823426658370),(127,39548833198548665592035209884650020889),(128,115154169229392900088430628),(129,6715385049086065410102),(148,954862087519273109),(149,1585315453050920992),(150,626462949694923370075021181081),(151,16980123801),(160,819754648990040092),(161,76472491032849636998193286),(162,12544200349672429690900),(163,10256777044239291965458),(165,75565907348601459046580370),(168,869295345074593936),(170,13577290084189758423057),(171,819742003801809042),(172,1535757713060167700),(173,534854781218009700555769921681),(175,106398091230326383329320985),(187,972895731307683993),(189,12886155382),(190,4726336287898954428900365760143510),(200,7748172650856770415007377922326534),(203,8080516166485946712196),(205,973128469113582736099789783076),(209,524932520191961035567937265689),(212,524941588980278049058075353136),(217,25636233278),(219,7010587004609315954840),(225,1720442135783940127),(230,130857387704535),(231,4259943248836577173884191713515345118100791302),(232,130869688240410236721250326),(235,42041642842533842985056588235929747604),(237,761197407266439254),(239,519971064593741805627966410932169499344902),(241,534855084482612888824553070738),(247,9334908288042853048477),(248,2398315446753187569689),(250,9224412487130384130198),(251,1585317652275109905),(253,1441187617638129681),(259,954862087989067925),(264,105563922071704),(265,12886155328),(267,448169961001370540432347873309),(269,500910599504765370200480624180280139235332),(271,19647221532258393701711897),(273,68627764261104864486028861264128925722),(274,9297974263098257735804),(278,75566350083974975632769174),(279,554002134774226980),(281,68723839320093),(283,89464347821974261319671843),(290,89464347790447414392070149),(298,1338767792904755849467804898082820),(299,562985691710357549),(303,127005875314844),(312,1441187619047579689),(313,3210116310531607568404),(314,1324087980348203042),(317,842266049990860924),(318,102816619552937),(321,14362550358),(322,8523359632991330787480),(323,8523238035801391882390),(324,414379549934395411),(325,1540348728224448579),(326,15385147566806519717908),(328,93699942347398219186004023),(329,421996660355358394052522362193109764456468),(336,285878492840033905386086238371037260448097287232798726),(337,33249297322493342369841184),(340,6899906537418279641241),(341,138549807513686),(343,1585317652275404831),(352,15436816470),(368,626454183875863462598004678710),(389,75565907425167600715538579),(391,842268249014116476),(392,9224407969235226517672),(394,1126031314388476082),(396,70126220951332925597876386),(405,210014908899390),(419,138553968820393),(421,4612172455571024486425),(439,972895729294147731),(442,92919202234396),(445,89464347758918368374235141),(461,1396149973036613654),(465,1603350192525221893),(466,105564458369088),(474,1053962173800874068),(479,90673421260580225223573545),(480,104466155389082),(483,4259611132581341215429352212190446756137402374),(486,12080300084),(488,864796144030826651),(492,102763306745121806009704468),(493,11437512782895235981337),(499,1582186424452580546205703156662278),(502,563000534513369124),(505,963863239258193972),(507,12886401159),(509,61146678563862056414270676876946292742),(511,1384537),(512,1582191373794258791633498526580740),(518,11400650838089365364756),(526,89070240825411),(529,12544740816812287483957),(531,887298196832829572),(532,109412279795844),(533,950348591616016516),(534,1022406185653944452),(538,1459212463857246212),(539,118211795853469),(541,116561924366468),(543,2670663),(545,15436792007),(547,127243427425539191835492388),(548,138552895078553),(549,14967062689),(550,115463853286008019436888102),(553,1044949476048150661),(555,14227783764),(557,1441187619047604249),(558,5132031523204453407833167720841348),(559,923326993851793540),(560,99517144965253),(562,210014640496702),(563,11474406286987721424918),(564,986377388634980484),(565,1058434982672908420),(567,128657491853447),(570,1585318751787130912),(573,12544182333624451440660),(575,119697676230361338299924546),(576,8560262144282265190532),(577,7822243745500931227794),(578,1139531116745236628),(579,108312365498509),(581,117110270763165),(582,170428262178854),(584,7121298991500185804953),(585,63473030345916654082731926474348281862),(589,2619734914735068463108),(590,139104060407995),(591,23575750763104378258849801),(592,127008492937366),(596,1414164371814629402),(598,14027423888),(603,1523770),(609,126033911292098154030465044),(611,981902380739747986),(623,1153060607123480733),(629,66498779121444518171295876),(634,846786653429897556466059370521),(635,12618104422856315822087),(637,1071983719337091241),(638,1139548158436941981),(645,4612235505416387403801),(650,8523368657785120546969),(658,99517413359749),(659,3023145),(660,124826092304153396034289690),(661,3468280653921592311840),(662,567608934427678459367997654153998637334534),(663,869290396399902854),(666,117110270763161),(667,115461640136146265840443454),(670,940872211666741304449921318918),(673,3122224120148755144278218918196238449356472324),(681,175926223028265),(683,245139331487481008941919420420),(694,138553297895580),(696,12618536781614682906631),(698,262472003526792244405626601478),(705,14967062686),(706,14967029918),(725,128658297348258),(727,1892565),(735,576949881743031782161245421721),(737,138552827412575),(749,3501383072076922303766703468608220092350824471),(751,63473111515171870398592823145930031110),(752,124826092376219787239112746),(756,25502392349),(757,869294795788623926),(765,1603340298195673129),(766,208915598762029),(770,2535571098588731946571302363709446),(772,90672277562447655231373353),(778,16913375404),(780,8389320789),(783,13577290085840837795881),(787,16040935654),(788,16040935598),(789,20737663098),(794,28413003770751811152224276),(805,4612235504316674416660),(812,99517413433477),(824,9445602261084298018950),(837,210014640234543),(862,210014103650366),(867,1950094376940470297),(868,14352044320389790793794),(869,14499438098204019703812),(870,1825580282690812405835944039596036),(871,14647012050793696116740),(874,14610172612439680614406),(875,15089733908562725355524),(876,1067482317055287474),(877,28413151353713248679755801),(878,3481897),(879,3514709),(880,3547417),(883,3252489),(884,3350793),(885,1582216129874555527191914881269764),(886,3219725),(888,14351918195407746891782),(889,14462598659850004201478),(890,1932066781808173068),(891,4612235504314728464413),(892,126033542186047456325828627),(893,15089787958356128956422),(894,94912114086816707875545129),(895,129661795582611912733114394),(897,15680281961188467425322),(901,3252503),(906,3449113),(907,32644834448701628178677777),(908,3514649),(909,25502392442),(910,3219739),(911,1126004372998037667),(912,25692072009283068466741268),(913,3350811),(914,3416349),(916,3547421),(917,15385134061506068627506),(918,3481969),(919,3514711),(920,1035948870507085908),(923,210014640234527),(925,141302680789116),(927,3449129),(928,257507548283359593711190442004),(929,3547433),(930,3219755),(933,319780864324141062),(935,3416365),(936,3481901),(937,3547437),(939,37783433354946639397421081),(940,141302680789101),(943,3547445),(944,2393542229418190853983397860261896),(949,3547447),(950,3383611),(951,3416379),(954,262470492258846274375257702404),(955,89070240825351),(962,14499618272979467206722),(963,1585317102519320605),(964,3252549),(966,3252551),(967,4612235516962535129124),(969,990910679573217485),(970,15436423254),(971,14610298737421724516418),(972,104465886945443),(975,1387138925356941332),(976,3449173),(978,187475122028636),(980,3383639),(982,14429650968),(984,774708206148550700),(986,756693807639068712),(987,729668911339962396),(989,126454710026372),(994,3514721),(995,963859390498111574),(998,3416421),(999,3449189),(1004,864780198695960640),(1005,819744202422255670),(1006,729666712316706840),(1010,14362771575),(1011,127003794530328),(1014,15237560108916392214578),(1015,954852191243370580),(1016,12617996332616766644249),(1018,15637839924),(1019,65893984305373307922112576),(1020,15436816583),(1022,12282380423),(1023,9445872497405522714708),(1040,11437512784544503603238),(1042,10330573015088665640980),(1047,1878069769794691092),(1048,17181343796),(1053,27204004024520708905459735),(1054,195721056067625),(1056,1603340847548801060),(1058,10330901809197545078804),(1073,14647012061241271173124),(1075,17181753430),(1084,9445872497403776942124),(1087,986391134744920196),(1089,1053962173263609884),(1097,23576599340355015929888777),(1100,8191345281055680061597),(1102,106115422937111),(1112,35666447904377508301316118),(1114,12885606464),(1123,8043699254927503499411),(1125,15436013608),(1130,102266795728959),(1133,9482495749232052674710),(1142,1860053724232704050),(1143,562998337637621785),(1144,37783433354946641343488020),(1146,1585318751786639369),(1152,8486344542155944820903),(1157,563015380067950617),(1158,120960709206164),(1162,13134550208724221632517),(1166,27808540838399007952896008),(1168,963875885588340800),(1170,1139534964633067701),(1172,869299743993495686),(1182,1585315452513681437),(1184,99517749108905),(1185,3416373),(1186,3449141),(1187,2150158270771006118228631549427716),(1188,3416405),(1189,106179065807071620372715647736749119029252),(1190,3547457),(1191,169328482099220),(1192,3481957),(1193,7969961814379671527572),(1194,869299743725060230),(1196,25942680003081725013854013281011702741382419578886),(1198,3383607),(1200,17181614233),(1201,3416445),(1202,3121473),(1203,4612235504315533869081),(1204,2924865),(1206,869292046472691846),(1207,169328750534676),(1208,3121461),(1209,1657385142991585325),(1210,12148162581),(1211,869290396399935622),(1212,1387137825644060713),(1214,65590978024156064744931474),(1215,23575750763100529028571140),(1216,1711436586065502237),(1217,187470289715220),(1219,11400484171913575448596),(1220,122060220833990),(1221,391848905870368797),(1222,3449175),(1223,3137879),(1224,127005875265686),(1226,1139548160517644445),(1228,1441187617638162457),(1229,1585317652275585056),(1230,100065961246871),(1231,1139534964633067698),(1232,104465887043734),(1233,3383679),(1234,70126220951332925597876389),(1235,14295670931),(1237,4612235518062046650416),(1238,972895731307823254),(1239,4612235509265148346400),(1240,972895730301067414),(1241,1445706063827042336),(1242,4612235516959917473817),(1243,4612172464365305741348),(1244,9334921796641772249222),(1245,7896030720147173081234),(1246,2150158270771006118235229424582662),(1247,2393542229418190921537392270819348),(1248,14093861976346131390519),(1249,17181630677),(1251,36876591353236533696512032),(1252,1157524068602740788),(1253,954858789118541908),(1254,12550840484),(1255,6287740115727599337909132443385860),(1257,12147957907),(1259,106115422937254),(1260,1900697),(1261,1769641),(1262,1384601),(1263,12148048035),(1264,12148088995),(1265,869292046204256390),(1266,37783433354926297895436300),(1267,28412966787180675398500377),(1269,9335106465120168443968),(1270,1049434381964599461),(1271,175926222888985),(1272,869295345141883030),(1273,118761685926023),(1274,8560262136582059917444),(1275,32039854998548797636984838),(1276,6494042136800291741832),(1277,1950087779065298964),(1278,100616656674966),(1279,16980443329),(1280,990910679572709509),(1281,1745065),(1282,128658297274572),(1283,8560329682332482404521),(1284,208915598639163),(1285,208915598884909),(1289,2398315446753187594260),(1291,99517413482644),(1292,16980312257),(1293,1900759),(1294,963859390498111607),(1295,15436791927),(1296,1535756613347213332),(1299,106115422937238),(1300,1585335794015608849),(1301,117110539198621),(1302,3137917),(1303,563009333357928503),(1304,1022438076189417620),(1305,68723839262761),(1306,8377209640310172862094757023375442),(1307,9335025397028340605076),(1309,1892505),(1310,12282405012),(1311,1126002723462176941),(1312,1040453574143393942),(1313,9224214310602354712733),(1314,3247018816874068811796),(1315,1878069770264682516),(1316,170428262178838),(1318,15503532185),(1319,210013029646387),(1320,1414164371814629418),(1321,837765198806908986),(1323,25502392428),(1324,130857387704486),(1325,1657384043480096785),(1327,169328750534692),(1328,972894631594500229),(1330,9335016377732713341080),(1331,1387155418031357977),(1332,57430876315712655801376914),(1333,126455917125669),(1334,562985691710332969),(1335,968374537145335961),(1337,9335110950025413558412),(1338,114861087508179586827124772),(1339,26598766346968594762637317),(1340,1265547233580154912),(1341,217897094246408121622296969236),(1343,102761941677051505598177305),(1344,968378385771675801),(1345,139104060408001),(1346,175926222913565),(1347,17181630617),(1350,2097305),(1351,2097367),(1353,15436529783),(1354,10330559522981481201684),(1355,1053969871657517254),(1356,7969961829224420925593),(1357,2793753),(1358,118210856222784),(1359,210014909153359),(1360,257511175503540295367609548808),(1362,1040432131183288470),(1363,12544457057050414456914),(1365,1040435979809603753),(1366,17181761752),(1367,117110136520861),(1368,1387155418165714973),(1369,12986922207441122992153),(1370,14362787959),(1371,11437373172956055093273),(1372,4612235516962534981680),(1373,10921224649951651635208),(1374,841892317396766186440424194068),(1375,1387138925356982292),(1376,1582191373794443236556237485244420),(1377,169328482099236),(1378,12544339963460102823956),(1379,12550840341),(1381,963868187665080439),(1383,1657384043479703561),(1384,963857191877664917),(1385,1058452027855003802),(1386,37783433282890696774795284),(1388,11437512780696078565398),(1390,26598323611591230288461832),(1391,16913203392),(1392,3136185210800812793864),(1395,117661972496473),(1397,27808540860944495759736852),(1399,117658214129692),(1401,1720443785051881534),(1402,1891580571160510556),(1403,12618104421207048380486),(1404,1044931881915957393),(1405,138552827412599),(1406,117661972226132),(1409,1744450644276205706123557501714436),(1410,10330573020586223763473),(1411,12986922207437901668361),(1412,1139539913844867250),(1413,130857454854279),(1414,1044953874766020677),(1417,12544200349122673451028),(1418,8634071639123922493494),(1420,1040453574210543826),(1421,119988322805680797674160132),(1422,1040453574210543766),(1423,11437733491713040113714),(1424,25502392412),(1425,619035913110464153746670846098),(1427,15637938240),(1429,15384998937023700443156),(1431,968378385771675807),(1432,972895731106496607),(1433,7896071203610115440665),(1434,227055258738714),(1435,175926223028249),(1437,1071984270166999255),(1438,114860497212360430954651668),(1440,12148121763),(1442,31435318319780686702387225),(1443,2398315445104255696916),(1444,14610172622887255670790),(1447,32040039443471536595533830),(1450,16913342588),(1451,15053020596840490975298),(1452,1139515171880214682),(1453,12147990675),(1454,1657439569086054448),(1456,1053962173263904832),(1457,14094276344901016231988),(1458,36876296205329155253485638),(1459,1022439175701061830),(1460,1053962173263806516),(1461,1387155418031472665),(1464,6288022381773588224325912562647063),(1465,127008760971375),(1466,12148162597),(1467,111229698818212720385261616),(1468,12282405028),(1469,1531270608053313561),(1470,8486344547653301584022),(1471,12282404901),(1472,7084373982552615551020),(1473,55315034770411434879033369),(1475,210012559884347),(1476,69519986951421555606069398),(1477,1022608296107134116353488175159),(1478,2393557092557860895820887300947988),(1480,1878047779360841753),(1481,7896030720147173081237),(1482,13134568226422138445865),(1483,175926222913561),(1486,124827162323397161555517525),(1487,462835196501314579508794221970742669680646),(1488,1261056275853246471),(1489,12544821915690238976025),(1492,36876591425302924901204016),(1493,963886879765143592),(1494,1585318751786762257),(1495,140754468831419),(1497,59156649995001022158925769904367149092),(1498,15827702749603867820040),(1499,202317321011248),(1501,1531273906991308820),(1502,195720251244580),(1503,505136059878268190525427335292),(1505,1783485381862867010),(1506,1531272257522393108),(1507,1387155418434150425),(1508,138553968263254),(1509,100617461874751),(1510,76169005158808874831290492),(1511,13023874245681226432544),(1512,193519952715808),(1513,13578136747725027663913),(1514,13578136741677311057961),(1515,9224173766658688598148),(1516,12544182333624384331796),(1517,1261056276323049479),(1518,1585317102519754784),(1519,15237830327094399754299),(1521,815240603533221912),(1522,175926223028253),(1524,14094447497080422236225),(1525,1603340847951454243),(1527,14462598669197530759174),(1528,105564659392553),(1530,1139548708125802560),(1532,1071984270166909094),(1533,815240603533221972),(1534,3791275061817783478329950221978200104230764548),(1535,6004321182858058023628419872604168),(1536,10920940892388331905032),(1537,10920940892388331823109),(1538,421969742677092898114105378711087295365124),(1540,31060032041904160473561125012703293039438213578768),(1541,202317388120143),(1542,1531274456747122755),(1543,819754649997312054),(1544,193520221225039),(1545,12618104419557713813574),(1546,14093861976347205132343),(1547,815244451488366616),(1548,1071984270166646947),(1550,881516070650823141874752585748),(1551,1711436583582261277),(1552,15385134061504994697251),(1553,66498742336049359281422377),(1554,1585317652275126295),(1555,1720439936224051251),(1556,1035927430970384412),(1557,37782178872757490272149529),(1558,12544348966810663723028),(1559,127246120722240343762444356),(1560,8523368657783107264665),(1561,453140762884022259545769967701),(1562,47832715681817),(1563,37783433354946640403963924),(1564,1040450275608289427),(1565,55012803243485373355442204),(1566,6678496062888065990684),(1567,4612235516961394171929),(1568,3210116308882340331545),(1569,4612235514761900826665),(1570,13134644787615803744297),(1571,4612235516959112183844),(1572,210014909087831),(1573,1387137825039917075),(1574,4612235514763108786217),(1575,7822243745500997779500),(1576,12147916947),(1577,2892057),(1578,563010433809449008),(1579,14499438109751106387972),(1580,9335029885232792117401),(1581,819743653069250706),(1582,8701688575051048747328949752897556),(1584,102816485318825),(1586,128654404575399),(1587,1126004372997906579),(1591,117112082825364),(1592,10330573013989154013204),(1593,1878047777414856729),(1594,3210116305033915342873),(1595,126035128867282862048190484),(1596,25703718957),(1597,69786579367210607029966856558033108998),(1598,391859900382593053),(1599,13134581737221020590116),(1600,1441187617906696224),(1601,968391031162060952),(1602,9224371956933029175443),(1604,16980287681),(1605,1040435979809480854),(1606,1720442135784177695),(1608,17181761705),(1609,391859900516835353),(1610,2097321),(1612,103370499912668569821437974),(1613,562997787881807901),(1614,391848905870090262),(1616,7896021708000048857174),(1617,103374594981762692249215001),(1618,990910679573217413),(1620,1333094629981364262),(1621,1071983719336976550),(1623,7822234731705210650708),(1625,99517748977817),(1626,304556826521888394964130463750),(1627,990910679707459780),(1628,7084364968756828586048),(1629,175926222905376),(1630,33249444896445932046254112),(1631,1711436585126092892),(1632,76471457997162712774361220),(1635,970660447716868197602820227078),(1637,1761449),(1638,562998337771642905),(1639,12618104419557713788950),(1640,120960574963860),(1641,563017029469773849),(1643,563017029469773844),(1644,33551012250549084894658566),(1645,1720439936224313427),(1646,208915598639149),(1647,983017480915911186971438923780),(1648,1744480360882367976155257424183302),(1649,419240837358325359305714266051415610802180),(1650,119997251088368065554096134),(1651,208915598770267),(1653,7971754532725210308949869229817860),(1654,118780098020886115820675078),(1655,12987070829527696941081),(1657,1582191373794258791636246970105860),(1660,5111692153849486314960389098946585),(1661,92918933798936),(1664,1022422130317680802),(1665,544758907139085341769740632196),(1666,1157541660788949056),(1668,98967388602420),(1669,309512818362205997277420748820),(1670,954868685662224433),(1672,100066900230198),(1673,702645113142878232),(1674,819754649325584412),(1675,99517144924293),(1677,37782916756040584928665625),(1678,68726859563056),(1679,129207449059484),(1680,210012559859767),(1681,99517144998021),(1682,230905831153749),(1684,1387137825644060692),(1685,7896030720696392024215),(1687,100617260679327),(1689,8117409651884117090444),(1693,127004868001832),(1694,563007132589793321),(1695,2892085),(1696,68725181423641),(1697,10330568524683446263828),(1698,1153060609606901933),(1699,9224430485583491866778),(1701,815249400431583365),(1703,9297974259800998035580),(1704,1135006623242363004),(1705,119988322805682997972582406),(1707,10330573020586223779857),(1708,1720442135784439855),(1709,4612235483973226405900),(1711,6715430084532582662172),(1712,1765440743830511650),(1713,12214517814),(1714,58337681342874771747242128),(1715,139104999932097),(1716,115465402812509663296970840),(1718,12544200349672429264915),(1719,12550840468),(1721,140754468946125),(1724,1603350193800511524),(1726,15436415081),(1730,11437373172956055117849),(1732,210015110225982),(1734,810740296265924657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296180 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23840d4828f043d 0x1a2435c861b01fe 0x6740ff80cf096e 0x27bc3bc89a31a1a) (w 0x5ec0018869116e 0x272c16683b4819f 0x1bac24e80a70ace 0x182416a80f30be2)) (q (w 0x210c1218b47077e 0x1d3c0ce81ff123e 0x3fe15a89ef0ef6 0x3fc0d4c1b7113d) (w 0x290c1e283c3032a 0x238425b836b0d22 0xf4c1e783d707aa 0x22dc68680cf0796))) (q (q (w 0x33e001817b10d2 0x16e42db86010ee9 0x2fe207fc64d0d0e 0x1ae4498861b0b9e) (w 0x32a45db826b01fe 0x6be48f890f0b9a 0x268c23a83c70b2d 0x6de3c087c50ef2)) (q (w 0x14ac0d78579125d 0xcd4125838501e6 0x1de44d181ff113e 0x1cfc3bd87cd1286) (w 0x2cdc3bf872d0efa 0x332c0bd800310d2 0x15e45d681b6835f 0x1f140d78ae7125e)))) (q (q (q (w 0x210c34b8b370f02 0x21a40ff891f121e 0x6be0ce800302f6 0xf3c47081ef096d) (w 0x33c0d783cb07a6 0x253c47040cf8006 0x6bc12f8930835f 0x250c1c2824b113e)) (q (w 0x22140778be50ef6 0xcd412581f0835f 0x23841b583c50352 0x1a440d783cb07a6) (w 0x12da0d4c88510d2 0x33c44281a900b2 0x2b0a001c00302f6 0x13ec42d894f004e))) (q (q (w 0x186c2be886d10aa 0x1d7c35c86bb0aa6 0x201c4ae89a3129a 0x15244358b210ff6) (w 0x205c437867d0c32 0x5ec0d1886510c2 0x1eb443540278006 0x5ec437861900b3)) (q (w 0x68e5828ce2819f 0x1df411c89430e2a 0x2e5c5098a770ef6 0x24e20d4c1ff066a) (w 0x24ac0d488a51922 0x3504287891b109e 0xf5406780f70d8a 0x9e001802707ae))))) (q (q (q (q (w 0x5aa067c4b50fd9 0x188c3cb405580aa 0x6be2ff8a568353 0x6de59b877b12c6) (w 0x250c4b18ce508fd 0x2e5c4da877b0bea 0x2514400853c837b 0x6f419c8b4919ca)) (q (w 0x19f448f890f1086 0x354a0dec3d507ae 0x250c4b1847f19be 0x2e5c4da877b0bea) (w 0x24c20f5c3350492 0x6f40f5889f1922 0x247c48788430d8a 0x21a449981b70cfa))) (q (q (w 0xe013800302f6 0x241a013c8f502d1 0x1aec28b85731632 0x2c4c257864f120a) (w 0x7435d41b789aa 0x13ec483401d8d72 0xcac35c89050c36 0x6de28781b6837b)) (q (w 0x3a64838ccb01d1 0x1ae4483861b1955 0x17c442041eb8d12 0x193434488e9093a) (w 0x20cc47d8b05003a 0x2eec3ad89510e32 0x6dc2a385390a1e 0x1d743aa89a30dbe)))) (q (q (q (w 0x5ec42f80f714ce 0x235c58f81ea8403 0x1a245c381bd120a 0x8e628780e883d7) (w 0x235c4588c9316e1 0x299c3aa895d0472 0x80444a817b10be 0xd440de88d68473)) (q (w 0x80444a82390ca2 0x217c53387551346 0x1a44353420182f6 0xc10089028473) (w 0x159c2af8b608403 0xc2c04187d8849f 0x93c12888ad14e6 0x1a4411a85670abe))) (q (q (w 0x1a1436486e2849f 0x1b5a134c01d00b6 0x16245ab89bf026a 0x6f435d861d11ae) (w 0x20cc47d88ff0d72 0x68a09ac50f01ee 0x6f431088950492 0x293c46b86b90afa)) (q (w 0x2dac4a7865106aa 0x20340db87a70ebe 0x23ec47f8b2b0e26 0x68e28780f71066) (w 0x7a456e8acf00b5 0x3243ec80830056 0x16c437486d70e5a 0xdfc53f8b570eb6)))))) (q (q (q (q (q (w 0x23fc328864f0d0a 0x143c07b883311f6 0x94c120854b10f6 0x1c0a0dbc251115a) (w 0x218c1e48797056a 0x1d7c5b5834f0caa 0x23fc09a88151022 0x14ec2a3883311f6)) (q (w 0x19444c181b6826b 0x18445b08195026a 0x94c12888ad09fa 0x9ec35485f10482) (w 0x14e434b80f70d22 0x22540d1854b10f6 0x25744d181ea826b 0x23a41a98bc70eaa))) (q (q (w 0x240c1258895026a 0x5ec001820110be 0x31740f686f2826b 0x24144a885170336) (w 0x2c4c3ae875b095e 0x23fc5dd8abd09aa 0x143c07b883311f6 0x21046b487968347)) (q (w 0xe045de865510c6 0x1e9c3d1875f12a2 0x10cc2188bd50346 0x23ec47f85cd168a) (w 0x1f843df873d1066 0x130c3898b05101a 0x241a0d1c0f70a1e 0x2c4c1d241b784fe)))) (q (q (q (w 0x165c2bc83a4837b 0x5ec0d1885e83d7 0x68c0de88948347 0x3dc533875d0dbe) (w 0x4d40bd890310be 0x9f416841a38006 0x8061e186d903de 0xe043cf834f11ae)) (q (w 0xdac10042498d22 0xe405d42018d22 0x11040fa8455133a 0x235c06f89050a2e) (w 0x241c2e880650402 0x9ec24e87d90492 0x217c07b869118ce 0x72c06940658d2e))) (q (q (w 0x30243cb86cf038e 0x1954329843317aa 0x21045a28bbd17d6 0x23fc24e85f10b9a) (w 0x2c1436f883311f6 0x217c07b850f0e32 0x17340cd40d382f6 0x23a41ef83e10de6)) (q (w 0x23ec47f8b0501a6 0x4d428780f71066 0x68c29d85470a72 0x254436e875d0e32) (w 0x240c533875b0e5a 0x34e0bd800310be 0x23a41ee80e911ad 0x1d54069889500ca))))) (q (q (q (q (w 0x14e42a5887b14ce 0x240c42f850f0346 0x4d41e5817b0006 0x34e3098b6080cb) (w 0x63c25a86f90e25 0x2b0438e86cb02ca 0x76410a80a70de6 0xf140f486651132)) (q (w 0xac1a883e507c6 0x2d8446b8523032a 0x184430981ef0106 0x94c128849d115a) (w 0x9ec12787d90482 0x674633824b112a 0x3dc41988fb11fe 0x1a5c42f89030a1e))) (q (q (w 0xae34883b30796 0x2cac44a87bf03d5 0x21ec0f9854b0496 0x240c28780f70056) (w 0x1d7c5b5402b90be 0xd4c07b81bd0f4e 0x336435b40e9912a 0xeba0c7c1fd0b12)) (q (w 0x63c0b28131036e 0x20cc47d8713101a 0x225446b850f01ee 0x3a4639853b0a8e) (w 0x1a241e5885f1206 0xf741f0824b06a6 0x5ec001802b11d2 0x2eea015c065026a)))) (q (q (q (w 0x1964de83e702b2 0xac28788ef1211 0xc0bd885f1206 0xae62887dc8007) (w 0x21ac609898d18f5 0x2184432843d0882 0x1f8c5ae40e9902e 0x16dc13287cf08a6)) (q (w 0x3a44d2859f0b4e 0xcd4147886d0b9e 0x98c01541358b9a 0x28f409a802b942e) (w 0x180c0158856826b 0x33ea015c391026a 0x215209ac8531316 0x5ec42c802b182e))) (q (q (w 0x1e8426a402b8006 0x1eb20acc4b118f6 0x564435818f82f6 0x218443283350b9a) (w 0xac071817b102e 0x68e4f08be282b3 0x214c10b857919f5 0xac0ac88550346)) (q (w 0xae001817b10b2 0xe3c33183670631 0xac0c78ae682b3 0xdc3ee402b82f6) (w 0xe2c1c480d5044e 0x216c1b189a10752 0xe2a0c7c3cb07a6 0x173c14789a50cc6))))))) (q (q (q (q (q (q (w 0x173451e886d01d2 0x3a40ac818f066a 0x28f42e6886d0b9e 0x5ec0018859031e) (w 0x1aa20acc335051e 0x2a5c2e0868d0bc6 0x21b42d385cf01d2 0xcd40ac8be30b9a)) (q (w 0xac2a588530a72 0x5ec0018859031e 0x5660d18c1681d3 0x215407487ad15cd) (w 0xac2a5885302b2 0x5ec0018859031e 0x3a65f188528057 0x134a0c7c6a31845))) (q (q (w 0x193c28b8441161a 0x7446788d10fea 0x128c25284ab0af2 0x1f145ee859d0b2e) (w 0x1dec3c089a31292 0x2314413845b0ef2 0xa3c6c681ff0a1e 0x322c14382d08347)) (q (w 0xdac26380db1612 0xf0c0ca88d10122 0x1a4463383c503de 0xf3c45f84b706d6) (w 0xac0d183cb07a6 0x233a0dbc17b0006 0x6f621e84411826 0x186c15185870d79)))) (q (q (q (w 0x173414c826b0b8e 0x1cfc46887f5037a 0x1de43be87a91346 0x36340ff850f08b6) (w 0x14b43f041bd851e 0x4c42e6871707f6 0xf0c15a8c650762 0x12741b585f10db2)) (q (w 0x22fc25b869103de 0xf4c1e783d707aa 0x151c29d81bd0796 0x209c6c681b70a72) (w 0xc28788c9118a 0x68a0dbc02b051e 0x29141e641a38006 0x143c0db887501e2))) (q (q (w 0x2d9a0dbc02b0006 0x186c2208b3b0ae6 0x1ae446886bb0fea 0x2d8c34483cf0a2e) (w 0xce405f41bd896e 0x15e468440bf8812 0x143c0e5c597038f 0x253459b41eb83fe)) (q (w 0x7ae0f582018f92 0x26f440687cd1779 0x102465d80bf0672 0x1a1431089f6842b) (w 0xcac2cd86bd0276 0x233c2bc84b109e6 0x1de43d489a31996 0x143c4628827166e))))) (q (q (q (q (w 0x18e410a421783fe 0x7ac29d8216842b 0xc01581b7111e 0x2f3c63f86bc842f) (w 0x77c00e857d0c9a 0x1f342048cbb0672 0x1f243df89a3129a 0x151c29d82170f7a)) (q (w 0x2324462882703d6 0xac0db888f03fe 0x2e468441df8006 0x36c2778d088173) (w 0x7ae34883ab078a 0xf3c45f84b706d6 0x5ec0ef83cb07a6 0x6de00181b7111e))) (q (q (w 0x77e2398477088d 0x109410bc41f0b75 0x9261b189408483 0x1ca4076807b0341) (w 0x1a4443c407b8dc2 0xad406641a18d4e 0x1a441b283c30d52 0x6e00d86ea819b)) (q (w 0x21da127cc571809 0x72143c8a905c2 0x136c5628bd9083e 0x25d4151c50f17b6) (w 0x143c2ce8bdd06ca 0x2c44ba816a855b 0x1c543e2859d055a 0x1df43c089a31292)))) (q (q (q (w 0x143c20487790ef6 0x2242058c36503fe 0x1143b042ad866a 0xa8a159c0430082) (w 0x1df44d189490e2a 0x16745ee87790ef6 0x4ac10a42a38a1e 0x16741518335112e)) (q (w 0x7fc2878bd117ba 0xbf44bf4215958e 0x2b1401086b9066a 0x25240d9816b09b6) (w 0x1f243df89a30dc2 0x7fc28782150f7a 0x17b46324215958e 0x36405183c9124a))) (q (q (w 0x25045eb80d501ae 0xfdc01b821513c2 0xd943488a3d16f2 0x93c02d42158162) (w 0xbf436a86f30dce 0x136a15fc0210d72 0x1b844a4816b1126 0xc9c2498815101a)) (q (w 0x2f742ce8335112e 0xb260ff850f17a2 0x136c562841f057d 0x1b844a481b302d6) (w 0x1f243df895d1346 0x143c15682c90f7a 0x340449242ad83fe 0x35c06c8b590792)))))) (q (q (q (q (q (w 0x31841c480370f62 0x8541c582ad13c2 0x2c456383650d22 0x8564a48ac481b3) (w 0x15f415789c70f7e 0x318419a881e855b 0x2bc48e42bf9046 0xab415f80d9016e)) (q (w 0x7fc28780b1158e 0x4ac606801c815f 0x2c634489c70aee 0x98412e83690f61) (w 0x3664f083910716 0x1c543e28bdb0161 0x1df43c089a31292 0x2cdc28787790ef6))) (q (q (w 0x2be0ff80af096e 0x92415fc0371879 0xb2606c89e116f2 0x10a43e385170a05) (w 0x27841ba8d2316b6 0x8419a805a859b 0x12ac4d984088043 0x143c0ff82cf8672)) (q (w 0x1f14583816a85ab 0xb863be87810e2a 0x1ed2057c2d5015d 0x30417482631a66) (w 0xe3c19a8871111a 0x12dc34883650d52 0xb5606c854b0a72 0x29241ce82211581)))) (q (q (q (w 0x2054406876b0e56 0x224444b8359003a 0xc9c19a889b103e 0x14ec2a382d50d12) (w 0x36451e84cb01ea 0x34cc3ed42e381c6 0x21dc50b82e904c6 0x85c00e42eb9152)) (q (w 0x3aa10bc6510caa 0x85c1cf81390482 0x1aa41c785f105d6 0x7fc25b869106ca) (w 0x14ec2a3854b0a72 0x7210bc1b3147a 0x2f6c10b868917be 0x25744d187cd0e2a))) (q (q (w 0x10243bc877b0efa 0x143c0718a3d05c6 0x2bc29d854703fe 0x3302171c02b036e) (w 0xbb6438888d0216 0xeb413585cd0531 0x1c5439f81650262 0xbb419a84090efa)) (q (w 0x28f45bc82c9006e 0x4743da42c986ca 0x21c444680c10216 0x318415f838885db) (w 0xb5419a82ed13c2 0xafe25b83650a96 0x1de44d1895d042d 0x1c545ed877b0f9a))))) (q (q (q (q (w 0x143c15f84090efa 0x4745eb421783fe 0x21dc41680c10216 0x7d216ac3651152) (w 0x245c48981f58a2e 0xb54139813901d6 0x14ec2a3854b03fe 0x59410b81310366)) (q (w 0x1df44d1871517b6 0xb2415f84090ef2 0x17c42a581ff0a1e 0x14e425b86910d52) (w 0x42c08e841c842f 0x187460442bf90fa 0x1cdc35c868b05ab 0x268c4a487150366))) (q (q (w 0x2cdc3bc877b0efa 0xb8c10b86890a1e 0x6dc057853b0a8e 0x23b436742178056) (w 0x1f41ca826d0dde 0x15c37a8d57052e 0x34cc5eb407d8112 0x2c2c060826305d2)) (q (w 0x1f44518871111a 0x28f406c838f05d6 0x143c07180f501ce 0x1aa41b285470a96) (w 0x2e2a03ec5390d22 0x228c44888a10a2e 0x5945828131059a 0x15e4356807d0592)))) (q (q (q (w 0x190c2cd85cb0ae6 0x1c5439f872d0f8a 0x1de43be877f0f02 0xce42558409197a) (w 0x17c42a581ff0a1e 0xc5429c86910d52 0x12dc34883650d52 0x634111407d8a72)) (q (w 0x1e5c367872306be 0x132c51e8bdf16ae 0x152c07180f501ce 0x3663b6853b0a8e) (w 0xb3445184a11141 0x3640b28b050262 0x1ae435d861d0ae6 0x1df44d18715170e))) (q (q (w 0x143c19c84090ef2 0x23c044854b03fe 0x29e2044c6890116 0x22e0ff8b050666) (w 0x2bc10b808900f9 0xe3a03ec02b036e 0x2261b28a3d050e 0xfdc01b822917ad)) (q (w 0x1c7c61d408f96f2 0x22406b808f1152 0xd9434883c316b2 0x22a413183888113) (w 0x35bc06b808f024e 0x2d641e18089033a 0xf3c25b869106ca 0x5ec03e83cb07a6)))))))) (q (q (q (q (q (q (q (w 0x1944663407d836e 0x2260d98c05049e 0x1e043e281ff0545 0xdc1138264815f) (w 0x85e1b28b79075a 0x239409d81f511c5 0x7fc10b88d901d6 0x1aa42f881310366)) (q (w 0x30a2111c6910a72 0x278468a83ad04fe 0x268c1b280af0446 0x4ac5ee8bdb0ef2) (w 0x59409887810f8a 0x143c071877d0e2a 0x85c448422383fe 0x30ec13f80a2842f))) (q (q (w 0x35c10b89e11852 0x17c416c82b50792 0x22c05485390d52 0x5940988223059e) (w 0x1df43a7871502d6 0x143c19784090ef6 0xd9434882d303fe 0x3aa10bcd6f01c6)) (q (w 0x14e435485f1178a 0x25241598691015e 0x1de44d181b30ef6 0x1e043e2812b17ba) (w 0x1df438a81650272 0x88e0ff850f01c6 0xac445081f51145 0x7741fc8317061a)))) (q (q (q (w 0xb642e582b50792 0x33435485f114b6 0xb3c04580a90a72 0x59402881310446) (w 0x1d3c38a872d02d6 0x10243bd877d0efe 0x1a440ff850f065e 0x85c139839306ca)) (q (w 0xb72066cd6f01c6 0xb3c2ce86eb0c5a 0x1d3c3bc80f501b2 0x1df438a8bdb0ef6) (w 0x1e043e2812b065e 0x36628781ff080a 0x22c10f8d151121 0x4ac30e80d905aa))) (q (q (w 0x6cc3bd89490d16 0x1de44d186b90e6e 0x2f743be87150d12 0x143c20287810f8a) (w 0x3e40a340d983fe 0xd8415e82bf09aa 0xee41dd82270cae 0x594098883b075a)) (q (w 0xd8c51e8b7901c6 0x2e1c5ee80d90726 0x1c543e281b30e6e 0x1e043b689a31292) (w 0x10143bc877b0efa 0x143c06684b70d12 0xb8405740cd83fe 0x152c07ccbe501b3))))) (q (q (q (q (w 0x7fc28780cd01e2 0x30ec1148388819b 0x2d646b780d7011e 0x7761b286910786) (w 0x23e51e80d7011d 0x6040ee80f10045 0xf4c1e784b716b2 0x6dc03e80cd0796)) (q (w 0x3e2011c02b03fe 0x3c4015c1ff0a1e 0xf3c015407d8a96 0xf0a015c54b01e2) (w 0xd8c3488b59011e 0xabc150408f896e 0x1ad43e28cee819b 0x173434c89ab100a))) (q (q (w 0x3e62a4867d0bfe 0x6de30581df15e9 0x1a62080c1010d31 0xb3c2ff801d145a) (w 0x77e33e89c70aee 0x1a620fac11d002d 0x25344b184030c0a 0x231441387c90f7e)) (q (w 0x85e469867d1192 0x85c2ce81b703bd 0x209c4e385770afa 0x21640ff850f118a) (w 0x234c2a4867d02f6 0x77e6c680f8836f 0x19f43df89630d39 0x77c44742178a92)))) (q (q (q (w 0x23420efc8d310b2 0x77c1d4821f84fe 0xf3c45f84b706d6 0x5ec0db83cb07a6) (w 0x96c5368856836f 0xd8c1c48a3d17c6 0x17430c802883bf 0x15240ef885b1642)) (q (w 0xc0db823310a6 0xa60bd802310de 0x28f45bc822717c5 0x186443581530906) (w 0x216c1b189a10752 0x215401483cb07a6 0x8c0db817b10de 0x1b3c0d440298006))) (q (q (w 0x19441ae835b0d72 0x268c4ae8c050112 0x15607a805480bb 0x6a619983230111) (w 0x1df402e871500a9 0x6a202ec50f0ef2 0x2534370845b00aa 0x1ef43e4895d1346)) (q (w 0x293a0d4c1ff0a1e 0x31043f881df931e 0x19f44b342238af2 0x93e30c8cfa8467) (w 0x5ec11980298052 0x2e5a119c3fd0992 0x3e2143c69d12ca 0x145c56f40f9866a)))))) (q (q (q (q (q (w 0xeac0a987b4852f 0x2284448803704b6 0xd9463083890716 0x223466588b88543) (w 0xf4c1e580f90542 0x33bc2bc83cf096e 0x5a407a805a81f3 0x1b9c3858147152a)) (q (w 0x2f6c6b683291692 0x253437087a1172e 0x3e434e88071002 0x2f441eb83d30cfa) (w 0x15e4287854903fe 0x2dc143405b99de 0x143c10b859d00b6 0xc01181b703fe))) (q (q (w 0x132411985490cfa 0x13240bd802907fa 0x10c670402987fa 0x186414b886a80b7) (w 0x51e14b893681f3 0xff4119c5970af2 0xe22143c50f03fe 0xa1a150c365179a)) (q (w 0x3c42a58a9518a6 0xea409882a11116 0x23e447383650756 0xa1e1e583cf07a6) (w 0x21bc28781ff0465 0x1324011802902f6 0x21bc143820107fa 0x8c0db802902f6)))) (q (q (q (w 0x8061fe84c90006 0x17409880a311cd 0x22f4194845b14f6 0x38c00b808b061e) (w 0x2d6c1c4838b006e 0x14ec2a3888b0542 0x213c1b282010a96 0x143c0ff892b1236)) (q (w 0xa40bd886f050e 0x13240118003036e 0x196400b405d87fa 0x5a100cb5b06ce) (w 0xe2c5ad803704b6 0xa5c5f442338712 0x9c4151c7791346 0x8ca143c28707fa))) (q (q (w 0x222c14388bd0402 0x21bc02e84b70056 0x8c00181b70052 0x1761fe817b0992) (w 0x128c05280c7002d 0x2cbc0a98071063e 0x2640d2840b0b3a 0x1ea4392877d0f82)) (q (w 0x2a5438887130e2a 0xa84108888b01e2 0xeac1d487990262 0xf2c1e988e704fa) (w 0x21bc28781ff10a2 0x229400181b702f6 0xff4264802300ba 0x222c03e854b0052))))) (q (q (q (q (w 0xc0db886f1aa2 0xa402e88a502f6 0x1761fe84c90046 0x12dc1e782a3166d) (w 0xa40bd886f00ba 0x1761fe84c90046 0x23544738223028d 0x6dc02e836506c6)) (q (w 0xa40bd886f0006 0x8e1fe84c90046 0x1a5c1fe817b01f1 0x2a5405b805a8053) (w 0x1dec38984b5172e 0x38c2bc882f15aa 0xe345e88cef0b3a 0xf5c25b8365042e))) (q (q (w 0x19f41e783d307aa 0x259c28781ff0a92 0x19f401182350052 0xa54057845a8053) (w 0x5a202ec50f0116 0x2e5c6b6829500b6 0x253437087a103f6 0x186459088071002)) (q (w 0x232428781ff0a92 0x1f61e983d707aa 0x216403e821f111d 0xf2c1d4802302f6) (w 0x23041e988bf06d6 0x13240018029079e 0x1a5c14b407d87fa 0x1f44e38579119e)))) (q (q (q (w 0x5ec42c81ff0a1e 0x132400185490cfa 0x2dd2014c02907fa 0xf3c25b807d86ca) (w 0x1f401140998046 0x2de5bf802280fb 0x1cdc13680d11605 0x268c1ce8a490772)) (q (w 0x262c3bc895d0eda 0x1f74429801917ca 0xe441b4836717c6 0x218440b86890712) (w 0x5ec05b885b06b2 0x264011823507fa 0x222a063c07d096e 0x2ed43b440d183ea))) (q (q (w 0x6429c89cf00ba 0x132410881271846 0xa401183fd02f6 0x6a45e880e30116) (w 0x660ff850f0566 0x10a43e385170a01 0x9cc0988019023a 0x38c6af82bf0e42)) (q (w 0xe44332836906ce 0x26401182350712 0x31c05b84b70056 0x56409a401980fa) (w 0xdd4438405d90aa 0x8d45bc81410446 0x6402e802b0046 0x5ec04c807d096e))))))) (q (q (q (q (q (q (w 0x76c3da40b787fa 0x50411180b7023a 0x2de41c8836906ce 0x6402e802b0712) (w 0xff40bd807d096e 0x6604c8023046a 0x2054370849f02d5 0x2bc65d812b017e)) (q (w 0xae0ff850f059e 0x25240b5802109b5 0xac3e487bf0dc2 0x1b8c20489c70aee) (w 0xb3c0578cbb0de2 0x362010c50f03fe 0x2eda015c50f03fe 0x1bb403d87eb0b9a))) (q (q (w 0x167425589f70de6 0x23144138bdd0256 0xf5428781ff1192 0x176078854b07ae) (w 0x154582821b02d5 0x1f0c59a86e10e5a 0x3c402e87bd0f92 0x229c0f788751b1a)) (q (w 0x7fc46488c5104e 0xa3c1eb83d50a1e 0x22fc1b583c50302 0xf3c460869107a6) (w 0x7aa02ec2470796 0xf3c460836b0796 0x1741e988bf111e 0x4cc53d405d90b2)))) (q (q (q (w 0x2d5c07586d701ce 0x8ec2e68bb714b6 0x6f402a849d0be2 0x1cb429c853b0a8e) (w 0x1dfc0d189a30e2a 0x363422d87790efa 0x7fc46488c5104e 0x8c02e828f0a1e)) (q (w 0xa4469817b10b2 0x641fe84c90006 0x1de44d181bc80f7 0x1efc10a802080fb) (w 0x3c42a580b9055a 0x7fc46488c5104e 0x216204cc88f0a1e 0x1f140e540af966e))) (q (q (w 0x143c0ff80af0f02 0x216402e807b111e 0x64469802302f6 0xa41fe84c90006) (w 0x18440eb8b68815f 0x13f40578539093a 0x1ec04c88750d22 0x216401488d300ba)) (q (w 0x1324001802302f6 0x332057c01907fa 0x1dc43b787c5101a 0x6341af821d077a) (w 0x32ec379871d19da 0x15dc2be82cf01ce 0x1a2428781ff138e 0x25243e280b0816f))))) (q (q (q (q (w 0x1de43bd87811346 0x143c0ff82cf016e 0x1efc40680be8163 0x132c12a8c210ef6) (w 0x1a24058853b0a8e 0x39c07a80af096e 0x2324462882701c6 0x1ec04c850f03fe)) (q (w 0x216401488d300ba 0xc453802302f6 0x2be00c83fd0992 0x9a2015c02b166d) (w 0x135c00f85b114b6 0x1c54396853702d6 0x1df43bf89a31292 0x65459b87790ef6))) (q (q (w 0x12742f8861116d2 0xac29c853b0a8e 0x2314413869109fa 0x21d428781ff1192) (w 0x234c02e807b0132 0x8c0bd88590052 0xff42648003114e 0x82015c0af0032)) (q (w 0x8628781ff055a 0x7c4bf813b1a11 0x2054370816502d6 0x102465d8339003a) (w 0x7fc46488c5104e 0x151c03e8689111e 0x12dc34480210a76 0x231441380af0056)))) (q (q (q (w 0x8c02e850f1192 0xa4469885900f6 0xff4264800302f6 0x8fc36b40218032) (w 0x74342802b96ae 0x268c46488c5104e 0x1f140e5812b17ba 0x8459b87790f02)) (q (w 0x234c02e807b111e 0x7fc28780290046 0x6442c80f501ce 0xff40bd84c90006) (w 0x18fc30e802a803b 0x2314413801d0956 0x1dfc396832f1192 0x2cdc3c087c50396))) (q (q (w 0x17403d888f0042 0x143c014802311a6 0x216407a80e703fe 0x5ec26480030032) (w 0x71c47a401d87fa 0x740b5801f04d2 0x1f145ee812b0c06 0x1df43c089a30e2a)) (q (w 0x223c0108b370ef2 0x234c011805d00f6 0x232446288270052 0x6442c850f03fe) (w 0xff40bd84c90006 0x1974262830a8033 0x2ec69980e1010a 0x96c3da401d8326)))))) (q (q (q (q (q (w 0x1ec2010c88d04c6 0x8412e825904c2 0x11b43498b228043 0xa601788868047) (w 0xae08b81070855 0x260202ec43b08a1 0x95a03dc99912ca 0x89c45d83a90796)) (q (w 0x2de451e8c2904b6 0x4a03ec33506c6 0xd3204cc30b0d26 0x2be17982f1058a) (w 0x34f2058c9710709 0x195460240b78b9a 0x222c08580d08173 0x2fe6008bfe8177))) (q (q (w 0xf04349890118c9 0x31e1b583a90622 0x125424c849716c9 0x1362066c9230962) (w 0xd8c60740d18ca6 0x38602f882081b3 0x2982033c20d00cd 0x11c3a540e78a3a)) (q (w 0x3ae28c8514808f 0x304a07cc36d0509 0x14642df41338cd2 0x5062128556826b) (w 0x117200dc0a90035 0x17c02940a988c6 0x4ce284813280a7 0x1bfa00dc0410035)))) (q (q (q (w 0xc405441478966 0x293c1cf403194e6 0x268c4ae81c9038a 0x1884137844c8153) (w 0xe7a0a9c9a312ba 0x5660df81c30ca2 0x64e00c87e710d9 0x2f220d1c449143d)) (q (w 0x101c3bd89631302 0x4d20d4c64503f2 0x264433b89530056 0x2bbc444814f0a32) (w 0x2a4c0488ab48057 0x6de28c8952826b 0x6a401581130052 0x68c1fe836307ee))) (q (q (w 0x332c451402987fa 0x97c22488a08057 0x6dc45041a99196 0x68c0d48113149a) (w 0x316409641a386c6 0x19dc0be89b0825b 0xa0c0a785191502 0x5f61fe8363005e)) (q (w 0x6a646880910fc9 0xbc096814307e5 0x13241fe83f702fa 0x173468e412d80be) (w 0xf2c3588a81126e 0xa419a83630cd2 0x64c00c8669066a 0x6433483fd0346))))) (q (q (q (q (w 0xa600c81350326 0xff401484490fc9 0x4b2014c1930032 0x640c980290cd2) (w 0x17c0d48019026a 0x1ec03e40298032 0xa400c86451272 0x28f401b8a1c80fb)) (q (w 0x1ec5778b5b16f2 0x19140ae893701f2 0xa400c86690122 0x232c00c407b80fa) (w 0xd1c69d407d80f6 0x19a41fe807b00fa 0x6a400c81350032 0xa203dc01900be))) (q (q (w 0x2f5a03ec3631706 0x1b1a096c00b002a 0x2dec31a87a70d66 0x143c324833501e2) (w 0x77446a41358052 0x19ac09a83fd0796 0x1ee03d807d0032 0x1442518bd3017d)) (q (w 0x17342178455089e 0x16e411d8bfc817f 0x1e1439980bf0b6a 0x4ac5ee85cd176e) (w 0x1cfc39687c500aa 0x11044a487cd0e2a 0x1dfc3c085cf0a2e 0x1ec22d877b0efa)))) (q (q (q (w 0x20ac46e81ff0a1e 0x19ac5498ab511b2 0xa419a80190c8e 0x35c081407b80fa) (w 0x27346b783c3006e 0x23545ac83650d22 0x23a03ec3cb07a6 0x23e1fe83cb079e)) (q (w 0x287c07c8acb04bd 0x24401540bf9142 0x228c4f08c288207 0x19a408180be826b) (w 0x1ec014815d0032 0x3444448402986c6 0x1ec00c86690cd6 0x268c6138ab680f7))) (q (q (w 0x1ea05fc66b12ba 0x8c42d540298052 0x17c0d4407b8bda 0x2b7a014c0290032) (w 0x1f72081c3fd0a36 0xe2c087c123021e 0x21b4048836301f2 0x30c20a1c02910d2)) (q (w 0x14d44988afd0a32 0xa3c01483fd005a 0x2934498417d8286 0x5f40148535113e) (w 0x16bc43641438286 0x5ea0bec02910d2 0x50c1fe88e10cd6 0x2ad20c9c02902fa))))))))) (q (q (q (q (q (q (q (q (w 0xff4147802d02ee 0x5f40c9851f0286 0x2a4c0508890805b 0x64c016817b0cd6) (w 0xb60be814307fa 0x742b1855d0131 0x9c44b485bc803b 0x2862e682470c06)) (q (w 0x50e01680291199 0x5de02f83fd02f5 0x22fa0a1c17d0286 0x19ac3f288d101d6) (w 0x50c0bb83fd02f6 0x109a016c02d02fa 0xa457e403b8076 0xe241b38bfa81d7))) (q (q (w 0x4f464e41438722 0x434213417787a6 0x340a0bec4e5194a 0x353c45e4193994a) (w 0x6a62178cb68347 0x620bec17d09cd 0x31a0dbc8cd0fca 0x17c00140c781b6)) (q (w 0xdac06383aa837b 0x15042598ad4818f 0x7161258a5e837f 0x71e19482471541) (w 0x119c55b81df1945 0x92c0f888888397 0x242c00c41d7866a 0x24cc57d801883b7)))) (q (q (q (w 0x77e014889e83bb 0xff43f28003036d 0x22840bb88908007 0xa6014893082ef) (w 0x27c18b8ad11341 0x2f2a0dbc3631726 0x2fec3f78cf901aa 0x89c57381db125e)) (q (w 0xd8c51e80371726 0x19f4016815d16f2 0x28cc44f41db83ba 0x2ad400c88e10032) (w 0x5520edc1dd03b6 0x160436a87970c02 0x293c1ae86cf0afe 0x2adc30e8c0306b6))) (q (q (w 0x2fc0a9873f0e5a 0x1df43bf895d1346 0x76a05fc5cd0ef2 0x40c00141558206) (w 0x2643dd410382aa 0x40a04cc8bb0182 0x642081c3fd052e 0x4ec4d187c5127a)) (q (w 0x15e444287790f02 0x243c5fd845b14f6 0x6419a892f1086 0x2e4c045822701d6) (w 0x23c1b18a3d01c6 0x7fc0ef815d16f2 0xf4c19a89e68117 0x6449788e10af2))))) (q (q (q (q (w 0xc573808b156a 0xb408181df02ba 0x22c04880288117 0x2e4c0db89ec8053) (w 0x2de41b18a3d0cee 0x1f603e81028117 0x24d448b884b017d 0x239419a845b124e)) (q (w 0x146c0458ab500fa 0x16bc016815d0052 0xb40ae808b02ee 0x8b2045c0290a36) (w 0x1a441b583c501b6 0x5741e583cf096e 0x300c07f408f805a 0xcac1458a6b0d0a))) (q (q (w 0x1cfc0d989350a1a 0x1df43d489a30f9a 0xcd422d87790ef6 0x35f426487e5005a) (w 0x22c04788a3017f 0xa42d781030052 0x2fc1e988e4811f 0xb4045808f02ee)) (q (w 0xa428d808d0052 0x267c03d83c28117 0xf3c25b869106d6 0x1a8c0d4407b8796) (w 0x8ac45d86670142 0x48c25d87bb1682 0x2de41b18a3d134e 0x12ec03d851b0cea)))) (q (q (q (w 0x23608180290116 0x52c1e480d706dd 0x23e1b5846d0bda 0x8c409284850295) (w 0x23c2d580110012 0x185a047c36b0d22 0x12740be85e50182 0x267c0478565086e)) (q (w 0x23e25d89f306d6 0x1dec4a181c511a1 0x23c25b833508b6 0x146c0ae807b011a) (w 0x40c04580290976 0x22c04888a3005a 0x22ec11a80ae80f7 0x71c55080710be2))) (q (q (w 0x29c02b86f514b6 0x239460181530112 0x1cfc39689171096 0x1dfc3c0895d1346) (w 0xcd422d87790efa 0x2266be8a9307fa 0x1aec47285730521 0x1de4344895d1346)) (q (w 0xcd4044845b096e 0x110454984bb00fa 0x7fc03d815d1906 0xb4014851b0116) (w 0x15940eb88d080fb 0x1f450d8445196e 0x320c22081030a36 0xb40ae802900f6)))))) (q (q (q (q (q (w 0x320c22088a30116 0x574014808b00f6 0x644984029805a 0x1ee0148a03143e) (w 0xc1b18b5b1375 0x280c03d825f04fe 0xe014802d02ba 0x2b9c03dc5790395)) (q (w 0x238449783d3027a 0x2ad400c802d02ba 0x280c01440038006 0x143403d40038006) (w 0x332c0014019827a 0x14344cd40038052 0x218c11e837c8053 0x3043dd402d8d9e))) (q (q (w 0x21403f8bbe80f7 0x351a03ec1b9036a 0xaec528407f8d26 0x19f4495408986be) (w 0x15040a3408b953e 0x8841d0408d8d02 0x4f44c3408f8c8e 0x315c047872a8143)) (q (w 0x704062408f99da 0x17341238298814f 0x11bc009812c815f 0x3165c88712817f) (w 0x1b3205fc4fd017d 0x2e52075c5bb0866 0x2e62e6883d0172 0xf6207fc5470289)))) (q (q (q (w 0x1c4c4a4810381e2 0x13fc3fc8504825b 0x516251863a8277 0x51e34c864d1081) (w 0x253a0aac2531635 0x39401640a18142 0x19442a6879706fe 0x3cc2fe869b0d42)) (q (w 0x1a044a1896306fe 0x27bc4da877b0ca2 0x25ba016c607065e 0x72072ca0912e2) (w 0x2a3c497401d86e6 0x6a6123889482ef 0x6ce00186c31159 0x262200ec10d0039))) (q (q (w 0x113a0dbc573153a 0x24142518b27153a 0x71c0db8598838f 0x138429c87c903e6) (w 0x17c46141b7920a 0x6da0e3c11b02f6 0x7cc3e485390052 0x1f620dbc1c710be)) (q (w 0x32d20e3c11f021a 0x72e35b86bd05f6 0x2ba0ebc3510ded 0x1a4c0a540af865a) (w 0xadc19082d683b7 0x1ca43a9807512b2 0x1834341869f100e 0x7cc0efc55103bb))))) (q (q (q (q (w 0x7be2898cb683d7 0x21ea0f8cb73120d 0x6de2b284e3036e 0x1ae20fac0b114ad) (w 0x7ee1ef83b70602 0x3bc481856510f5 0x3c46a141ff81ee 0x7408f87d88403)) (q (w 0x194c420401d8182 0x8464a487cd09aa 0xf841dc81c90d75 0x25244b18b3c8393) (w 0x19fc2fc8698842b 0xcdc19289bc842f 0x87661a88d68437 0x252461680f5011d))) (q (q (w 0x1ecc3d586f30ed6 0x1fc41f283e303fa 0x12c400c813d0db6 0x1524335867d0af2) (w 0x3d60968200811f 0x347a096c7c10051 0x314100421f8a36 0x184406940c58962)) (q (w 0x8861b18b8881a7 0x3052111c2430531 0xcdc14f422b8d12 0x29bc3328a98845b) (w 0x19543c742318a32 0x6f2117c9b7045e 0x11f42de42338a36 0x139211ec60f05ba)))) (q (q (q (w 0x2c00984270856 0x22b211fc46f002a 0x35462d425381a6 0x20c43f416d82da) (w 0x1f60ca81b900fa 0x252a0dccc791b11 0xee45288183030a 0x83449441838d12)) (q (w 0x3372106c41b082a 0x2b44bf42558aa2 0x29c1818293003e 0xe841c0816702ca) (w 0x25743af86e11b0a 0xd4402f879d0f4e 0x1c0a00fc13d01ee 0x29d2056c689057a))) (q (q (w 0x126a12bc7cd12c6 0x4de27984f1026e 0x4da134c75512f1 0x2434482850d0af2) (w 0x3cc0ff80f71206 0x20cc47d838101c6 0x195442f824300be 0x2dda138c5a30ca6)) (q (w 0x1b7439680af04d6 0x173419682710eb6 0x1ea4483859f0c06 0x9ce4db890884e3) (w 0x1954139827104d1 0x9a630185cd0486 0x8cc31e8a3103e1 0x38c0ff80f71206))))))) (q (q (q (q (q (q (w 0x1f3c3f182730702 0x90c42f832d0ebe 0x1f543a180af04d6 0x180c2e68269172a) (w 0xb5c17f827483e3 0xd4436587330c06 0x2bc12281f106aa 0x1d7c3a987431896)) (q (w 0x23ec1348b950faa 0xcb442f82431066 0x5ec0f8c6030b9a 0x1b0c0bd41ff80be) (w 0x228c15488e484d3 0x1a543498a0484e3 0x2660ca809884e7 0x2d0461485250f75))) (q (q (w 0x96c3dd427596b6 0xd9c614427d84c6 0x1eea141c3910712 0x882142c391022e) (w 0xdc0b787bb13c2 0xd8c1c4838b13a6 0x352c12c87ba82df 0xa460018906850f)) (q (w 0x21b214ac0630f75 0xa5e29085171746 0x275c49c81eb11ed 0x270c00189070d86) (w 0x278411388a31376 0x1eec43688bb0432 0x269c08d888904fa 0x249c48b884b155e)))) (q (q (q (w 0xe2c01b80e3046a 0xb0214fc3630712 0x92433b88bb0372 0xeb411083cb054a) (w 0xdc09380d50756 0xa7c1b183890716 0xa860ce86c31272 0x53c151c6191269)) (q (w 0xa844e982870442 0xa7c49883630712 0x30ca150c6c31272 0x21b46be850f0bfe) (w 0x222409a802f051e 0x1b0c49c867d0542 0xa7c49883630716 0x30a45ad897c805f))) (q (q (w 0xd8c1c583891112 0x882150c67502de 0x49c06a83ad054a 0x19d40b782a1033a) (w 0xe241c580370ce6 0xa44017829f06c6 0x5be12381ea805f 0x22ea0f5c1230f75)) (q (w 0x886341825b1416 0x152c096c7a10259 0x24d40f48ba3053f 0x2e8c0f9829e8543) (w 0x8146b2429f926a 0x44c0cc809f012a 0xf0412c827d0d2a 0xe2c01b87bb0452))))) (q (q (q (q (w 0x3592152c65f0712 0x66404f809503a6 0x190c14687e0812b 0x30dc217848f0946) (w 0x104c18f8d7d0c2a 0x69c0d581ad1262 0xa944368095155e 0x964114860d0782)) (q (w 0x19ec13e87bb1176 0xe241c5803701c6 0x24e434a82730cbe 0xc2416840958d22) (w 0x27c107419985be 0x112c09d4097812e 0x24c434a865d0542 0xf040cc841310da))) (q (q (w 0x269c06b80d51852 0x1a4c04a8011020e 0x25632f838b0712 0x26bc49a85730275) (w 0x666287854b19ae 0x7a433d865d0e76 0x269c614886d1262 0x5b40718011020e)) (q (w 0x69e32f838b005e 0x24c428780550a85 0x212c0b78889155e 0xbc4728927122e) (w 0x24c42a581dc8357 0x21b4089811b1112 0x245c42586fd0356 0x38c01788e5124e)))) (q (q (q (w 0x25743b686e1035b 0x183434d87fb100e 0x96445186c31272 0x9f43dd88bb0432) (w 0x8d433d8415034e 0x25447b8389006e 0x69e32f838b03d2 0x19ca0b9c1730ce9)) (q (w 0x66449841d3854e 0x278461487bb134e 0x5b40f4803701c6 0x4ec49a428d805e) (w 0x772150c0f50277 0x9f43dd88bb0432 0x15441508931134e 0x212c10181d91112))) (q (q (w 0xbc4728927122e 0x1c4a0ecc1e9046a 0x143c2a481ab042a 0x2abc61489310432) (w 0xe2c071820f033a 0x29417a815d03d2 0x7644b688bb109a 0x1974426828d1146)) (q (w 0x5b401b80e30cf6 0x197c1c4838b0186 0x77c45141ab805e 0xa1c44488bb0432) (w 0x274c089827d0f76 0x245c42581ab10da 0xdc0718235124e 0x7a432f83890716)))))) (q (q (q (q (q (w 0xe2c20881728357 0x9f41a441738cbe 0x4ee620813a83b3 0x27c0ec89a71262) (w 0x5b41ac820f0896 0xbc47283dd0186 0xe241c5865d10da 0x24e40b9868f0cbe)) (q (w 0x69c04a88f70356 0x197c1c481d3033a 0x4ea0e9c1a70822 0x2abc10189310b06) (w 0x5cc43681d31112 0x6ac49c868f07ba 0xe2c32e816d034e 0x25447b83590cbe))) (q (q (w 0x63a09dc02f11ca 0x10cc36741738d2e 0x30dc2a486d51ada 0x6b40fe81ed0a1e) (w 0x1db437087a10dfa 0x1fec403880112ba 0x5cc49c860d0442 0x24c443688bb1146)) (q (w 0x44c10c825b04b2 0x212c4448c29155e 0xbc4728927122e 0x38c1c482350cf6) (w 0x5ce47b865f0716 0x3540c7c1f30331 0x674071886d024e 0xf741dc41999262)))) (q (q (q (w 0x8646ad81dd033e 0x274c13e87bb1176 0x15543fd876d0332 0x249c48b884b183e) (w 0xd6401b80e3046a 0x1cec498802f11ca 0xe2c1c4867b0cba 0x6660b988f70cbe)) (q (w 0x67e361816f1271 0x1eec43688bb0432 0x6644d3811b04fa 0x38c49389171096) (w 0x197c1c4838b006e 0x1cea0b9c17311ee 0x180c0f38573145e 0x1eec45d80d701aa))) (q (q (w 0x228c4f0825d13c6 0x105c209831f02e6 0xdc04a88f70276 0x213432f83890716) (w 0x2aca04ac02f11ca 0x27843dd40d78a96 0xb0c16c413b9a46 0x1e1404680790316)) (q (w 0x2d3c37687450d96 0x10c431084ab198e 0x2fac6bc89ab0c86 0x228c6be85fb0746) (w 0x1d4c3e7872d0276 0x200440188051346 0x22ec34c87fb100e 0x8d413e85490cfa))))) (q (q (q (q (w 0x22241418b5b0bfe 0x239449389171096 0xc7c3618939005e 0x1e649884170826) (w 0x1b2c3c281870119 0x12ac2528cc7169e 0x26ac5db86430c42 0x212c2e683a317d6)) (q (w 0x268c4028927122e 0x1cb440087cf0ff6 0x155433e86991006 0x18643ca408d8bfe) (w 0xbc472808d1146 0x1b0c49c8079063e 0x1e649884170826 0x9840b9c1230721))) (q (q (w 0x61e4d389e10f76 0xe2c01d866518dd 0x21343dd81230722 0x67c47b418b934e) (w 0x8a4444886d0786 0x2abc45d80e30236 0xd9c5a0838b0712 0x61c451818b0432)) (q (w 0x245c425841700f2 0x5ba03cc095124e 0x86449389171096 0x27c1a4416f8e76) (w 0x5bc20a80c3041e 0x22ec11483c311ee 0x21b41b38b410712 0x48408d87bb1112)))) (q (q (q (w 0x1e404a80e30246 0x4860c388a3134e 0x19941b3803b18dd 0x269c09083910716) (w 0x23449c4121909a 0xcb401788e50d86 0x82444485210cea 0x1e409089311146)) (q (w 0x10c45ee814082df 0x1f1402a8d6d1082 0x1b843d087cf185e 0x1a644038801100a) (w 0x1562a4850f0cfa 0x249c42586c31272 0x484498807903d2 0x19d461a82c0830f))) (q (q (w 0x1a9c0d88d6f11ee 0x27c10780551272 0x61c20a80c30692 0x249c4258d7d0c06) (w 0x24c403c81e9012a 0x21b412382d30242 0x228c01788e502de 0x2e8c54d8200812b)) (q (w 0x1d642db409f926a 0x194c33a86770b96 0x25243e6829716f6 0x24e431b80548187) (w 0x1b0c2e582990b3a 0x59433a86770802 0x1efc28b80ed160a 0x30c04f87130e7a)))))))) (q (q (q (q (w 0x245c42580f10a96 0x24c403c81e9124e 0x228c01788e50242 0x5be13a88888187) (w 0x1b0c344818f1271 0x19d447b866502da 0x145c4e683890722 0x143c061809f046a)) (q (w 0x24c403c816f01e2 0x239404a88bb0242 0x9f414240c3805e 0x21b40b6c9d31682) (w 0x25604a88bb0186 0x41c0b889f90f75 0x1eea061c391022e 0x30c130825913a6))) (q (q (w 0x1e4426852f067e 0x2d6c04b40c3812a 0x1e413082590f76 0x4d2083c0c3012a) (w 0xa3c03c8097033a 0x41c1c880c3012a 0x2224665829e812f 0x1e4426809712ee)) (q (w 0x21b404a81211262 0x39c3dd40798186 0x46c1c5866506ce 0x278423087ba812b) (w 0x30e546886c812f 0x32cc0bf83670529 0x23444485210226 0x25419689391262)))) (q (q (w 0x228c061840f0d86 0x274c0b688bb012e 0x21b403c802f11ca 0x2d040f58390811b) (w 0x281204ac9a704fa 0x239204bc68f0d1a 0x1b0c547802f013e 0x23404a893102de)) (q (w 0x28a43c38080813f 0x1efc4068431138e 0x17fc63b8c3703e6 0x24e433e85551526) (w 0x24c4078850f013e 0x245c425816f012a 0x23403c83cb005e 0x103))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,65),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1134996176338190460),(12,531472588946726937),(13,23576857594766550171230217),(14,527420492074774991932184764480),(15,844301706370777187001479634969),(16,815242252061605928),(17,71031402507378471101235346),(19,871594415932664957789681139729),(20,1585317652208025625),(21,15436800040),(22,309508586310090534839205961734),(23,15436538037),(24,626468691170166277785617924245),(26,1139539912435392675),(29,887299847174111366),(30,99517413400709),(35,39035750039568),(41,1022603762377029071733336236085),(42,246385205028951341273100646203145953943558),(44,10201251864),(45,212949262803023434589264822288),(46,65289816615538114251784324),(47,974901),(50,5323521773649967005251937445116973747192745308994986689298438),(51,7121204404911619604625),(52,972863841443676305),(53,8523364142088851890310),(55,209460656513044),(57,4612235508164025819177),(58,90673421170501635002310673),(60,126456790761653),(61,8486344542155005116548),(62,544759812874052714527433212028),(63,1058448728716058778),(64,126456790687917),(68,1414164371814588451),(69,210023633305679),(70,126456790687768),(71,309511307094219496498464497670),(72,1892567),(75,139105067122892),(76,69520761741682703426682924),(80,26599578012717786016718868),(81,102816619479190),(82,95668115996806),(83,10330573032681254363156),(84,15237542063728671055899),(86,15680218910243324125229),(87,162730741145638),(88,209460522156052),(91,68724040572969),(92,3969954613419593017360327116757842611872595972),(93,9297974253752610160668),(95,76473782516624321594892445),(96,102815948365981),(98,391859900516638745),(99,69521130690091471053586584),(101,9335110950025614958756),(102,963837396372856911),(103,124826092412243085223149587),(104,12544231877068844466196),(105,9335119974268373672000),(107,12986904191393346068505),(108,99517815881782),(109,117658147291287),(110,869297544702009501),(111,11400479697453019504660),(112,1396149973036736550),(114,563000534916046868),(116,6678451021395374866456),(117,32519615804258953955810323715101580625408776355846),(118,84628054184646193965113349),(122,4612077878327904542745),(124,1040449173949014168),(127,1531272257522475028),(128,309521886043754414385807261732),(129,12544348967910376710169),(135,7859128216003466666008),(148,954862087519273109),(149,1585315453050920992),(150,1535778056306950169),(151,16980123801),(153,188022327517254),(155,465525885967546052014355180802763613323268),(157,1035927431440212114),(160,29924234800717893378031620),(161,99516809453652),(162,1657439569220305000),(163,114861087508179586021400612),(165,75565907348601459046580370),(168,869295345074593936),(169,15237542063728671186985),(170,14647012061240331747334),(171,819742003801809042),(172,115463853285981630687879199),(173,534854781218009700555769921681),(175,106398091230326383329320985),(185,117110136406149),(187,140751716139092),(189,12886155382),(190,66498890031626627358892166),(193,3501323175235175786734728565486164712976596996),(200,7748172650856770415007377922326534),(201,66498890031626628634001542),(203,8080516166485946712196),(205,973128469113582736099789783076),(208,1153060607592185900),(209,9297974255401676275756),(212,864783491727204389),(215,3113085),(217,141304224120876),(219,130573323566293876424745024),(220,68725315715117),(222,14228652085),(223,4612235507615612444692),(225,1720442135783940127),(226,169328750534697),(227,7859177755599703285824),(228,115464000877979405467926559),(229,519971064999429612387088814284747852349446),(230,130857387704535),(231,4259943248836577173884191713515345118100791302),(232,130869688240410236721250326),(235,4612235504314862706717),(237,71032435525046599641432210),(241,534855084482612888824553070738),(247,120960709206212),(248,7084234306635757363241),(250,563009330606276628),(251,1585317652275109905),(253,115464000877979405467926575),(255,864726316384362537),(259,954862087989067925),(262,9445602263283522543750),(264,1032474637155734017315348709396),(265,12886155328),(267,208915598762076),(269,2150158270771006118236879430336518),(270,7084369427269700509721),(271,129207449100444),(273,89464347812967062064930854),(274,9297974263098257735804),(277,1720439936224026679),(278,10920940888539839733768),(279,563009334028967972),(280,968382783818088601),(281,14564196405),(283,89464347821974261319671843),(284,140754468700347),(286,107605466460562917945614372),(287,8634067138275356352716),(288,195720318050340),(290,89464347790447414392070149),(292,100617462063273),(295,761191908298629144),(297,9335119974268372779052),(298,208915598254109),(299,15385147566807795335204),(303,127005875314844),(308,141304223965302),(312,69520134489337100918767656),(313,138004145995963),(317,842266049990860924),(321,126455985242140),(324,414379549934395411),(325,1540348728224448579),(328,1884352),(329,421996660355358394052522362193109764456468),(335,1035945567743877145),(337,126458199515221),(341,138549807513686),(352,15436816470),(392,9224407969235226517672),(396,70126220951332925597876386),(405,210014908899390),(421,4612172455571024486425),(439,972895729294147731),(445,89464347758918368374235141),(461,1396149973036613654),(465,1603350192525221893),(474,1053962173800874068),(488,864796144030826651),(493,11437512782895235981337),(499,1582186424452580546205703156662278),(502,563000534513369124),(507,12886401159),(511,1384537),(518,11400650838089365364756),(526,89070240825411),(529,12544740816812287483957),(531,887298196832829572),(532,109412279795844),(533,950348591616016516),(534,1022406185653944452),(538,1459212463857246212),(539,118211795853469),(543,2670663),(545,15436792007),(555,14227783764),(559,923326993851793540),(562,210014640496702),(564,986377388634980484),(565,1058434982672908420),(570,1585318751787130912),(573,12544182333624451440660),(576,8560262144282265190532),(578,1139531116745236628),(579,108312365498509),(581,117110270763165),(582,170428262178854),(584,7121298991500185804953),(585,63473030345916654082731926474348281862),(589,2619734914735068463108),(590,139104060407995),(596,1414164371814629402),(598,14027423888),(603,1523770),(609,126033911292098154030465044),(623,1153060607123480733),(629,66498779121444518171295876),(634,846786653429897556466059370521),(635,12618104422856315822087),(645,4612235505416387403801),(659,3023145),(660,124826092304153396034289690),(663,869290396399902854),(673,3122224120148755144278218918196238449356472324),(694,138553297895580),(696,12618536781614682906631),(698,262472003526792244405626601478),(705,14967062686),(706,14967029918),(737,138552827412575),(749,3501383072076922303766703468608220092350824471),(751,63473111515171870398592823145930031110),(752,124826092376219787239112746),(756,25502392349),(757,869294795788623926),(765,1603340298195673129),(780,8389320789),(783,13577290085840837795881),(787,16040935654),(788,16040935598),(789,20737663098),(805,4612235504316674416660),(812,99517413433477),(824,9445602261084298018950),(837,210014640234543),(862,210014103650366),(874,14610172612439680614406),(878,3481897),(879,3514709),(880,3547417),(885,1582216129874555527191914881269764),(889,14462598659850004201478),(893,15089787958356128956422),(907,32644834448701628178677777),(908,3514649),(909,25502392442),(910,3219739),(916,3547421),(918,3481969),(919,3514711),(920,1035948870507085908),(923,210014640234527),(928,257507548283359593711190442004),(929,3547433),(930,3219755),(936,3481901),(937,3547437),(939,37783433354946639397421081),(943,3547445),(950,3383611),(955,89070240825351),(963,1585317102519320605),(964,3252549),(966,3252551),(969,990910679573217485),(971,14610298737421724516418),(972,104465886945443),(975,1387138925356941332),(976,3449173),(978,187475122028636),(980,3383639),(987,729668911339962396),(989,126454710026372),(994,3514721),(995,963859390498111574),(998,3416421),(999,3449189),(1004,864780198695960640),(1006,729666712316706840),(1014,15237560108916392214578),(1015,954852191243370580),(1016,12617996332616766644249),(1019,65893984305373307922112576),(1022,12282380423),(1023,9445872497405522714708),(1042,10330573015088665640980),(1048,17181343796),(1054,195721056067625),(1056,1603340847548801060),(1058,10330901809197545078804),(1073,14647012061241271173124),(1075,17181753430),(1089,1053962173263609884),(1102,106115422937111),(1114,12885606464),(1123,8043699254927503499411),(1133,9482495749232052674710),(1144,37783433354946641343488020),(1146,1585318751786639369),(1162,13134550208724221632517),(1168,963875885588340800),(1172,869299743993495686),(1182,1585315452513681437),(1186,3449141),(1187,2150158270771006118228631549427716),(1188,3416405),(1191,169328482099220),(1192,3481957),(1194,869299743725060230),(1198,3383607),(1200,17181614233),(1201,3416445),(1206,869292046472691846),(1207,169328750534676),(1209,1657385142991585325),(1211,869290396399935622),(1215,23575750763100529028571140),(1222,3449175),(1226,1139548160517644445),(1233,3383679),(1234,70126220951332925597876389),(1235,14295670931),(1238,972895731307823254),(1244,9334921796641772249222),(1246,2150158270771006118235229424582662),(1248,14093861976346131390519),(1251,36876591353236533696512032),(1252,1157524068602740788),(1253,954858789118541908),(1254,12550840484),(1255,6287740115727599337909132443385860),(1257,12147957907),(1259,106115422937254),(1260,1900697),(1261,1769641),(1262,1384601),(1263,12148048035),(1264,12148088995),(1265,869292046204256390),(1266,37783433354926297895436300),(1269,9335106465120168443968),(1272,869295345141883030),(1274,8560262136582059917444),(1275,32039854998548797636984838),(1277,1950087779065298964),(1278,100616656674966),(1279,16980443329),(1280,990910679572709509),(1281,1745065),(1282,128658297274572),(1283,8560329682332482404521),(1284,208915598639163),(1291,99517413482644),(1292,16980312257),(1293,1900759),(1296,1535756613347213332),(1299,106115422937238),(1300,1585335794015608849),(1301,117110539198621),(1303,563009333357928503),(1306,8377209640310172862094757023375442),(1307,9335025397028340605076),(1309,1892505),(1310,12282405012),(1311,1126002723462176941),(1312,1040453574143393942),(1315,1878069770264682516),(1316,170428262178838),(1321,837765198806908986),(1323,25502392428),(1324,130857387704486),(1330,9335016377732713341080),(1332,57430876315712655801376914),(1333,126455917125669),(1337,9335110950025413558412),(1345,139104060408001),(1346,175926222913565),(1347,17181630617),(1350,2097305),(1351,2097367),(1353,15436529783),(1355,1053969871657517254),(1362,1040432131183288470),(1363,12544457057050414456914),(1365,1040435979809603753),(1366,17181761752),(1367,117110136520861),(1368,1387155418165714973),(1370,14362787959),(1371,11437373172956055093273),(1372,4612235516962534981680),(1373,10921224649951651635208),(1374,841892317396766186440424194068),(1375,1387138925356982292),(1376,1582191373794443236556237485244420),(1377,169328482099236),(1378,12544339963460102823956),(1383,1657384043479703561),(1385,1058452027855003802),(1386,37783433282890696774795284),(1388,11437512780696078565398),(1390,26598323611591230288461832),(1392,3136185210800812793864),(1397,27808540860944495759736852),(1401,1720443785051881534),(1403,12618104421207048380486),(1404,1044931881915957393),(1410,10330573020586223763473),(1417,12544200349122673451028),(1418,8634071639123922493494),(1422,1040453574210543766),(1424,25502392412),(1427,15637938240),(1432,972895731106496607),(1433,7896071203610115440665),(1438,114860497212360430954651668),(1440,12148121763),(1442,31435318319780686702387225),(1447,32040039443471536595533830),(1450,16913342588),(1451,15053020596840490975298),(1453,12147990675),(1459,1022439175701061830),(1468,12282405028),(1470,8486344547653301584022),(1472,7084373982552615551020),(1478,2393557092557860895820887300947988),(1482,13134568226422138445865),(1486,124827162323397161555517525),(1487,462835196501314579508794221970742669680646),(1488,1261056275853246471),(1492,36876591425302924901204016),(1493,963886879765143592),(1495,140754468831419),(1497,59156649995001022158925769904367149092),(1501,1531273906991308820),(1502,195720251244580),(1505,1783485381862867010),(1507,1387155418434150425),(1518,1585317102519754784),(1521,815240603533221912),(1525,1603340847951454243),(1527,14462598669197530759174),(1528,105564659392553),(1530,1139548708125802560),(1533,815240603533221972),(1538,421969742677092898114105378711087295365124),(1540,31060032041904160473561125012703293039438213578768),(1541,202317388120143),(1544,193520221225039),(1547,815244451488366616),(1548,1071984270166646947),(1550,881516070650823141874752585748),(1551,1711436583582261277),(1554,1585317652275126295),(1557,37782178872757490272149529),(1561,453140762884022259545769967701),(1562,47832715681817),(1563,37783433354946640403963924),(1564,1040450275608289427),(1567,4612235516961394171929),(1568,3210116308882340331545),(1569,4612235514761900826665),(1570,13134644787615803744297),(1571,4612235516959112183844),(1572,210014909087831),(1574,4612235514763108786217),(1575,7822243745500997779500),(1576,12147916947),(1577,2892057),(1578,563010433809449008),(1584,102816485318825),(1586,128654404575399),(1592,10330573013989154013204),(1594,3210116305033915342873),(1595,126035128867282862048190484),(1598,391859900382593053),(1600,1441187617906696224),(1602,9224371956933029175443),(1604,16980287681),(1606,1720442135784177695),(1610,2097321),(1612,103370499912668569821437974),(1613,562997787881807901),(1616,7896021708000048857174),(1618,990910679573217413),(1623,7822234731705210650708),(1628,7084364968756828586048),(1631,1711436585126092892),(1635,970660447716868197602820227078),(1637,1761449),(1638,562998337771642905),(1639,12618104419557713788950),(1640,120960574963860),(1641,563017029469773849),(1643,563017029469773844),(1644,33551012250549084894658566),(1645,1720439936224313427),(1651,208915598770267),(1653,7971754532725210308949869229817860),(1657,1582191373794258791636246970105860),(1666,1157541660788949056),(1669,309512818362205997277420748820),(1673,702645113142878232),(1675,99517144924293),(1677,37782916756040584928665625),(1680,210012559859767),(1682,230905831153749),(1684,1387137825644060692),(1685,7896030720696392024215),(1687,100617260679327),(1695,2892085),(1696,68725181423641),(1697,10330568524683446263828),(1698,1153060609606901933),(1703,9297974259800998035580),(1707,10330573020586223779857),(1708,1720442135784439855),(1709,4612235483973226405900),(1712,1765440743830511650),(1713,12214517814),(1715,139104999932097),(1718,12544200349672429264915),(1719,12550840468),(1721,140754468946125),(1726,15436415081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296180 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb412280750171 0x332c4518d7d048e 0x25743a987430f9e 0x1fec4038801126a) (w 0x249c48b82550372 0x12ac55c40958c06 0x20345a78190813f 0x154108843103da)) (q (w 0x38c2878c370a92 0xd94515838b1262 0x8d449389171096 0x2ea430e86210506) (w 0x228c196809f1526 0x22245ad813b1afa 0x23941e5808d012a 0x1b0c49c867d005e))) (q (q (w 0x1e404088bb0c06 0x310c23c8b4e80ab 0x15447b8a2f13ca 0x2ea4310861d013e) (w 0x4ec4518d7d065a 0x22241418b5b046a 0x180c49c867d012a 0x245c42586c31526)) (q (w 0x1e41e5802f11ca 0x15604088bb011a 0x2a4c472801910cd 0x23403c83cb005e) (w 0x4f4667402f80aa 0x1e634489c080ab 0xa42040c3e302a5 0x2774436402f805e)))) (q (q (q (w 0x47c086807a811b 0x253c51388e4812b 0x23442f488070ebe 0x1b0c0d0409f805e) (w 0xecc071809f1272 0x25444480d505a6 0x22740b2409f8522 0x291c050871311ca)) (q (w 0x1434148802f11a2 0x7cc2a881ef126a 0x2e636182908143 0x21b405089390342) (w 0xecc07181190072 0x28604a888905a6 0xb4c1d982690341 0x253c53582708187))) (q (q (w 0x1a84403875f070a 0x38c01788d10bfe 0x30c49c85510f76 0x17c050809f024a) (w 0x254444802f11a2 0x14bc665815a812b 0x27e28f83eb1252 0xb2c01186270639)) (q (w 0x104c297820504ee 0x1d7c694402386e2 0x1b0c49c8255100e 0x8c4f18205082e) (w 0xbc4688889109a 0x275c0bd40239176 0x241a050c05f04f2 0x24e44b086c3150a))))) (q (q (q (q (w 0x25143be880104aa 0x23441968243070a 0x28445140c3805e 0x38c01788d10186) (w 0x4243dd81151112 0x27c01140a18232 0x1eec02f884d02f6 0xbc46888e506a2)) (q (w 0x1be03782548047 0x320204fc6911acd 0x1df404f890703f2 0x228c1218385128a) (w 0x239403789390046 0x42408c88890142 0x38c01788d1022a 0xa42011c0951176))) (q (q (w 0x200452b406f813e 0x181c071894f128a 0x25445d806f1272 0x9ca050c02f11a2) (w 0x49418880c7086e 0xfa401780090f32 0x2b4a061ca2701aa 0x29a40f78c6501b6)) (q (w 0x30c3dd811f0072 0x3544eb83e906d6 0x212c0168907144e 0x8c4368927122e) (w 0x25445d806f1272 0x284472802f11a2 0x1a0c315896e8047 0xbc4688c891272)))) (q (q (q (w 0xa4401188f701c6 0x29ac01589348047 0x19f42ff8757187e 0x24e4015c02f11a2) (w 0xb600189070d86 0x1be011893110da 0x1ea04ac681037d 0x2baa03dc1050222)) (q (w 0x2862a486510c9e 0x2b5432b8a6b1a15 0x152401788d10142 0x234453583828143) (w 0x19f40eb40c3805e 0x2df2063c02f11a2 0x24d406388e5029e 0x234402f82691272))) (q (q (w 0x326c46840c7805e 0x81c06340db805e 0x9a449c888901b6 0x24c401788d100be) (w 0x90c05886a0818f 0x31c03d88bb0c0e 0x24e4498854901c6 0xbc468805f04d2)) (q (w 0x1d7c061407b9146 0x23dc1a98a09100e 0x152407188a300f6 0x234402f82691272) (w 0x120203dc931005e 0x332c22184550072 0x148403d85d500da 0x2a3401cc02300de)))))) (q (q (q (q (q (w 0x105c1a2892880db 0xac436406f8836 0xae011893100da 0xb6c19882bd1811) (w 0x1684056407b85ba 0x6c57081fd1812 0x7245dd825100f6 0x1b7c3a888bb03f6)) (q (w 0x184c3b689a30e32 0x1d543ae875b08e2 0x2f1c34480970be2 0x23dc35386ab06a6) (w 0x67401589390472 0x1b443681290a1e 0x234402f89270072 0xbc011893101c6))) (q (q (w 0x33640e5863c8037 0xae0aa8bbc8047 0x5440ba80610f75 0x19c4fe89f10a5e) (w 0x26f201cc84d029e 0x2cf2015c6d50056 0x12a447b40618a92 0x21424880990796)) (q (w 0xde445d88a30106 0xbc468825114d6 0x18444ca40678302 0x29ac117406d817e) (w 0xbc46888a31afa 0x1ec50c893880f7 0x17c0bd850713b6 0x5ea041c02f11a2)))) (q (q (q (w 0x17c42ff89391506 0xbc468805f0106 0x143c28687308107 0xa041d440858036) (w 0x214041886c8133 0x3f42068ab08107 0x2b6206894e810b 0xbc468805f02f5)) (q (w 0x6d403381ba8163 0x1fec3b683ed0412 0x21405688891642 0x152405880830036) (w 0x19e01788d106a2 0x6c05880390545 0x26201cc06711ca 0x5343dd80a506da))) (q (q (w 0x5e44aa80630292 0x2134104806902fe 0x222407e80a080c7 0xe4451852100c6) (w 0x20c00d806711ca 0xe6058802f11a2 0x18e02f82691519 0xbc46880391272)) (q (w 0x175405b88a28073 0x276449c802f11a2 0x13b4217896104d2 0xe4498801b0a3e) (w 0x6e01788d100be 0xe60018a19120d 0x1cdc01140678582 0x1aac58285f10af2))))) (q (q (q (q (w 0x19cc4dc85cb1146 0x31f423d88e51112 0x2eec03384b101be 0x268c38c86df0e5a) (w 0x2f1c3aa875d0eb6 0x241c04f88f706a6 0x2134425800301ee 0x234402f8927122e)) (q (w 0x6c4368083005e 0x19c28d893080cf 0x1ea01cc0b90072 0x280c49840678bfe) (w 0x21b401788d11a82 0x19c01c89390036 0x19a00dc0391272 0x24c428d86790baa))) (q (q (w 0xe601788d11a82 0x1a649885651111 0x1d7436f8b1310cd 0x184445d8251070a) (w 0x25c50280f70d4a 0x15942af85671262 0x6c29c802f11a2 0xa7a03dc0391272)) (q (w 0x20e03d8889151e 0x281403d821f0ce9 0xe449c85610ab6 0xe604189310036) (w 0x234407780f700d1 0x1b7c5624069805e 0x20143e9814680f7 0xb601680388107)))) (q (q (q (w 0x158c06e82730621 0x4c40b281f31112 0x253c47283e9144e 0x1c4c47b88070ebe) (w 0x24e452380e51642 0x14e401788d10d86 0xb449880390036 0x24e45018066810b)) (q (w 0x24c400d808500d2 0x276c033401b805a 0x6c28386c31272 0x234200dc0390522) (w 0x6c436802f00c6 0x6e00d808c805b 0x6c01680671271 0x12c0518a528037))) (q (q (w 0x27404d8093009a 0x3643fe402d905a 0x26b2017c82d000a 0xe6027804b0a22) (w 0xf2c282857315e5 0x268c1d683af0cca 0x1340258bc70eaa 0x20a402f882d009e)) (q (w 0xe43f7802d005e 0xe6007800d000a 0x13401c82311031 0x1f6201cc82d009e) (w 0xe442840638006 0x19e3fe882c8073 0xcac40a875f12dd 0xb4414868301c6))))))) (q (q (q (q (q (q (w 0x12c02683af0796 0x14e46684069905a 0xcac40689630d3a 0xebc1e5802d0d06) (w 0x216416804b009a 0x1a404286190fdd 0x1400680670cca 0xbc01c8849001e)) (q (w 0xfdc416403990a2 0x1a62e4801a80cf 0x268c35c80858c36 0x17c0278bc70eaa) (w 0xf2c1d686630d12 0x3400287ef075e 0xbc414802d001e 0xb6416804b009a))) (q (q (w 0xe4016812f1031 0x3224033402d80ce 0x9a016c039005a 0x171c00d402783fa) (w 0x18a4027804d005f 0x213201cc09d08c6 0x6a01cc0390b9e 0x170400d404b8b9e)) (q (w 0x19e2e2801a809b 0x6a046c5d30035 0x169c00d409784fe 0x27e220801a8133) (w 0x6a050cbb30035 0x30e400d40a39832 0x2c618c801a815b 0x6a05bca350035)))) (q (q (q (w 0x2a5c00d40918122 0x2fe12f801a8173 0x6a061ca410035 0x296400d406b80d6) (w 0x36e58e801a818f 0x6a06ec1cd0035 0x3e400d40e5940e 0x3e64d2801a81cf)) (q (w 0x6a082caab0035 0x2ab400d4107954a 0x6e51d801a8213 0x172086c04b0ce5) (w 0x12b40278049000a 0x1f7201cc0390126 0x145c29087c7011e 0x1f6436180170072))) (q (q (w 0x20e441f803f0006 0x3c002800d005a 0x24c04e809b1396 0x12c4fa400d821a) (w 0x124002800d0a36 0x1b02002c093009e 0x1f1c282861b0ae6 0x2adc135813100d2)) (q (w 0x25744d1848d1492 0xd64215842d0852 0x36002868907ba 0x31c2007c1e30a01) (w 0x19bc05c402d81de 0x15f40e185968073 0x12600280a4807f 0x117a027c00512a9))))) (q (q (q (q (w 0x14215405d800a 0x26e002846a8127 0x10b204ec00508d1 0x1421340a5800a) (w 0x446002896c8173 0x19c2089c005032d 0x144bb4115800a 0x47e00289e28233)) (q (w 0x14ba035c00500d5 0x142754121800a 0x4be00281928253 0x83209ac00502f9) (w 0x1401d413b800a 0x1f6002807c8077 0x52a002c00500dd 0x1be00882c70182))) (q (q (w 0x1409d82050221 0x3061968222800b 0x55c0f081d50831 0x2641b686668277) (w 0x526361810c828f 0x146c0a6c04b0ced 0xd9c01d84e8829f 0x147c1c583910cca)) (q (w 0x12201dc9d30236 0x8ba08dc3430676 0x17fc2e681518496 0x44004812482a7) (w 0x55e0538c8c82ab 0x1c27486650295 0x2f424380870062 0x8d41258a73112a)))) (q (q (q (w 0x29ca018c7f70d22 0x46c0248267017a 0x76c51f83f5000e 0xd3c46b806f0786) (w 0x1a441bb83810f3e 0x1fc18683d0800f 0x2e41b988c706de 0x12ec27480350872)) (q (w 0x1f140db8029120a 0xc4003875d0ebe 0x217c43d81f301de 0x15843fb89eb0a72) (w 0x5ec119849d0ab6 0x99a003c1bd00be 0x1f62018c06f13b6 0xcc018837306e2))) (q (q (w 0x1fdc00380cb05de 0x15842ad89eb0466 0x1a440de8377093a 0xfe40568584800f) (w 0x1f4069403183ca 0x159434b801d093a 0x2fd41198792803b 0x159412989950cba)) (q (w 0x28043ec4033837a 0x7fc44a827b038e 0x137c03681b30466 0x12f425f86970aca) (w 0x276c44a4035837a 0x146c03ec1ff0093 0x22b2043c25300ff 0x8d4128807114e6)))))) (q (q (q (q (q (w 0x1d7c3948385034a 0x14e44f585970f92 0x3bc0f98087093a 0x14342bc803510f6) (w 0x217c25d84bd120a 0xd602f817b037a 0x1e0de8995000d 0x6f4003807f1159)) (q (w 0x1fe03f81bc80e3 0xf141e483130061 0x5540928113190a 0x156c1198485194a) (w 0x5ec1bb807f04a6 0x1c401a81bd00be 0x9ec0ff88948063 0x8cc00e8135115a))) (q (q (w 0x6f401a80310aca 0x7634b805f02f6 0x22b44f58611000d 0x1f6428d807d194a) (w 0x74332837306e2 0x12ec0294007837a 0x235c10e83dd120a 0x23d466c401d8d12)) (q (w 0x312456e878708ea 0x7cc344850d0af2 0x268c39b875d0f8a 0x3bc1a9837f0eaa) (w 0x23ec41988b500be 0x2bda018c87b10be 0x23d430e89f7008e 0x1cdc3458c490b36)))) (q (q (q (w 0x1d743d489a30f8a 0x17c1bf8add0eaa 0x1a241a988fb1066 0x24142bc885f0a1a) (w 0x13c42578134806b 0x12c30d80470146 0x1ea44d1868b1892 0xd4c02f837f0eaa)) (q (w 0x143410e85650d12 0xd40f681fd0af2 0x12201ac90510be 0x199403688ad03e2) (w 0xd407184e7090a 0x7201ac5650a36 0x38c1bf8755028e 0x12ec2898a37026a))) (q (q (w 0xd4c0188565006a 0x6f442f8007096e 0xca003c05f02f6 0x1a4425b80310d1e) (w 0x1e02f817b000e 0x7644a823313b5 0x17c0bd800703e2 0x24240a9801c800f)) (q (w 0x22a003c003000e 0x152460887bd1346 0x1a00ec50f0d2e 0x27c033400793fe) (w 0xce33580788063 0x2a201ac66b0455 0x19b400c40478cd6 0x12633580808033))))) (q (q (q (q (w 0x722029c1c102b1 0x1a240fd406d8d12 0x1e62ff808280e3 0x8a006c66b0019) (w 0xc47f40239816 0x145c066407d8292 0x247c32286770a0e 0x219203fc04b029e)) (q (w 0x12c03f801d13b2 0x53c48f807d1256 0x1f600188ac803b 0x4c40598abb0759) (w 0x1b8402b816702d6 0x2d043ec407f8e86 0x42c08e807d0006 0x1d544d18d2080fb))) (q (q (w 0x20e36181bc8103 0x2b02043c01d12fd 0x744e7408b803a 0x2a600e85428147) (w 0x1bca056c01d0f2d 0x7437d40b3803a 0x2f600e8c088173 0x26f2065c01d0335)) (q (w 0x745f740cd803a 0x44e00e8c0481a7 0x1baa08dc01d0bb5 0x746794125803a) (w 0x51e00e8cc6826b 0x2e7a0a5c01d16ad 0x741f34155803a 0x50600e814082b3)))) (q (q (q (w 0x19202dc01d00b5 0x744a34065803a 0x59600e818282b7 0x86a0b3c01d0395) (w 0x745e1416d803a 0x7e00e801e82df 0xaa047c01d011d 0x1e24056401d803a)) (q (w 0x7b405e402b886a 0x5d62a883ec82e3 0xf601e89d30fdd 0x5e60c2818902b5) (w 0x5e42a286b50a51 0x1b466c812502ca 0x194c055868b004a 0x8f42de8c550caa))) (q (q (w 0x356c41e85fb17d6 0xcb42e68c43189a 0x1db433e8603048e 0x15c11640259346) (w 0x1b602f8ad880af 0x1d5a055c24d06f5 0x92c2ff807900f6 0x1ee287854901ee)) (q (w 0x1d5c3288a211589 0x496287854901ee 0x16d448a843102b5 0x85c5f586990c9a) (w 0x10cc068891482cb 0x25c4eb40d181f6 0x5e62f5887681f7 0x98c0b9417b917e)))))))) (q (q (q (q (q (q (q (w 0x5ce5a089a70f6e 0xba05ac0b50b29 0xbe13583971932 0x13ca05ac0b50b2d) (w 0x1b209fc4b9027e 0xc406d826b0262 0x12fc049403196ce 0x1742b7823e81b7)) (q (w 0x41a0bec09b013a 0x254460e410786c6 0x5fe3ae875b0dbe 0xfc4027811f15f1) (w 0x6062868ccc823f 0x20043a987cf0049 0x960d787fb100e 0x12c42848579016d))) (q (q (w 0x4340d988bc816f 0x24445c41838d2e 0x60e0c188bd0c32 0x60e0c1814f116d) (w 0x47e04b808d023d 0x742067c35d019d 0x4e609c80470afa 0x4e20c2c0ed0151)) (q (w 0x59209cc1ed07ca 0x1f344b18d6d19ce 0x2eba0b2c5491292 0x19f466941878be2) (w 0x146c466801b10b2 0x6260a68517119e 0xc0c489c91061 0x34c09a8cea8313)))) (q (q (q (w 0x1a62069c66b07ca 0x4540c1418b8a92 0x356405a80b2822b 0x17404e8568816b) (w 0x48c270817c831f 0x2d6c32c818e82fb 0x5f20c7cb410ada 0x269c26483910286)) (q (w 0x1fec00684b682fb 0x1a642458a2b162a 0x1f742ff867d0ade 0x353c02e809b013a) (w 0xec4d3817d04c6 0x3629c8b41031e 0x217a031c9a700c5 0x16c4011417d8426))) (q (q (w 0x2eec0fe872d101e 0xe0426b847b02aa 0xf945c687af131a 0x1fc41a8801f01be) (w 0x19a42878019027a 0x7e07b85790962 0x20040a78061125d 0x21043e987cf0dbe)) (q (w 0x168c0a489370bfe 0x5840b189050476 0x8ec14c829d066a 0x244c02b80ab0116) (w 0x292011c5cd027a 0x4c21440578132 0x311a00ac0150016 0xd440ba40618c0e))))) (q (q (q (q (w 0x4cc09f849a814b 0x35bc25b40ab8cd6 0x11c02981d0827f 0x25742be83e5184a) (w 0xbf431d40479346 0x2d040c140538c86 0x13e027841482ab 0x217a0b0c32d12e5)) (q (w 0x4340b1c6c30006 0x1ae4135808482eb 0x2164ae89a3091a 0x63e3538d730ad5) (w 0x646182830701c1 0xe6a0c9cc610305 0x34e6ab813501a6 0x1f3426a86531729))) (q (q (w 0x9740c141979292 0x66e13181828333 0x9920cec25b0305 0xd040c1419f85a6) (w 0x6ae1638182834f 0x60a0d6c2e70305 0xb940c141af867a 0x6ce50b81828363)) (q (w 0x60a0dac7ff0305 0xb4c5f841118222 0x6e61248182836f 0x60a0decd450305) (w 0x140c1406f80de 0xf601e8182800b 0x60a0b9c1730305 0xc481400d801a)))) (q (q (q (w 0x6f634681bc8307 0xda40cd83870251 0x6fe689886e8253 0x36e0cd819d01b5) (w 0xf744e385790f8d 0x144c34485510cd6 0x4bc00b80d90a0e 0x1994091810f03e6)) (q (w 0x269c01d839102e6 0x277c00683890286 0x350a087c4c9096e 0x50e0f9802918a6) (w 0x1e2087c9cd021d 0x7cc2a880290f8a 0x2abc28988830f8e 0x27402e809b0fba))) (q (q (w 0x4a409781a30042 0x36c006803b134e 0x43c11a819b033a 0x66c1c840219912) (w 0x840aa80630246 0x66c62887d88043 0xee00181b30722 0x46418b831b00d1)) (q (w 0x1a940d6841b082a 0x198c01086c3031e 0x6cc214809d0cbe 0xe2c1b483910336) (w 0x14143e3405d8076 0x80c1e585831882 0x28f420d84150276 0x843f78665069e)))))) (q (q (q (q (q (w 0x6c3ee8429013a 0xda41c8819b01b2 0x18e01d81b30716 0x6c408882030375) (w 0x174006839100c6 0x2a3c3e3403b8076 0x1fbc01d87b701ea 0x36400d87dd0042)) (q (w 0xda40d9805d002e 0xee1c8819b0716 0x26c01d80390299 0x66c33183690852) (w 0xe60d983910716 0x23c3e38517001d 0x24c03e86c3002e 0x2fec20e87770852))) (q (q (w 0xe4010812702aa 0x24da007c15d0726 0x2d542a581431436 0xe407186c30176) (w 0x50c45a40118022 0x38c008887b0a96 0x4600180390216 0x34c09a861f0045)) (q (w 0xfc2e680ed0bbe 0x244c450867d17ba 0x2ad451485ff0a92 0x143c0f9812b0726) (w 0x23c443402381ea 0x2ad42b8802310fa 0x20341c481990122 0x1c4c39e87bf0fc2)))) (q (q (q (w 0x17fc63b87630f56 0xe4c07180110a92 0xe408583690192 0x50c22b40118a1e) (w 0x60c1fe8d050aa2 0x840858011110a 0x115a008c03901c6 0x60c1fe8d050302)) (q (w 0x44007811d110a 0xd2011c0210072 0x20342be84ab19b2 0x28bc04a834b0862) (w 0x15242ff8c2b18ee 0x24dc4898847110e 0x1a0c32540358a1e 0xec06280ba8077))) (q (q (w 0xd201dc0e30962 0x38c361803b0122 0x44007811d0012 0x22d2004c0230072) (w 0x12dc0018009186a 0x44007819b139a 0x3e66b80588013 0x21a40b1886f0d06)) (q (w 0xe40718021022e 0x19f400740118012 0x38c010886910de 0x2cc4019400f8072) (w 0x1fec3e389a30a32 0x24c3db8c1f19ae 0x274c34480170852 0x5545f1800f007a))))) (q (q (q (q (w 0xe407180210d86 0x5f2007c0110012 0x3e004800f0006 0x2fac28485790155) (w 0x2443e7886b0746 0x1e434c872f1002 0x6fc33e85cd0bfe 0x205c430886f10aa)) (q (w 0x5f4361801b10d2 0x55411a8be30006 0x3c25b8193139a 0x2601c80210012) (w 0x532007c00311ad 0x17fc2e68c330a0e 0x21bc127867d10aa 0x2442d886902c6))) (q (q (w 0x2282008c01b0042 0x2b145898c330b9a 0x2443d285490a1e 0x8e07185490bfe) (w 0x35451388db0001 0x6e40cd8023002e 0x6c01c836316f2 0x840aa800d0022)) (q (w 0x142c6b140018d86 0x4473817b0cfa 0x1b0c008800906ee 0x1f1401484568003) (w 0x227c0f9855100f2 0x2de40dc8885046a 0x44708d05189e 0x4401080030012)))) (q (q (q (w 0x360968b128003 0x152c0f98091120a 0x3c0c18b8110f6 0x2400180110002) (w 0x43401c80e30042 0x206c43e808e8003 0x1c740594009910e 0x35640ac400f831a)) (q (w 0x21ea008c4650aee 0x27fc44540178006 0x2442940218baa 0x21dc4428ccb13ba) (w 0x5c01080bf029e 0x240a988708013 0x1efc36f815e8043 0x15240b280790f56))) (q (q (w 0x2444428507110e 0x21f440d814f029a 0x412385cd0c0e 0x2443880210312) (w 0x2400d88528013 0x222c36180168013 0x1052004c10d0012 0x45409083ef035e)) (q (w 0x31143068cbe802f 0x5a2010c9630f9a 0xbec0704023810e 0xd60c8863d05f2) (w 0x18201cc1c5096d 0x5aa01dc3530d06 0x18f201ec1fd159e 0x16b426b405985f6))))))) (q (q (q (q (q (q (w 0x2445d5405d8ca6 0x5244524061829e 0xc44a406180c2 0x4f4470406180c2) (w 0x40c42d4063925e 0x212034c8e111c6 0x2203ec6610d12 0x181c0fa40858abe)) (q (w 0x1c400783b8811f 0x19042ec8642801f 0x20aa038c5910296 0x10e021804500da) (w 0x11607881f30349 0x412049c0031a09 0xdc4037409586c6 0x26e28780d680df))) (q (q (w 0xaa04ec5cd02c1 0x152c022402b883e 0xbe1cc802e808b 0x4da023c66b008d) (w 0xfc05a40ab89ee 0x2ce0ca8008807f 0x2205ac5670011 0x82c00440bf8216)) (q (w 0x34e08e80088193 0x282004c2030011 0x173436e8951164e 0x27c27a89048143) (w 0x35e04f8b33087a 0x3661c583691971 0x36e06980bf0fb1 0x235c3ef87a901ad)))) (q (q (q (w 0x1ebc30d80a081c3 0x235c07080d7013a 0x5f400081b70c06 0x24407c80a19242) (w 0x22541c586630096 0xe4451e823501b2 0x28604f80a081af 0x186c05785270139)) (q (w 0x136033804d04d6 0x143c0f980490309 0x1f543708743046e 0x2645ca80db0f96) (w 0x23ec050804d0b3e 0x12c2e688d701c6 0x225400081b70c06 0x35c00081a902fa))) (q (q (w 0x24406289048093 0x35c02489e101b6 0x41a024c17d11ae 0xdc0cf87d901aa) (w 0xdc04880e6806f 0x84c06b804916f2 0x1c46140378002 0x350442f4049806e)) (q (w 0x1262ea8048809b 0x12448489dd0099 0x1e7a024c0371186 0x136301825102fe) (w 0x230c024807b1129 0x143c55e4067806e 0xd4c47482390a72 0x1f4c3af86df0702))))) (q (q (q (q (w 0x14a04cc0f70faa 0x2c1458985750b0e 0x1c6436f872d0156 0x1d543ae875b0f52) (w 0x10c428789050702 0x2a3c32a86530866 0x21042de8bbd17d6 0x19c48480830132)) (q (w 0x17c26488fb1066 0x225407b824b0b9a 0x14e01b88c30092 0x2a3c21f81331209) (w 0x132401b88c30106 0x143c5dd816f0f1a 0x1b7c3aa87a911f6 0x23a41a983810eba))) (q (q (w 0x24242648083030e 0x92c07b80530bfe 0x12444a80371186 0x1260418108806f) (w 0x60a01bc03702f9 0x1b201bc037029e 0x4f42bc8019005e 0x336a017c7a912ba)) (q (w 0x143401784f30c36 0x1ea402f813d0af2 0x2cc1e4402f9346 0x30a029c1ab00de) (w 0x239a033c5730262 0xd4c1a888f901f6 0x1be422841280db 0x13a041c3690449)))) (q (q (q (w 0x45400480c90222 0x13e08f80948013 0x2152029c37100a5 0x34ac1d740958036) (w 0x23400340998752 0x339c2a6802a8143 0x841228bbd0b7a 0x1f843a187cd12c6)) (q (w 0x173430182470fd6 0x2141da402b865a 0x2ce050889e8157 0x35b407f81411081) (w 0x17343d387d501a2 0x2ef2061c0f10a1e 0x2eec05e808b0526 0x3aa045cb0501fe))) (q (q (w 0x46c067808907b6 0x1a241ee8a490772 0xd44128805f096e 0x2263b6895d0312) (w 0x19a02ac66b00a9 0xf740198a4900fa 0x21ba019c9a312ba 0x59a033c01b02ea)) (q (w 0x18e4319859b03da 0x7f40b8407d8662 0x18fc2cd86210c3a 0x19205ec50f1776) (w 0x1af434283e307ca 0x2f431884ab0d6e 0x1f6287805f00fa 0x141c28780491265)))))) (q (q (q (q (q (w 0x27c28b8030817b 0x228405089368063 0xecc03e85730062 0x1745dd84230112) (w 0x2544396804301fe 0x268c38c86df0f8a 0x1d743ad80df12ba 0x180c1c9879f0eaa)) (q (w 0x17342e5815d04a2 0x19c07b8003017a 0x1ac45240318312 0x12628b804911ce) (w 0x47c3aa8b9d075d 0x239c49b8381012e 0x17602f80a100da 0x172003c0071149))) (q (q (w 0x12400380a10b86 0xdc07b8031000f 0x2f42e685cb04a2 0xc6001818900ce) (w 0x173401880b31265 0x19340a340318312 0x16dc01e80350196 0x7b405440359776)) (q (w 0x1c6436f89510116 0x1d6c137826d12ba 0x2afc3a087550eba 0x2d14219805f06a2) (w 0xc146b0405d8a1e 0x3045f5809d0196 0x1b744a8872d1776 0x180c3ae875b0dbe)))) (q (q (q (w 0x10c01a406d84a2 0x1c6436f89510e5a 0x1d6c20f895d1346 0x1e7c02687550eba) (w 0x143c12886030726 0x12c003403581ee 0x143c1288003006e 0x19c018803501ee)) (q (w 0x336404e40078312 0x55c5828ba11776 0x268c37086df0fc6 0x1f2c3ea87d30f9e) (w 0xe0432886551082 0x2d1420f843100da 0x143c07b8035000e 0x624128805f0c06))) (q (q (w 0x432003c03100ce 0x1e00380318126 0x2ec68b80830715 0x278464a86c3006b) (w 0x65a026c5cd00c2 0xcb43018b8d00e2 0x305a033c4b10a1e 0x27fc01b406d81d2)) (q (w 0x17544f080350006 0x1c60a4886e806b 0x38c05c872d00cd 0xf943d587af0e2e) (w 0x15409e813f07c6 0x143c3018c350032 0x15625886690af2 0x5e451e80e70175))))) (q (q (q (q (w 0x213c48d893700aa 0x134025809113fe 0x6c01a806100e2 0xc40018037000e) (w 0x3dc42d4007829e 0x23c25b80fb11c2 0xdc00d803b1586 0x350404a40318006)) (q (w 0x201c3af8031113e 0x19f40c482510e36 0x273405f8ca08063 0x3a01ac4b7027e) (w 0x28bc1ee83590aee 0x1db433e866b0272 0x28a40af80351346 0x1e843e285711ada))) (q (q (w 0x201c40088050f52 0x19f42a4818b0ff6 0x2fc657400f8cd6 0x30d425b813f139a) (w 0x13c0bc800f125e 0x332c03689db0a0e 0xc400d806113c2 0x1c00180370c06)) (q (w 0x4fc3d08aa6801f 0x942a48d250962 0x205c430886910d6 0x11c09a80ae806b) (w 0x1f1439e8d6d1452 0x5e420f84330dbe 0x1e401087fb100e 0x15240c58c330202)))) (q (q (q (w 0x1734123867d0c06 0x272010c003006e 0x89c063861b0056 0x2fc069819f00ae) (w 0x9425b813f139a 0xd4010890f1086 0x624048814d0a0e 0x3c147801b02a6)) (q (w 0x24da003c14f000e 0x2440f980f1001a 0x1c2a589ff00e2 0xc01b801b0096) (w 0x3c0498672801f 0xae42f0400f8096 0x1dc66c85df010e 0x194c259893d02d6))) (q (q (w 0x15c40f980f1008a 0x268c33e824f1a36 0x19ac145855103ee 0x60449740218f52) (w 0x1a4023802110d2 0x276c0278ccb0a0e 0x180c2a8803100c2 0x201c39486e10ff6)) (q (w 0x20143e288010f42 0x6c33e80070e36 0x860018037001e 0x1d142a88b4f007d) (w 0x9422c82c30a0e 0x9ac14d804100a2 0x186c310842f018e 0x8f42de84a30b3e))))))))) (q (q (q (q (q (q (w 0x17ec04e82d70482 0x1d441e8c4517d6 0x91c19685cd1886 0x1cb43e2804b0042) (w 0x268c3a987430f9e 0x201c4008803100a 0x3c33e871b0ff6 0x1e0a780070c06)) (q (w 0xaaa007c0b50155 0x34bc04c401f803e 0x25c010c11f01ca 0x28404688e70092) (w 0x246c42781a7003e 0xdc050886f1266 0x400d81890006 0x1ae200fc061000e))) (q (q (w 0xf466c801d00b2 0x12cc25a8ba102ae 0x1cb42d8841f0862 0x23c44d186e10f9e) (w 0x20044018125186e 0x143c07b87fb100e 0x17fc33e824f0316 0x1c44037401d80be)) (q (w 0x24bc00c802f0796 0x8a012c39300c6 0x1ef4209802703d2 0xf2c1f283e30e22) (w 0x642bc802f01e6 0x332c031892f004a 0x21a40d385d507fe 0xdc00f8189003a)))) (q (q (q (w 0x1c000801b0006 0x1ac01040198726 0x1c0d385d5012e 0x62400e801911c2) (w 0xc01b80070002 0x66030801f0036 0x73a00ec003006d 0xd541ab815b0c3a)) (q (w 0x1f2c02f89a30fda 0x17342db87cf0fc6 0x8e26480188043 0x27c30d8145089d) (w 0x2dc435851701ba 0x1f3c420804b0b3e 0x10bc3fd88010fc2 0x17fc039818b04ae))) (q (q (w 0x152433e801b0b9a 0x1c00081890496 0x40c4807b0046 0x192011c0070046) (w 0xcc0898bbd014e 0x27c4ae871912a2 0x963aa875d0eb6 0x6e011801b10dd)) (q (w 0x9e00180370292 0x24dc19283370049 0x31d41a8805d157e 0x17c001884f11ce) (w 0x10c420f80f70496 0x40c48b450866 0x8c00f85cd000e 0x2c2012c50f0992))))) (q (q (q (q (w 0x2c00a804b00ae 0x14c05a80850026 0xa3c25b81a10d22 0xdc3618007037a) (w 0x2ef4066400b8006 0x1a2c39b8b051776 0x1b7c4a880430027 0x1d6c4ae89a30e32)) (q (w 0xd4c1c087550eba 0x107c21880250016 0x9c28780f7168a 0x40c4824b00be) (w 0x8c00f85cd000e 0x1b0c00d400b8992 0xdc003800b0012 0x55c00840158006))) (q (q (w 0x1e9c389880d00fe 0x1a1c29d8bbb0986 0xe4c2e6824b00be 0xdc00486c3109e) (w 0x5407b850f0006 0x7c00380010312 0x12dc1b584c90046 0x1c6441240118016)) (q (w 0xe043a0875d02da 0x27ea00dc0ad10c6 0x2ef401087d50cae 0x6c2d086850be6) (w 0x289c13581310022 0xe4c12584b713ae 0x24361891b109e 0x3dc00180370016)))) (q (q (q (w 0x6245a284330862 0x7c2e680070002 0x5428784c90046 0x1b7c4a880128023) (w 0x1d743ad89a30e32 0x441a983810eaa 0x143c07b8b450862 0x1b0c427891b002a)) (q (w 0xc01b800b0012 0x40c4824b00be 0x8c00f85cd000e 0x2afc0ac40098992) (w 0x18f43af83250926 0x17c25b81870186 0x336404d880d0fc2 0x2c145d0802d184a))) (q (q (w 0x1efc3c3841f0e26 0x92c2a580fd0986 0x2d14218800903e6 0x173400380010312) (w 0x9c2878023003e 0x132400180370d86 0x28c144805a8017 0x92008c05f0d16)) (q (w 0x4425b800b144e 0x2c140168131184a 0x1d8c38987bf101a 0x130c20f8433001a) (w 0x9c2878b4503e6 0x1734004854b01fa 0x6241258003006e 0x8c00f80070002)))))) (q (q (q (w 0x53c00c40038992 0x6d40de800e8013 0x1a5c00180070126 0x362e680088017) (w 0x40c485ff02a1 0x26004800d000e 0xc004814f1265 0x340a7800a801b)) (q (w 0x3bc0a181768017 0x24cc04981b50a72 0x238400c824b014a 0x2c00380010312) (w 0x12da006c003029e 0x1449780390102 0x294049801d150e 0x40c480190496))) (q (q (w 0x16001800b000e 0x2384002800d10d1 0xe2002c003029e 0x24bc53280291a7e) (w 0x145c434853903d2 0x286400b81b5022a 0x62400489330126 0x140a780190002)) (w 0xe8003000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h48 h50 h51 h56 h58 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296180 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u48 Z778 48),(R (R Z1627 u28 28) u30 30),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨Z288,Z3969,Z288,Z288⟩,Z954,(R u101 Z1932 101),(R u57 Z3111 57)⟩,⟨⟨Z461,Z4069,Z461,Z461⟩,(R u7 Z1145 7),(R Z2220 u123 123),Z3403⟩,⟨Z599,(R (R Z1312 u28 28) u58 58),(R u63 Z2401 63),Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z827 1),(R u37 (R u1 Z1672 1) 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u71 Z331 71),Z3991,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z996 u28 28),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z485,Z4115,Z485,Z485⟩,Z1183,(R u124 (R u100 Z2269 100) 124),Z3446⟩,⟨Z674,(R Z1365 u28 28),(R u57 (R u50 Z2493 50) 57),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3920,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u50 Z873 50),(R u100 Z1799 100),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4018,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1046 u5 5),(R u121 Z2102 121),(R u63 Z3237 63)⟩,⟨Z512,Z1219,Z2335,Z3512⟩,⟨(R u7 Z713 7),(R Z1494 u94 94),(R Z2641 u123 123),Z3760⟩⟩,⟨⟨⟨Z181,Z3946,Z181,Z181⟩,Z904,(R u101 Z1891 101),(R u121 Z2942 121)⟩,⟨⟨Z436,Z4041,Z436,Z436⟩,Z1109,Z2156,Z3339⟩,⟨Z548,(R u57 Z1254 57),Z2372,Z3572⟩,⟨(R u71 Z748 71),(R u63 Z1569 63),Z2722,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,Z796,(R (R Z1631 u28 28) u64 64),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z303 7),(R Z3975 u51 51),(R u7 Z303 7),(R u7 Z303 7)⟩,Z964,(R u101 Z1939 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z470,Z4077,Z470,Z470⟩,(R u71 Z1158 71),(R u48 Z2224 48),Z3424⟩,⟨Z609,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u48 Z2439 48),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3904,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u7 Z335 7),Z4000,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1017 u92 92),(R u56 Z2027 56),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z489,(R Z4123 u51 51),Z489,Z489⟩,Z1193,Z2299,Z3458⟩,⟨Z682,(R (R Z1389 u92 92) u123 123),(R u121 Z2532 121),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3924,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z878,(R u100 Z1850 100),(R u57 Z2921 57)⟩,⟨⟨Z387,Z4023,Z387,Z387⟩,Z1058,Z2117,Z3318⟩,⟨Z522,(R Z1231 u120 120),(R u48 Z2341 48),Z3522⟩,⟨(R u7 Z720 7),(R Z1498 u94 94),(R Z2646 u123 123),Z3764⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3951,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z915 u114 114),(R u101 Z1898 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z446,Z4050,Z446,Z446⟩,Z1121,(R Z2167 u122 122),Z3359⟩,⟨(R Z571 u28 28),(R u121 Z1271 121),(R Z2376 u112 112),Z3578⟩,⟨Z758,Z1580,(R u101 Z2740 101),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z807 u112 112),Z1652,Z2788⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3982,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z971,Z1958,(R u121 Z3138 121)⟩,⟨⟨Z477,Z4086,Z477,Z477⟩,(R u71 Z1167 71),(R u100 Z2251 100),Z3432⟩,⟨Z628,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u48 Z2450 48),Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3908,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z856 65),(R u50 Z1729 50),(R u56 Z2865 56)⟩,⟨⟨(R u7 Z341 7),Z4004,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1021 u92 92),(R u57 Z2067 57),(R u63 Z3229 63)⟩,⟨⟨Z493,(R Z4135 u51 51),Z493,Z493⟩,(R u56 Z1198 56),(R u101 Z2313 101),Z3495⟩,⟨Z691,(R Z1393 u123 123),(R u50 Z2557 50),Z3722⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,(R u50 Z882 50),(R u100 Z1866 100),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),(R Z4029 u51 51),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1072 u69 69),Z2135,Z3323⟩,⟨Z531,(R u57 Z1239 57),(R u48 Z2345 48),Z3531⟩,⟨Z728,Z1559,(R u124 Z2682 124),Z3780⟩⟩,⟨⟨⟨Z247,Z3960,Z247,Z247⟩,Z928,Z1905,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z453,Z4055,Z453,Z453⟩,(R Z1127 u94 94),Z2191,Z3382⟩,⟨Z583,(R u121 Z1279 121),(R Z2381 u112 112),Z3595⟩,⟨Z770,Z1585,Z2753,Z3841⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,Z811,(R Z1656 u94 94),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u71 Z322 71),Z3986,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z992 u28 28),(R u37 (R u7 Z1974 7) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z481,(R Z4094 u51 51),Z481,Z481⟩,(R u71 Z1174 71),(R u124 Z2259 124),Z3437⟩,⟨(R Z647 u69 69),Z1359,(R (R u48 Z2459 48) u64 64),Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,Z866,(R u100 Z1753 100),(R u56 Z2878 56)⟩,⟨⟨Z360,Z4009,Z360,Z360⟩,Z1027,(R u57 Z2080 57),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z499,(R Z4160 u51 51),Z499,Z499⟩,(R u56 Z1202 56),Z2329,Z3505⟩,⟨(R Z703 u94 94),(R Z1470 u30 30),(R (R u50 Z2565 50) u58 58),Z3746⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3942,(R Z163 u36 36),(R Z163 u36 36)⟩,Z892,(R u100 Z1870 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z422 65),Z4036,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1099,(R Z2142 u58 58),Z3328⟩,⟨Z541,(R u57 Z1248 57),Z2354,Z3566⟩,⟨(R u71 Z740 71),Z1564,(R u37 Z2703 37),Z3803⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3964,(R Z269 u5 5),(R Z269 u5 5)⟩,Z945,(R u37 Z1909 37),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z457,Z4063,Z457,Z457⟩,(R u7 Z1135 7),Z2198,Z3388⟩,⟨(R Z595 u92 92),Z1296,(R u63 (R u48 Z2388 48) 63),Z3614⟩,⟨(R u48 Z774 48),(R Z1604 u127 127),(R u50 Z2758 50),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3877,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z787,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z290,Z3970,Z290,Z290⟩,Z956,(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨⟨Z462,Z4070,Z462,Z462⟩,(R u7 Z1146 7),(R Z2221 u123 123),Z3408⟩,⟨Z602,(R (R Z1313 u30 30) u58 58),(R (R Z2432 u112 112) u127 127),Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3901,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z830 1),(R u37 (R u1 Z1677 1) 37),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z332 71),(R Z3994 u51 51),(R u71 Z332 71),(R u71 Z332 71)⟩,Z999,Z2011,Z3187⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,Z1187,Z2276,Z3449⟩,⟨(R Z675 u30 30),(R Z1366 u28 28),(R u57 (R u50 Z2497 50) 57),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3921,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z875,Z1817,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4019,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1049 u5 5),(R u121 Z2106 121),(R u124 Z3303 124)⟩,⟨Z514,Z1220,Z2336,Z3515⟩,⟨(R u7 Z714 7),(R Z1495 u94 94),(R Z2642 u123 123),Z3761⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3947,(R u100 Z182 100),(R u100 Z182 100)⟩,Z907,(R u101 Z1892 101),(R u121 Z2943 121)⟩,⟨⟨Z440,Z4042,Z440,Z440⟩,Z1112,Z2161,Z3351⟩,⟨Z555,(R u121 Z1265 121),Z2373,Z3574⟩,⟨(R u71 Z749 71),(R u63 Z1571 63),(R u101 Z2729 101),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,Z798,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u50 Z2770 50)⟩,⟨⟨(R u7 Z304 7),Z3978,(R u7 Z304 7),(R u7 Z304 7)⟩,Z966,(R u101 Z1940 101),(R u57 Z3123 57)⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,(R u71 Z1161 71),Z2227,Z3425⟩,⟨Z618,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u48 Z2440 48),Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3905,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z847 65),(R u101 (R u65 Z1703 65) 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),Z4001,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1018 u92 92),(R u56 (R u48 Z2031 48) 56),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z490,Z4128,Z490,Z490⟩,Z1194,(R u101 Z2304 101),Z3467⟩,⟨Z683,(R (R Z1390 u92 92) u123 123),(R Z2537 u114 114),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3929 u51 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u50 Z879 50),(R u100 Z1853 100),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z389 1),Z4024,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1060,Z2124,Z3319⟩,⟨Z523,(R Z1232 u120 120),(R u48 Z2342 48),Z3524⟩,⟨(R u7 Z722 7),Z1553,Z2647,Z3775⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3952,(R u100 Z186 100),(R u100 Z186 100)⟩,Z917,(R u101 Z1899 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z450,Z4051,Z450,Z450⟩,(R Z1123 u94 94),(R Z2168 u122 122),Z3372⟩,⟨(R Z572 u28 28),(R u121 Z1274 121),(R Z2377 u112 112),Z3579⟩,⟨Z761,Z1581,(R u101 Z2742 101),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z808 u112 112),(R (R Z1653 u92 92) u94 94),Z2799⟩,⟨⟨(R u71 Z319 71),Z3983,(R u71 Z319 71),(R u71 Z319 71)⟩,Z973,(R u37 (R u7 Z1962 7) 37),(R u121 Z3149 121)⟩,⟨⟨Z478,Z4087,Z478,Z478⟩,(R u71 Z1169 71),(R u124 Z2252 124),Z3433⟩,⟨Z631,Z1341,(R u48 Z2453 48),Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3909,(R u65 Z67 65),(R u65 Z67 65)⟩,Z859,(R u50 Z1732 50),(R u56 Z2866 56)⟩,⟨⟨(R u7 Z342 7),Z4006,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1022 u92 92),(R u57 Z2070 57),(R u63 Z3230 63)⟩,⟨⟨Z494,Z4138,Z494,Z494⟩,Z1199,(R u101 Z2317 101),Z3500⟩,⟨(R Z699 u94 94),Z1447,(R u50 Z2560 50),Z3724⟩⟩,⟨⟨⟨Z153,Z3939,Z153,Z153⟩,(R u50 Z884 50),(R u100 Z1867 100),(R u57 Z2926 57)⟩,⟨⟨Z410,Z4032,Z410,Z410⟩,Z1076,(R Z2138 u58 58),Z3324⟩,⟨Z535,(R u57 Z1242 57),Z2347,Z3534⟩,⟨(R u71 Z733 71),(R u63 Z1560 63),(R u100 Z2683 100),Z3782⟩⟩,⟨⟨⟨Z258,Z3961,Z258,Z258⟩,(R Z940 u51 51),(R u37 Z1906 37),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z454,Z4056,Z454,Z454⟩,(R Z1128 u94 94),Z2193,Z3384⟩,⟨Z585,(R u121 Z1280 121),Z2382,Z3596⟩,⟨(R u48 Z771 48),Z1590,(R u56 (R u50 Z2754 50) 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3897,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z814 1),(R (R Z1658 u92 92) u94 94),Z2806⟩,⟨⟨(R u71 Z327 71),Z3988,(R u71 Z327 71),(R u71 Z327 71)⟩,Z993,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z482,Z4099,Z482,Z482⟩,(R u71 Z1175 71),(R u124 (R u100 Z2263 100) 124),Z3439⟩,⟨(R Z651 u69 69),(R Z1362 u28 28),(R (R u48 Z2460 48) u64 64),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 Z868 50),(R Z1763 u114 114),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4012 u51 51),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1028,(R u121 Z2093 121),(R (R u63 Z3234 63) u64 64)⟩,⟨Z500,Z1209,(R u48 Z2330 48),Z3508⟩,⟨(R Z704 u94 94),(R Z1471 u30 30),(R (R u50 Z2566 50) u58 58),Z3756⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3943,(R Z164 u36 36),(R Z164 u36 36)⟩,Z895,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z424 65),Z4037,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1101 u30 30),(R Z2143 u58 58),Z3333⟩,⟨Z545,(R u57 Z1250 57),Z2361,Z3568⟩,⟨(R u71 Z742 71),Z1565,(R u37 Z2710 37),Z3806⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3965,(R Z270 u5 5),(R Z270 u5 5)⟩,Z947,(R u37 Z1910 37),Z3105⟩,⟨⟨Z458,Z4065,Z458,Z458⟩,(R u7 Z1137 7),Z2205,Z3390⟩,⟨(R Z596 u92 92),(R (R Z1309 u28 28) u30 30),(R u48 Z2389 48),Z3615⟩,⟨Z775,(R Z1605 u127 127),(R u50 Z2760 50),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2767 56)⟩,⟨⟨Z293,Z3971,Z293,Z293⟩,Z958,(R u101 Z1937 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z467,Z4071,Z467,Z467⟩,(R u7 Z1148 7),(R Z2222 u123 123),Z3412⟩,⟨Z605,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2433 u112 112) u127 127),Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3902,(R u1 Z42 1),(R u1 Z42 1)⟩,Z833,(R u37 (R u1 Z1678 1) 37),Z2845⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3997,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1000,(R u56 (R u48 Z2025 48) 56),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z487,Z4117,Z487,Z487⟩,(R u56 Z1189 56),(R u37 Z2291 37),Z3452⟩,⟨(R Z678 u30 30),Z1367,(R u121 Z2525 121),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3922,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z876,(R u100 Z1847 100),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z370 71),Z4020,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1051,(R u121 Z2109 121),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨Z515,Z1222,Z2339,Z3519⟩,⟨(R u7 Z716 7),(R Z1496 u94 94),(R Z2644 u123 123),Z3762⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3949,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z913 u114 114),(R u101 Z1895 101),(R u121 Z2944 121)⟩,⟨⟨Z443,(R Z4045 u51 51),Z443,Z443⟩,Z1114,(R Z2164 u122 122),Z3352⟩,⟨(R Z569 u28 28),(R u121 Z1268 121),Z2374,Z3575⟩,⟨(R u71 Z751 71),(R u63 Z1572 63),(R u101 Z2732 101),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,Z801,Z1641,(R u50 Z2771 50)⟩,⟨⟨(R u7 Z305 7),Z3980,(R u7 Z305 7),(R u7 Z305 7)⟩,Z968,(R u101 Z1941 101),(R u121 Z3136 121)⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,(R u71 Z1163 71),(R u48 Z2230 48),Z3427⟩,⟨(R Z621 u5 5),(R (R Z1338 u92 92) u122 122),(R u48 Z2442 48),Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z339 7),Z4002,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1019,(R (R Z2061 u112 112) u120 120),(R u63 Z3225 63)⟩,⟨⟨Z491,Z4129,Z491,Z491⟩,(R u56 Z1195 56),(R u101 Z2307 101),Z3479⟩,⟨Z685,(R (R Z1391 u92 92) u123 123),(R u50 Z2544 50),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3930 u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u50 Z880 50),(R u100 Z1854 100),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z392 1),Z4025,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1064,Z2126,Z3321⟩,⟨Z525,(R Z1233 u120 120),(R u48 Z2343 48),Z3525⟩,⟨(R u7 Z723 7),Z1554,(R u56 (R u50 Z2660 50) 56),Z3776⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3955 u51 51),(R u100 Z187 100),(R u100 Z187 100)⟩,Z919,(R u101 Z1901 101),(R u57 Z3015 57)⟩,⟨⟨Z451,Z4052,Z451,Z451⟩,(R Z1124 u94 94),(R Z2169 u122 122),Z3373⟩,⟨Z573,(R u121 Z1276 121),(R Z2378 u112 112),Z3589⟩,⟨(R u48 Z765 48),Z1582,(R u101 Z2745 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z809 u112 112),(R (R Z1654 u92 92) u94 94),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,Z982,(R u37 (R u7 Z1971 7) 37),(R u121 Z3150 121)⟩,⟨⟨Z479,Z4088,Z479,Z479⟩,(R u71 Z1171 71),Z2253,Z3434⟩,⟨Z635,Z1355,(R (R u48 Z2456 48) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3910,(R u65 Z68 65),(R u65 Z68 65)⟩,Z864,(R Z1734 u36 36),(R u56 Z2869 56)⟩,⟨⟨(R u7 Z343 7),Z4007,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1023,(R u57 Z2074 57),(R u63 Z3231 63)⟩,⟨⟨Z496,(R Z4142 u51 51),Z496,Z496⟩,(R u56 Z1200 56),(R u101 Z2320 101),Z3501⟩,⟨(R Z701 u94 94),(R Z1468 u30 30),(R (R u50 Z2562 50) u58 58),Z3733⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z885,(R u100 Z1868 100),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4034,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1097 u30 30),(R Z2140 u58 58),Z3325⟩,⟨Z538,(R u57 Z1244 57),Z2348,Z3563⟩,⟨(R u71 Z736 71),(R u63 Z1562 63),(R u124 (R u100 Z2693 100) 124),Z3783⟩⟩,⟨⟨⟨Z261,Z3962,Z261,Z261⟩,(R Z943 u51 51),(R u37 Z1907 37),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z455,Z4057,Z455,Z455⟩,Z1129,Z2194,Z3385⟩,⟨(R Z593 u92 92),Z1282,(R u48 Z2383 48),Z3610⟩,⟨Z772,Z1591,(R u56 Z2755 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z817 1),Z1659,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u71 Z328 71),Z3989,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z994 u28 28),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z483,Z4100,Z483,Z483⟩,Z1177,(R u100 Z2264 100),Z3443⟩,⟨Z652,(R Z1363 u28 28),(R (R u48 Z2461 48) u64 64),Z3707⟩⟩,⟨⟨⟨Z87,Z3918,Z87,Z87⟩,Z869,Z1765,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4015,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1032,(R u121 Z2096 121),(R (R u63 Z3235 63) u64 64)⟩,⟨Z503,Z1210,(R u48 Z2332 48),Z3509⟩,⟨Z705,Z1473,(R (R u50 Z2567 50) u58 58),Z3758⟩⟩,⟨⟨⟨Z178,Z3944,Z178,Z178⟩,Z901,(R u101 Z1889 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z428 65),Z4039,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1102 u30 30),Z2148,Z3335⟩,⟨Z546,(R u57 Z1251 57),Z2362,Z3569⟩,⟨(R u71 Z745 71),(R u63 Z1566 63),(R u37 Z2712 37),Z3823⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3966,(R Z272 u5 5),(R Z272 u5 5)⟩,Z948,(R u37 Z1912 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z459,Z4066,Z459,Z459⟩,(R u7 Z1139 7),(R Z2217 u123 123),Z3395⟩,⟨(R Z597 u92 92),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u63 (R u48 Z2392 48) 63),Z3616⟩,⟨(R u48 Z776 48),Z1606,Z2762,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,Z795,(R (R Z1630 u30 30) u64 64),(R u56 Z2768 56)⟩,⟨⟨(R Z295 u69 69),Z3972,(R Z295 u69 69),(R Z295 u69 69)⟩,Z961,(R u101 Z1938 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z469,(R Z4074 u51 51),Z469,Z469⟩,(R u7 Z1149 7),Z2223,Z3413⟩,⟨Z606,Z1322,(R u48 Z2437 48),Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z334,Z3999,Z334,Z334⟩,Z1009,(R u48 Z2026 48),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z488,(R Z4122 u51 51),Z488,Z488⟩,(R u56 Z1191 56),(R u37 Z2296 37),Z3454⟩,⟨Z679,(R Z1388 u92 92),(R u121 Z2529 121),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3923,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u50 Z877 50),(R u100 Z1848 100),(R u57 Z2920 57)⟩,⟨⟨Z386,Z4021,Z386,Z386⟩,Z1054,Z2112,Z3317⟩,⟨Z519,Z1225,(R u48 Z2340 48),Z3521⟩,⟨(R u7 Z719 7),(R Z1497 u94 94),(R Z2645 u123 123),Z3763⟩⟩,⟨⟨⟨Z184,Z3950,Z184,Z184⟩,(R Z914 u114 114),(R u101 Z1896 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z444,Z4048,Z444,Z444⟩,Z1115,(R Z2166 u122 122),Z3353⟩,⟨(R Z570 u28 28),(R u121 Z1270 121),Z2375,Z3577⟩,⟨Z754,Z1574,(R u101 Z2736 101),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z806 u112 112),Z1642,(R u50 Z2772 50)⟩,⟨⟨(R u7 Z306 7),Z3981,(R u7 Z306 7),(R u7 Z306 7)⟩,Z970,Z1957,(R u121 Z3137 121)⟩,⟨⟨Z476,Z4085,Z476,Z476⟩,(R u71 Z1165 71),(R u48 Z2236 48),Z3430⟩,⟨(R Z623 u5 5),(R (R Z1339 u94 94) u122 122),(R u48 Z2444 48),Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z853 65),Z1712,(R u56 Z2863 56)⟩,⟨⟨(R u7 Z340 7),Z4003,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1020 u92 92),Z2064,(R u63 Z3226 63)⟩,⟨⟨Z492,Z4132,Z492,Z492⟩,(R u56 Z1197 56),(R u101 Z2311 101),Z3481⟩,⟨Z689,(R (R Z1392 u92 92) u123 123),(R u50 Z2553 50),Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3935,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z881,(R u100 Z1865 100),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z395 1),Z4026,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1067,Z2132,Z3322⟩,⟨Z529,Z1235,(R u48 Z2344 48),Z3528⟩,⟨(R u7 Z725 7),(R u63 Z1557 63),(R u124 (R u100 Z2681 100) 124),Z3778⟩⟩,⟨⟨⟨Z188,Z3958,Z188,Z188⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u124 Z3095 124)⟩,⟨⟨Z452,Z4054,Z452,Z452⟩,(R Z1126 u94 94),Z2170,Z3375⟩,⟨Z576,(R u121 Z1277 121),(R Z2379 u112 112),Z3591⟩,⟨(R u48 Z768 48),Z1584,Z2748,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z810 u112 112),(R (R Z1655 u92 92) u94 94),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z991 u28 28),(R u37 (R u7 Z1973 7) 37),Z3158⟩,⟨⟨Z480,(R Z4093 u51 51),Z480,Z480⟩,(R u71 Z1172 71),(R u124 (R u100 Z2257 100) 124),Z3436⟩,⟨Z644,Z1358,(R (R u48 Z2458 48) u64 64),Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3912,(R u65 Z69 65),(R u65 Z69 65)⟩,Z865,(R u100 Z1749 100),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z344 7),Z4008,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1025,(R u57 Z2076 57),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,(R u56 Z1201 56),Z2325,Z3503⟩,⟨(R Z702 u94 94),(R Z1469 u30 30),(R (R u50 Z2563 50) u58 58),Z3739⟩⟩,⟨⟨⟨Z158,Z3941,Z158,Z158⟩,Z891,(R u100 Z1869 100),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),Z4035,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1098 u30 30),(R Z2141 u58 58),Z3327⟩,⟨Z540,(R u57 Z1245 57),Z2349,Z3564⟩,⟨(R u71 Z739 71),(R u63 Z1563 63),Z2700,Z3801⟩⟩,⟨⟨⟨Z264,Z3963,Z264,Z264⟩,Z944,(R u37 Z1908 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z456,(R Z4060 u51 51),Z456,Z456⟩,(R u7 Z1132 7),Z2195,Z3386⟩,⟨Z594,Z1288,(R u63 (R u48 Z2385 48) 63),Z3613⟩,⟨(R u48 Z773 48),(R Z1603 u127 127),(R u56 Z2757 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z823 1),(R u37 (R u1 Z1666 1) 37),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z330 71),Z3990,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z995 u28 28),(R u101 (R u71 Z1999 71) 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z484,Z4114,Z484,Z484⟩,Z1182,(R u124 Z2265 124),Z3445⟩,⟨Z654,(R Z1364 u28 28),Z2488,Z3708⟩⟩,⟨⟨⟨Z88,Z3919,Z88,Z88⟩,(R u50 Z871 50),(R (R Z1788 u36 36) u51 51),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4017,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1044 u5 5),(R u121 Z2100 121),(R (R u63 Z3236 63) u64 64)⟩,⟨Z509,Z1213,(R u48 Z2333 48),Z3510⟩,⟨(R u7 Z710 7),Z1489,Z2630,Z3759⟩⟩,⟨⟨⟨Z179,Z3945,Z179,Z179⟩,Z902,(R u101 Z1890 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z430 65),Z4040,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1103,Z2152,Z3337⟩,⟨Z547,(R u57 Z1253 57),Z2365,Z3570⟩,⟨(R u71 Z746 71),(R u63 Z1568 63),(R u37 Z2716 37),Z3826⟩⟩,⟨⟨⟨Z287,Z3967,Z287,Z287⟩,Z952,(R u37 Z1913 37),(R u57 Z3110 57)⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,(R u7 Z1141 7),(R Z2219 u123 123),Z3397⟩,⟨(R Z598 u92 92),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u63 Z2394 63),Z3617⟩,⟨(R u48 Z777 48),Z1614,(R u56 (R u50 Z2764 50) 56),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
