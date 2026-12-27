import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2294600 : Store4 := (node (node (node (node (node (lf 155653) (lf 175926222913568) (lf 3440941) (lf 155653)) (node (lf 117110136316053) (lf 120960574849172) (lf 3359091) (lf 117110136316053)) (node (lf 106113677893785) (lf 123710025162911) (lf 106113677893785) (lf 106113677893785)) (node (lf 3959840787) (lf 8255266875) (lf 3959840787) (lf 3959840787))) (node (node (lf 24740957888517) (lf 1753287) (lf 3440955) (lf 24740957888517)) (node (lf 6789122479188201341064) (lf 15101272217) (lf 3441023) (lf 6789122479188201341064)) (node (lf 3557072901) (lf 1013430876934635680) (lf 3557072901) (lf 3557072901)) (node (lf 12953526453) (lf 210015244632158) (lf 12953526453) (lf 12953526453))) (node (node (lf 3288473609) (lf 7315497029) (lf 3342667) (lf 3288473609)) (node (lf 85837127537679366701088780) (lf 53332555702301) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103365905588364) (lf 8389501005) (lf 103365905588364) (lf 103365905588364)) (node (lf 103916399665325) (lf 3449251) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 29138736029715) (lf 5839167571) (lf 3277149) (lf 29138736029715)) (node (lf 12819095703) (lf 139103322218653) (lf 12819095703) (lf 12819095703)) (node (lf 12953460911) (lf 15973843120) (lf 12953460911) (lf 12953460911)) (node (lf 7084401006900703232156) (lf 3375385) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 2483101701) (lf 869299194305118384) (lf 3391797) (lf 2483101701)) (node (lf 1677910035) (lf 1540278906820018198) (lf 3252619) (lf 1677910035)) (node (lf 123708011454621) (lf 1144036915530088606) (lf 123708011454621) (lf 123708011454621)) (node (lf 169328347856916) (lf 208915598884972) (lf 169328347856916) (lf 169328347856916))) (node (node (lf 112160656195725) (lf 118761216065732) (lf 3408193) (lf 112160656195725)) (node (lf 1269787) (lf 104576584825608357357961242) (lf 1409068) (lf 1269787)) (node (lf 1507504) (lf 195720318058532) (lf 1507504) (lf 1507504)) (node (lf 1531963) (lf 17114579134) (lf 1531963) (lf 1531963))) (node (node (lf 9731940489) (lf 14832771277) (lf 3227987) (lf 9731940489)) (node (lf 121508719763613) (lf 68725718491165) (lf 121508719763613) (lf 121508719763613)) (node (lf 7449485359) (lf 16980484269) (lf 7449485359) (lf 7449485359)) (node (lf 139100906021037) (lf 3178761) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 15944596496389) (lf 5839151123) (lf 3342687) (lf 15944596496389)) (node (lf 53330676293663) (lf 1826911) (lf 53330676293663) (lf 53330676293663)) (node (lf 106114751766673) (lf 15839396016) (lf 106114751766673) (lf 106114751766673)) (node (lf 140200686117051) (lf 3522841) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 1122313) (lf 869298094524989600) (lf 3522869) (lf 1122313)) (node (lf 5838725143) (lf 14564384981) (lf 3375485) (lf 5838725143)) (node (lf 123708011454609) (lf 1585320401323032608) (lf 123708011454609) (lf 123708011454609)) (node (lf 103366442524820) (lf 139104127525053) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 148437157003280) (lf 118761216049288) (lf 3522881) (lf 148437157003280)) (node (lf 10404368998033204142098) (lf 1810525) (lf 1572928) (lf 10404368998033204142098)) (node (lf 12349472904) (lf 196819963920422) (lf 12349472904) (lf 12349472904)) (node (lf 12752224443) (lf 3227907) (lf 12752224443) (lf 12752224443))) (node (node (lf 7674638256168252833928) (lf 15906480269) (lf 3424597) (lf 7674638256168252833928)) (node (lf 2080595991) (lf 123709890977949) (lf 2080595991) (lf 2080595991)) (node (lf 12819243183) (lf 1957999) (lf 12819243183) (lf 12819243183)) (node (lf 139101174472885) (lf 3244303) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 46730922074117) (lf 1531274456545771540) (lf 3514795) (lf 46730922074117)) (node (lf 35736342700049) (lf 69825498701855) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581233) (lf 203417839091762) (lf 1581233) (lf 1581233)) (node (lf 140200551866527) (lf 3326235) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 1187977) (lf 1459212463857246212) (lf 3506487) (lf 1187977)) (node (lf 10330320810210796666888) (lf 14564384921) (lf 3506557) (lf 10330320810210796666888)) (node (lf 8265006124671490523280) (lf 1013431976714764496) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 3422871575) (lf 139104060407996) (lf 3422871575) (lf 3422871575))) (node (node (lf 1187857) (lf 1679437) (lf 3195211) (lf 1187857)) (node (lf 102265185861787) (lf 53332555767885) (lf 2064508) (lf 102265185861787)) (node (lf 1417261) (lf 1941613) (lf 1417261) (lf 1417261)) (node (lf 106115557187765) (lf 3293443) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1812127763) (lf 1843409) (lf 3408215) (lf 1812127763)) (node (lf 10805829787) (lf 139103322218709) (lf 10805829787) (lf 10805829787)) (node (lf 35737416622125) (lf 17047609518) (lf 35737416622125) (lf 35737416622125)) (node (lf 103915996946589) (lf 3178773) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 83417800140907063963435012) (lf 121510330671253) (lf 3359079) (lf 83417800140907063963435012)) (node (lf 123705863954589) (lf 12913288357382577635358) (lf 123705863954589) (lf 123705863954589)) (node (lf 3959857203) (lf 8389615675) (lf 3959857203) (lf 3959857203)) (node (lf 175926222913568) (lf 3490077) (lf 175926222913568) (lf 175926222913568))))) (node (node (node (node (lf 17314234372) (lf 175926222913568) (lf 3457325) (lf 17314234372)) (node (lf 117110136348821) (lf 1761367) (lf 3391859) (lf 117110136348821)) (node (lf 123705863938201) (lf 140202833862815) (lf 123705863938201) (lf 123705863938201)) (node (lf 1482805) (lf 8255135803) (lf 1482805) (lf 1482805))) (node (node (lf 42334217805837) (lf 14564335815) (lf 3522875) (lf 42334217805837)) (node (lf 7969822186296669536392) (lf 6241869851) (lf 3539327) (lf 7969822186296669536392)) (node (lf 385063) (lf 892997) (lf 385063) (lf 385063)) (node (lf 12416622745) (lf 1720444884832075870) (lf 12416622745) (lf 12416622745))) (node (node (lf 5435957257) (lf 7315628109) (lf 3178833) (lf 5435957257)) (node (lf 10478164982626875818004) (lf 68725987057693) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 129754989985965) (lf 8389500973) (lf 129754989985965) (lf 129754989985965)) (node (lf 103916399665309) (lf 3514795) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 46730922074131) (lf 6107603027) (lf 3211615) (lf 46730922074131)) (node (lf 14966841503) (lf 139103053717709) (lf 14966841503) (lf 14966841503)) (node (lf 1450159) (lf 130857723101360) (lf 1450159) (lf 1450159)) (node (lf 9298010295745849426076) (lf 3408153) (lf 9298010295745849426076) (lf 9298010295745849426076)))) (node (node (node (lf 4630585349) (lf 869299194305118368) (lf 3424565) (lf 4630585349)) (node (lf 2080579607) (lf 122060287959190) (lf 3449251) (lf 2080579607)) (node (lf 106113677861009) (lf 1843297) (lf 106113677861009) (lf 106113677861009)) (node (lf 1387137825643986964) (lf 208915598884956) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 112161730035853) (lf 114362498449544) (lf 3440961) (lf 112161730035853)) (node (lf 32437673631771) (lf 14967087323) (lf 105565196386356) (lf 32437673631771)) (node (lf 1441928) (lf 909351) (lf 1441928) (lf 1441928)) (node (lf 1414197357163462698) (lf 140203706269886) (lf 1414197357163462698) (lf 1414197357163462698))) (node (node (lf 14026940553) (lf 15906513101) (lf 3277139) (lf 14026940553)) (node (lf 8117414157133615939732) (lf 105180088500219139439820828) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3154468903) (lf 15906480301) (lf 3154468903) (lf 3154468903)) (node (lf 139100906021021) (lf 3211529) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 29139004497941) (lf 12470404365078758055954) (lf 3375457) (lf 29139004497941)) (node (lf 35736342732825) (lf 69825498701915) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953460909) (lf 1007699) (lf 12953460909) (lf 12953460909)) (node (lf 140200686117039) (lf 3195163) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 13745036271621) (lf 1613893) (lf 3359031) (lf 13745036271621)) (node (lf 10256777031044749778962) (lf 119311441764505) (lf 3391869) (lf 10256777031044749778962)) (node (lf 7084274890716363292816) (lf 123710025212121) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12617973941) (lf 16980476124) (lf 12617973941) (lf 12617973941))) (node (node (lf 1302673) (lf 181426532859980) (lf 3547567) (lf 1302673)) (node (lf 10404369013426501148690) (lf 53332555817045) (lf 1736788) (lf 10404369013426501148690)) (node (lf 32438747504683) (lf 7315742763) (lf 32438747504683) (lf 32438747504683)) (node (lf 104466222637210) (lf 3252619) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 1543675923) (lf 53331750395921) (lf 3490133) (lf 1543675923)) (node (lf 6375596059) (lf 139103053766869) (lf 6375596059) (lf 6375596059)) (node (lf 16040468655) (lf 69826438324271) (lf 16040468655) (lf 16040468655)) (node (lf 106115557073053) (lf 3260687) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 46732801155093) (lf 1531270608053633044) (lf 3539297) (lf 46732801155093)) (node (lf 53330676293657) (lf 69825364418591) (lf 53330676293657) (lf 53330676293657)) (node (lf 1450129) (lf 8523849851) (lf 1450129) (lf 1450129)) (node (lf 864796144299262110) (lf 3391773) (lf 864796144299262110) (lf 864796144299262110)))) (node (node (node (lf 1253513) (lf 14295867589) (lf 3522871) (lf 1253513)) (node (lf 1261025489527685140) (lf 15101272277) (lf 3539325) (lf 1261025489527685140)) (node (lf 29140078338053) (lf 1013431976714764448) (lf 29140078338053) (lf 29140078338053)) (node (lf 20804157478) (lf 2089087) (lf 20804157478) (lf 20804157478))) (node (node (lf 1140957193) (lf 5436448837) (lf 3244363) (lf 1140957193)) (node (lf 1286173) (lf 68725987057749) (lf 2080894) (lf 1286173)) (node (lf 59926672416811) (lf 8389501035) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115557187757) (lf 3326211) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 5570224147) (lf 15101206673) (lf 3490135) (lf 5570224147)) (node (lf 12819112095) (lf 123709890928797) (lf 12819112095) (lf 12819112095)) (node (lf 35737416605713) (lf 16040960209) (lf 35737416605713) (lf 35737416605713)) (node (lf 139100905971885) (lf 3195157) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 83418980732527781374738436) (lf 120960776315076) (lf 3359083) (lf 83418980732527781374738436)) (node (lf 106113677910169) (lf 123710025195735) (lf 106113677910169) (lf 106113677910169)) (node (lf 3557187603) (lf 8523833451) (lf 3557187603) (lf 3557187603)) (node (lf 21475369008) (lf 3522845) (lf 21475369008) (lf 21475369008))))) (node (node (node (node (lf 872488965) (lf 106115691421881) (lf 3178801) (lf 872488965)) (node (lf 116560313417877) (lf 1540282755446358086) (lf 3424627) (lf 116560313417877)) (node (lf 106113677893777) (lf 140202699612375) (lf 106113677893777) (lf 106113677893777)) (node (lf 1387137825643986964) (lf 2072701) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 95118293082253) (lf 14027366537) (lf 3350935) (lf 95118293082253)) (node (lf 7969822190145161576584) (lf 6376087579) (lf 1245208) (lf 7969822190145161576584)) (node (lf 12416589961) (lf 892965) (lf 12416589961) (lf 12416589961)) (node (lf 12953526425) (lf 17114710238) (lf 12953526425) (lf 12953526425))) (node (node (lf 5436219409) (lf 7315496973) (lf 3211601) (lf 5436219409)) (node (lf 10478164982626875768844) (lf 68725718556749) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 3288719403) (lf 68726792233005) (lf 3288719403) (lf 3288719403)) (node (lf 139100906021045) (lf 3547567) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 29139004465171) (lf 5704933395) (lf 3277151) (lf 29139004465171)) (node (lf 1318945) (lf 139103053717661) (lf 1318945) (lf 1318945)) (node (lf 12953460909) (lf 130857723101360) (lf 12953460909) (lf 12953460909)) (node (lf 106115691405487) (lf 3424537) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 2483200005) (lf 869299194305052832) (lf 3473717) (lf 2483200005)) (node (lf 5838675991) (lf 122060220711062) (lf 3187075) (lf 5838675991)) (node (lf 123705863905425) (lf 53332690051105) (lf 123705863905425) (lf 123705863905425)) (node (lf 1387137825643986964) (lf 1711436586065690716) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 253969) (lf 118760544960648) (lf 3473729) (lf 253969)) (node (lf 32437539397651) (lf 14832853147) (lf 1474612) (lf 32437539397651)) (node (lf 1507464) (lf 581671) (lf 1507464) (lf 1507464)) (node (lf 1414197357163462682) (lf 3162371) (lf 1414197357163462682) (lf 1414197357163462682))) (node (node (lf 11879587985) (lf 15906480325) (lf 3375445) (lf 11879587985)) (node (lf 1302559) (lf 123709890978005) (lf 1302559) (lf 1302559)) (node (lf 7449468971) (lf 139104127393965) (lf 7449468971) (lf 7449468971)) (node (lf 106115557138605) (lf 3162383) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 46731190542357) (lf 1744981) (lf 3408225) (lf 46731190542357)) (node (lf 53328528777241) (lf 69825498701911) (lf 53328528777241) (lf 53328528777241)) (node (lf 11879686289) (lf 1007667) (lf 11879686289) (lf 11879686289)) (node (lf 140200686117023) (lf 3244315) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 145136608681988) (lf 5704884293) (lf 3408183) (lf 145136608681988)) (node (lf 1253401) (lf 15101272279) (lf 3416479) (lf 1253401)) (node (lf 8264866511433774596240) (lf 123709890961617) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12349513876) (lf 16980476092) (lf 12349513876) (lf 12349513876))) (node (node (lf 1433745) (lf 1794253) (lf 3227973) (lf 1433745)) (node (lf 120407194837147) (lf 68725987057755) (lf 1753174) (lf 120407194837147)) (node (lf 58827831877675) (lf 7449960491) (lf 58827831877675) (lf 58827831877675)) (node (lf 104466222637210) (lf 3260675) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 1812111379) (lf 184723389906960) (lf 3539285) (lf 1812111379)) (node (lf 6375596055) (lf 139103053766813) (lf 6375596055) (lf 6375596055)) (node (lf 16040583343) (lf 8523735087) (lf 16040583343) (lf 16040583343)) (node (lf 139101174472877) (lf 3326223) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 46732801187861) (lf 12544200348022960848916) (lf 3424613) (lf 46732801187861)) (node (lf 53330676293649) (lf 12913153249393756520478) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953460881) (lf 8389615723) (lf 12953460881) (lf 12953460881)) (node (lf 1144019321196232862) (lf 3440925) (lf 1144019321196232862) (lf 1144019321196232862)))) (node (node (node (lf 1155085) (lf 14228750533) (lf 3359035) (lf 1155085)) (node (lf 1261025489527685128) (lf 123709622493337) (lf 3359103) (lf 1261025489527685128)) (node (lf 3557138469) (lf 1013431976714698912) (lf 3557138469) (lf 3557138469)) (node (lf 20804157462) (lf 210015244730478) (lf 20804157462) (lf 20804157462))) (node (node (lf 3288473613) (lf 6241787981) (lf 3260747) (lf 3288473613)) (node (lf 51129237069845) (lf 53332555767837) (lf 51129237069845) (lf 51129237069845)) (node (lf 11068262641749675245580) (lf 7315742765) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 106115557187741) (lf 3350935) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1220629) (lf 1712273) (lf 3539287) (lf 1220629)) (node (lf 14966595743) (lf 139103322218701) (lf 14966595743) (lf 14966595743)) (node (lf 1369121227842879504) (lf 16040960177) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 139100905971869) (lf 3211543) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 99516339658901) (lf 120960776315028) (lf 3285391) (lf 99516339658901)) (node (lf 123705863954585) (lf 140202833862875) (lf 123705863954585) (lf 123705863954585)) (node (lf 483379) (lf 8523833435) (lf 483379) (lf 483379)) (node (lf 21475368992) (lf 3490079) (lf 21475368992) (lf 21475368992))))) (node (node (node (node (lf 1409359877) (lf 106115691389089) (lf 3375413) (lf 1409359877)) (node (lf 1237015) (lf 1540282755446358038) (lf 3539315) (lf 1237015)) (node (lf 123705863938193) (lf 140202699579551) (lf 123705863938193) (lf 123705863938193)) (node (lf 169328347856932) (lf 1711436586065690716) (lf 169328347856932) (lf 169328347856932))) (node (node (lf 112711552966797) (lf 14564335753) (lf 3375425) (lf 112711552966797)) (node (lf 7969822190145161560200) (lf 6107586587) (lf 1277980) (lf 7969822190145161560200)) (node (lf 12349472904) (lf 565285) (lf 12349472904) (lf 12349472904)) (node (lf 105565532881048) (lf 17114710206) (lf 105565532881048) (lf 105565532881048))) (node (node (lf 82209907429036952849055752) (lf 14027432133) (lf 3244369) (lf 82209907429036952849055752)) (node (lf 103914654638229) (lf 68725718556701) (lf 103914654638229) (lf 103914654638229)) (node (lf 3288719399) (lf 16980484301) (lf 3288719399) (lf 3288719399)) (node (lf 103916399599773) (lf 3383707) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 46732801122323) (lf 6107619411) (lf 3318163) (lf 46732801122323)) (node (lf 35736342749209) (lf 139103053652125) (lf 35736342749209) (lf 35736342749209)) (node (lf 1450157) (lf 15973613744) (lf 1450157) (lf 1450157)) (node (lf 106115691405471) (lf 3490073) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 4630683653) (lf 869299194036617376) (lf 3506485) (lf 4630683653)) (node (lf 5838659603) (lf 123709622509781) (lf 3219847) (lf 5838659603)) (node (lf 123708011454617) (lf 1585320401457348640) (lf 123708011454617) (lf 123708011454617)) (node (lf 169328347742228) (lf 208915598770268) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 385055) (lf 118761216065672) (lf 3506497) (lf 385055)) (node (lf 50031738724379) (lf 122060556427418) (lf 1523770) (lf 50031738724379)) (node (lf 12349472904) (lf 7449665575) (lf 12349472904) (lf 12349472904)) (node (lf 105016045559963) (lf 3195139) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 14027071633) (lf 15906611405) (lf 3391829) (lf 14027071633)) (node (lf 2214846487) (lf 139103322218715) (lf 2214846487) (lf 2214846487)) (node (lf 7449468967) (lf 138554371571884) (lf 7449468967) (lf 7449468967)) (node (lf 106115557138589) (lf 3211535) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 29138736029701) (lf 1531274456545771588) (lf 3490145) (lf 29138736029701)) (node (lf 53330676293661) (lf 53332690001951) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953460881) (lf 679987) (lf 12953460881) (lf 12953460881)) (node (lf 140200551866543) (lf 3277083) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 10268844169) (lf 5704818693) (lf 3424567) (lf 10268844169)) (node (lf 10330320810210796666888) (lf 123709622509721) (lf 3441021) (lf 10330320810210796666888)) (node (lf 8265006124671624773784) (lf 123709890896033) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12617949332) (lf 16980345020) (lf 12617949332) (lf 12617949332))) (node (node (lf 11678236816) (lf 1786060) (lf 3211591) (lf 11678236816)) (node (lf 120409073885339) (lf 68725718605909) (lf 1835104) (lf 120409073885339)) (node (lf 1342130966160048171) (lf 13355992209000642732074) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 12617998490) (lf 3285391) (lf 12617998490) (lf 12617998490))) (node (node (lf 5570207763) (lf 15101206733) (lf 3359063) (lf 5570207763)) (node (lf 10551960966121102983190) (lf 123709890928845) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 1450033) (lf 17114718383) (lf 1450033) (lf 1450033)) (node (lf 139101174472861) (lf 3457297) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 46732801122309) (lf 1531274456545656852) (lf 3457381) (lf 46732801122309)) (node (lf 106113677910173) (lf 12913288357932669026334) (lf 106113677910173) (lf 106113677910173)) (node (lf 434227) (lf 8389615707) (lf 434227) (lf 434227)) (node (lf 1581121) (lf 3473693) (lf 1581121) (lf 1581121)))) (node (node (node (lf 24740957921293) (lf 21878194247) (lf 3391803) (lf 24740957921293)) (node (lf 1261025489527668744) (lf 14564368537) (lf 3383707) (lf 1261025489527668744)) (node (lf 3020201989) (lf 1013431976446263456) (lf 3020201989) (lf 3020201989)) (node (lf 20804059158) (lf 210015244730462) (lf 20804059158) (lf 20804059158))) (node (node (lf 2214731785) (lf 6241755205) (lf 3293515) (lf 2214731785)) (node (lf 10477894764999764770828) (lf 68725987057741) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11068532859376786243596) (lf 68726792478765) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 139101174472891) (lf 3416479) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 15944596496403) (lf 15101206673) (lf 3359067) (lf 15944596496403)) (node (lf 12819095707) (lf 123709890863261) (lf 12819095707) (lf 12819095707)) (node (lf 11879702701) (lf 15973843152) (lf 11879702701) (lf 11879702701)) (node (lf 139100905906333) (lf 3277079) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 117108525703317) (lf 118761551593620) (lf 3482023) (lf 117108525703317)) (node (lf 123708011454623) (lf 140202833862871) (lf 123708011454623) (lf 123708011454623)) (node (lf 417811) (lf 8523833403) (lf 417811) (lf 417811)) (node (lf 175926222913568) (lf 3309867) (lf 175926222913568) (lf 175926222913568))))))
set_option maxRecDepth 524288 in
private def p2294600 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54624f841c809b01340a8457d85fe096414a831882db0aec2be853682bf05b40af803689df127c27744f789ee062213ac275071514f61ce838706a214f2202c49f0809102e03a840a8b0701d4263458186e60e2a1e9c47d07a515fe0d282108afb0dac1c3457b84c209c208cc373023115e61b48577849e08da2bac17709d515ce1c5857186d609ba205c1890233102c08c838a8adf021c2b6c2e9051515ae0b98019025d15a61b9839e886b122421a4567803604ba2b2c1650411158e0c4856189e609c22afc3790abb0b0c1c54441888208ca26ac4d503f9156603985588ab707040cb455987ce027a04cc3e70131154e0bc846087cf0f9c238840f0311153e148827c8a8f0b4c1574537857609c2291c17d03f2147e26a84608a370dac1384089811602242664517831613de1b7827089a30e3413ac27504e11186046819c87d303b4188419983320f9a1f2c48b07c90f161e283e8879f0f3c01843c7878e0234202443b887608ca22bc0eb03f9113e27b844e88a709841374451861a026a21ec461076f08cc1db843c887311c41f344018ab20e221fcc3790712136c0fd43d985a60a021d6c49f08ad01ee001807b075a12341ec417585f60c620b1c163006d02ce0ba80b287ef0d1c11b43c386e60e2208cc48b092d02e606f80b8822f045c019811887830dfc0d543bf86ae058c1b343b386f214041c54275892e079e245845083cb0db41c5413d84c60adc13a41038342147a06cc439046500060008536817f0f0c1fc40a582f20632050c1ef03e200da042c2ff075100fe03f854e801707940f3400985da0e7a003c0d9036d000600080870086010401f8009000e002c0028011010a029405d80a0814b021c05284a70346060c28b84b10a6a04f425483f70971029605f84a6810b004400580070012021405d83b3014903ee17280c183960e5a052c08708a502160008087007e00e4004800700160014008810308a6148c0438085053e029407d84b0810b148c04384b30962146c25b82bd01820fd41e0845108020212081c4a70002010401f8007000a02fe26880be81470d0c1c7401383ba0e5a000c013094a00440058007007e010c04380010aa602860d184a700fa028405181030a4a12dc2a6840103ba113c25c83bf0576151a0b0c2e503ae0e5a07dc0fb006e058409745538002021c0098009000e002c00883b30aa515661cf855789fe12422aac1eb03da00da2a9c4a508a7148c25384b1095a040405285250802114c1e1840f07dd154627982728a9f0b9413e43b3808200fc004800707651526279818c87670ecc2564541869215021f9c49507e50006009800109490e661a483988a7b0ce41b1452b82ce0d241b4411386320c8406e81128813059c0984001800e002401f852b000201041d9c18f07661022299c37309570d0c1c4441386f20e2a200c53d0a290fee1b5838a8003004c252800109610fbe0bb818a854705040a182510051079e0f38036810b02140514001802200040d28532833311c424c415182a2036c01b413f878a0fea09ec1d10a99000600084a88167058401b4001802215242558199008200fc0168009000e0014000818f080e102c1e383c108260fd420080c5027e04f41518243066608cc21e83b707de152c059454d8346064a2a5c17d03350fde1a182c707ee04fa2a4c1a30259151e23683108a8b0b0c062453d84c209ca201c34907290fde062840308fe0fda0ccc0130a7a12940038009007e01040cc81850a570044295454385fe0a2a29ec0130a7a12922a0c1d5072914fe163838c8a7b0044291812c8a770f741f5c48f07d514e6158827c8a6f004c252453582ca0684093453382ca049a0c2c1f9030a14c60ae84288a5f07340c9452d8342064a28bc4ad0a2e12ca295c527025914a612c822e8a4f068c2564525853e12ca291c1a50961148612c83208a3f07440c9451d83a20e5a28dc2a1021e029228cc3c108a209da195c32b073912ae25581a502e204ba28bc081053e028a23ac3c108ea0ca228ac2990969144e17f83a48a2305c41b3450f89fe11aa286c09b07c3104c24f83e08a1700c411983cf091e10e2284c1fd09aa0672283c2db04f9141617283968a070b6413e450189b6080a27dc30f085e11be238846e89270c3c249849508d9127627d849c88370f1420d44ff893e127227ec4a1082f122c20b44fb893e109a208c3c5082113e620484f7892a0f8a240c3710716120424f849089eb13d424b83c1081611440c3832704dd13d61c5838f06da0c94191818704de13ce271840e89e30b1c1c544ef89020dc21e4c031002a0f3424683c889db020c0cb43d58386065a1dec031077a0f52275c11d030d04ee0d58389027607ea274c0f303f9139e0bc838d0312139625f849689c70f0c22944e182f2062226fc4db03f9137607981fd0716136e21484d9892a124a12fc25f0639135e0d0820888f3127c23c44d5884e134e24f841289a30ecc1f944cf818a030c01080ad015613360018031075e123c1e743b3877e10a40fc43b180060ecc1d8447788fe11da265c179030d13260bb8186898f05dc0c44431878a10c2262c495089d130e019803503e5130600182330762122421d44bf8782102a25ec37907110eee00183bd07751016209819c82bb12542044107806205741e6848d080903e608380f9006d) (ReplayFast.packedGroup 6 0x12a41418615094e134c27f843f005a11b4262847f0316127c2f5418b812a024c1d783dc805b134c21f84ff02ee080404a818b0059080603b821700f213cc13b418b82ee033a016c2830059053e141811d0992101c20784bf09a613fc271842b087e07ec0fe8599029e056c0ac806704ca11fc11f830c829f07ec2cc815b02b210cc04940cf80ce185a022c0f504020114188407980ee062a017c02f04e20dac30c839d07be053c1e9402f80a6024c1ee83df07b60f4c03c814f001e15c2016c3bb076a0ebc1ef8093005e00b4067849506f6120a30ac0ef0c2916b62d685c1880e109c26381fb00ee056c266c159099916b617684d3075a13fc21285c107430cbc1d0430d861a16b41cf45ff811e17fa2b7c4d309fe06742b785688c0b03bc30245a98b5210fa30cc26104ca024a23fc06708fd185e13285628c2b12cc256861380ea18462d381fc836f06dc2c3460f80860c42306c4df0b0115c62b8839c8c1702040ca460984ba08ba303c4310565181626f855c8c0707140c94601897216ac25a456d8ada12d211ec2eb047910861eb84208bff003403d44f782ba131427b44ef86fe05e427745fd86f213ba2e0c2ed0b5d16362e081fa861f03a4187449d85661274242449386e6124a068c0d10b1917ee25785f98952009c253434b869612a22fbc305074917d616b82368b8303a42e0421b843608da2f9c39709f20b4c11b45f185aa08da282c1df0a090b2e1a082ca8bdf0b4c17182368bdb129c2f5c027095d046608c81868bd312cc25382e5097116a617685a88bcf02342cf43d581060f522f2c1bf0729178e0ad850a8bc303640ac815b079d148e07585228bbf07ec26d8532832301f40c8451780e60aec1c3849b092e10440f38516836f15bc1cf415f80e61292013c1c70362009c0db80df02bd16961b98008836f071c0db40b782ee1182013c027038e0502013c0b7004d0d361a68236804f009c11b44f98b4a0e520c7c4f9031d02de0e380b7036d177603982708bb7018c23f424b86ce092c1b045d9897e125c29945d7857609da2eac341057e0e3a1f0c3e103390d2e1a582368ba70af403a82610ac517461698392889f01b422745ab85760dcc1c5849109fe0022297c2ed0b550e0e0d0852e85530e0c15445cf854216521b8c46108360dc2227c2c7089d1676046859c8b9b135421245cb838a0e5a2e4c4e5071d15960ea8564866f04d419b45c7887a16d2142c2ed00120dac14245c584c20b1c03684d08ae70b441574355898a13642b9424d86aa0e7210ec24d043916fe27184970b7d125624a83ce8b870fc41e145c181ea06ac0a284cc89270b0c249455d86e61572290c29b0a4116fe28d838689db0764276443d86ea10f22dec375067e0e221fdc4d9098a0aec1fd85368b7712742744539831214e41c545b981e60aec187428986de0a22287c39f0a1e0c3a27ec39d09fa067a038c06300e20eba283c0830a0d16de15a8377071516d61c5838904860ad421d453980ba14e2225c18f030e01bc22545b385b60c6a2b0c3cf07720ebc22580610311079615d807303ca126c24b841103ce13da0f2c07303ca0e2c23e836b0ac1124e249838a8b63137c1e1427f80ba09fa286c50d087d14c629884e88b53106420b83fd094216a22d6c37b0b5916be13082848b5b0df428543598692076c1ca415386d20d7c0a983588b5713a421383ad09fe16a6143836b00110f9e1f3809a8b4f10a40ae84c68a6314c40c445a5849e0e5a2bdc57b0b470ac41cb416f82de08422d0c3fd081d167e039845e889f03ac138844f01351676076809a8b3710c4274459981d207f20c5c1210315146623085190b09058e0b981628b2f07040c9459584b208c22c9c07f04f916461b6839c82ff05fc1d745018a020e3a2c7c4e5030d16360d6805907e306ac0d6833301620fc4220451987fa106206ac2bb01aa0e1a26ec2bb09b90aa605782a881ab146424b40cf819e0354187458b82fa022c0ce458985fe162221ec33b07110d4e1a9839c859710f416540d181a206b22c4c2950635080e079820287a3095c18e42b381de07f20c0c18104ca0f4211ec2b3061d08ee11e823b04ed09ce06c823f84e208fc139453b81ce07f2154c26305660bac154449f86fe1256178839e891f01cc244448d885213a20c6c411023a0632245c263056609c2244c4e10a6207f2243c06d057a09c2242c37f0011120e15982b908810f1e1e3840688a302341308407081e0eb421c84e30b0a1144138439983aa0e6223fc26504e111f6039818888f70cd4001c00307fe04da238c0b10a76024a233c1330999117e0bb843f0312116e0ae8414889705ec1d84281849e09341404449855a06da21fc177033910960bb819a87e310941f8423388ce08ca001c46700050ed623e83b484d7122413540d9891e03621d7c48f075d0f6e24783da8063123401843d789160f5a1e8c49507a1107e24a841e81af11c406b43fd88e2116a023c47f008d0cde24f83368553127c1544371890e0dc21ebc48506e10f462418370866f11ec19b42a988be0aa2135c44904d50f36225826a846710fc11940d787fa035a023c3d7008d00c61e6803087730f4401840038772000a1dac3b50005161e0be819c8b0b0984046828688670f7c1e9c3d30061102e163840a884701cc27043af875e000a20ec4330845)) (q (ReplayFast.packedGroup 6 0x12e4021829b06e6000409e84a90a0e129c07585b103fa0ce4213825902ce13fc1b18351073904f625c804305360004299849109fe00fc2b480e501d60ba42d984a6808712cc01884b304b212e40a48283027a0bc4257817d0952059c00081cb06e6087421384290086134c0a884d903020adc162858b0b8508760be800106e607ec0fe853b01e2093408384a3028a10740d5413d80020dcc01f85330bbe056411e849b092e10c40f382f5056e098c240817f00e2085c09e4149897200040e584b5011a08742fc84af02fa161c28c84d305e6109c0a4421d80020234299849109a60c4410e832f033d0c3e12c830f0225003e0078414874303ac1c3c06b0a190bd61b984dd03fa07ec07380f102b20f4c1de8465067e0bd4200437d89da129a126c24d020d0cfe1a2833f088109d615b826304e90b2e1b9841509a6105c20f84d9084e12840d6843d0786160422b8569054a0b2a1bdc21306510bc600082f109710a26299811d0bbe126c0ac8289086214ea1b3c36701d601ac244436782f20dcc213842902a213fc0ae84d9035a15a427083c30826034c152806106cd087604684d3075a087218bc06b08bd0a76075806b0c210a26299815b09360ee4208844a843b0a2423041ff811a14ba0a9c52b0951053e043856c805f0b342fa402d869212a2000c14f095a0e6c0fb84a5000200b425c802f003609642ca852b042612a408e84c9081a11dc194833902a500be0fb82a1000100b60a784ad06e600b4017414f829e068c252414f843a0e6c0fb84a509660204000829d029e140c25c414f894a0874259839b03ee000414e808104fa0ac41b9801b014e0e2c0728317093610c40ff8157029d0d9e12183f086a70fcc062421d806212941cd826d04390cae1f0830c8623134c27f859108c1062e0c584a4861f0064304406780ce05ee0bd8188861b03ac036809a85e3072c2fc42a9858a0d041c3414986e607ec0fe8149055108f6073823c85d705dc23e42a981e2041a0ccc0eb00da13c40cc809a839703ac0e5429389b613c2142c3f7046e0b741c9421d803609642e7821d02a504b600d812c84ef0dfc25781c504df0e5c1ca82cf07ed094e15b838a842b056410a4031806212da11ec0f1079d08ee0be84ae80630e6c0fb826d006105260a3814909f9053e1b9836706d20d4419c814f0739010e1b98427085213fc26c853c8063000401884a5008612e20a7c557070d010e1b984dc806312dc0a7804304a6077425382bd00da03cc159823d085e11bc079823b006109960a38106847b10ac21783e508de183c04f423b85e20c3c287846d098a146a018c311047a109c21484ff098a08ec01840438b46094c2dd8253029e0994079823d061e0c442748429085613141f2804304de08ea021c0f30062010c04f826f80ba065a018c255088a110c06c803106f60d4a132c59b08e5053e0a784ac84a70004252414f829e12c210ac5bd0bc5072e163860c838f01ac2d382b28327098c13280b08323085413b414f8966053c00084b7094a079425c414f8002129425b84b301e6123c257814f05620af406084a6829f000425284b7096601cc27b848c819f0df4175839e8003000425d40478b32011a032c17d07ad01661c5836b09e9011e2f081fa808b13ac1a185c8807f0d0c2d8402f880e12442648325078500b626984ff06561092000c001096d003e0ae857480131764275400189620004016800f000200bc00484ac805f12b4000800f005e05dc25c856f06e605dc20384910a7100be2568293001309b404a8177097212d43028008801f003c000802d8346182a007c4ad001e000401684b505da00bc07782b30b9a109c1d684ff07420a12017c38504da129c2f48592805b0254141803f094e0acc21384d3087e10bc237842902ba1324263800d00ba01941d7827d07ba0ac41878092801f0a7c000c001096500262d284a30822106c26381870bfe10fa000c047000212c400484b90c0a16ac0074009812a00242d584b88013060c00480cf00b2071c016400f812a0aec2c0849908de0c3c24b81e706e6124427f839d093610c426981fb008a052401783cf06de05fc29b800f04dd01660778612808f000425881910c02025414184a700b2011c0a74059894e00242938058832303bc309818b8a4e064c256414f8a4e129c02cc1910959011e013802d89720dcc15d838b095e0164248400982ee12e415d8119023a12a2000c4b30962002404a854d03ba07140ed84a7095e12a4077837f02fa12741598427085a134c0a884ff0552161c0d683c1093e02b4099813501260f741ef80d9075e0f4c01182530002056c0234009895a00b404a800903be033e30a84a68013033c15e84a9094e072c257837f029e13fc0048058819f05dc067818b0b5202442d684a88317185425484a7023a072c26484af00b2101a016c02d095900be0cd802f033900b60bb8615094e00b425a82610b52023c04885ad095201dc1868427004e062c257430d89fe12142f5405986fe05dc269815109fe10fc0d6849f073e01641528470829f101c21384c70b32019c2e0402d812a053c2d1802c83170dfc210830c80ef01dc10b855100f100b625482830c2a129c0bb8201005a109c226846b08fe0c3c0c58415083e009c18684ae8317062c21f430f85e20c3a186c37f0b1a07f2016c1770402) (q (ReplayFast.packedGroup 6 0x17a4009400f801e02da042c08501e612a425c80e1095a05dc089815b02b213540ce81fd011610a40ae80cc822703cc101842902ba136426484c70b7a046c03083b1077616d41bb833f09820afc28040e1800a12cc07983d5095e0de40fe81750851021625b84b909520214257817d000a01c40ce8379082a134c20f84d9084e04ea042c08509510336264811b0ac1021600284b3096e0f54256807102ee13ac202840680e312cc043808d096a0a3c2a1406382420ec2002c001000a12ea015c25d06d100160318085096e0af403680eb005607e421384290856134c1f984c507ca031404f80050076010c1b784868057018c042811300e205141d28357075212dc15e806d01d607dc0ab802b095e07cc070828d0516088c1b48339069212a40ac815b019a10541f984ce819b05f40368043023e085c267847507e900ae03180850226051406683a5075207dc05d8095022e028409e834906b600ac0cc413d828a0ea4050825d0291033603180bb010a044c03880b9096e0af403680eb09f20d1c124814903f2109c214842b09a60fcc0ae83e5018a033404f80050076071409e414580c6021417484b7057a03ac27d8456827b12bc0be804281730e5c1c983f7060a0abc1d481af0171044e25b806d04a610a415940f1818a09141c6407180da01c425a808d06560c340be83e3095e13140e2857a810b0c2c0318085048203c403884b5038a0234257817d065503c614282cf0af9021625c806301d60214257837901e102160318085029e12d2042c2c700da03ac14180850a2602841a880390226113c138808b089a1154269847908620f1409f81f9013e031409e8107000a048c02181ff02fe10da09ec2c700da09c422684d300720d0c268836d0042010a089c2ff06de0cac0438181051503c614981fc81830ae40c8406381e2018c253821f0be2060c0fb8071016b030410f82370bee0c141578357075202d40f9407180e212d207cc2e90a3103c625684a700c6077411f801281bf036c0f9406380c612e2069c0190455018e03181e5095a01c42cf84b5010e0bfc14a828a819b0bac25640718bce12b2031c06300e212e2063c4df071101c600084a70386076425784a906f205f426e80c704c214642308415083e13140d581ad026a0a940698070818f12bc1bc84dd096e129c0fb84b5019a0bfc06340cd86f213740d884b680c7018c25c407185ee118c038827280c7018c13080cd06f205f41b840cd81be12dc06684ae81bf03cc26e81fd06da147a066c4a7019a161417483a903de028407c85f901be0db4230841509a6136421381fd03f6039c0c240df80720ba418580df07160ac412f40df811a0004248849b09a610c40cf81fd03f6039c0a3823d077a01c4234827505ed033622e8459086213640fe81fb01ce06142fc40638972044c1bc84dd096e044c03181b0818f144c0aa81f301f2037c0db8573046d018e0d481f7096a0bfc1d2815503e6033425380f902fa0de403180f1018e085419c83890922125c0a881e7035a06ac0a283cf07d6064c09e8106818f05f41bc81fb07f2109c21484d302a213640d580c707160ccc162850b01a2052c0cf421586f208541c582b10b1108560ab83790922125c0a881e7035a06ac0a283cf07d6064c09e8143828612a2031c37903fa109c214842b02a213641f280c707120e2c12183f101a2018c04d41b1810a12d2089c4af022606c20dbc2df07a1044e0f784b9014200040db84b701e60aec26e81fd06da0ddc2138429085e134c089846f033a11942dc808b05f106de25a84a705fe03e412f82d1036e08da0c2c185018e0852129c4b907f612da020c0410791093626980b6848309bc25b423f872a0b541fb421f868e0b9c1c9421d857a030a0ffc21f0661079625681e5096d072e03985850b42131a0dbc0f905be097a028c16300a106660ab8050827b0de409a8071027906161628184829f02340a74185868a0e3a0bac4d90955053e0cc836b089d04f613a823f0a15044e26c80c707160e3c1aa837504820eda063c37704a5014600c8050807f068c018c01b0811000601f80310bde0002021c19b033a048c0444001807e0e5c018826d007e0e1400080c7095a010c14e85e88087031c2568177000200c402184b703fe14c425a805d0a9d010e06384ad0002010c14e84a6818f00fc0e284af06fe000401880c7096e07fc27484b5084e0a4426984ff036d031e018829b007e0714257817d06fe0774253800108ae109c26984ff0b0e11840a7839e808700c414d803f0a06031c2904031896600fc000803104b2044c25382e1027a12b402185e7099212d425f829508560c8418c80e505f607e41fb8148827b077413741138062096401f8001012a07dc05d80eb00da04f425681a7008605dc0c2818104b202540fb814907ee15ac1678112827b0004075803104b200fc13b826f038a12bc0be8181027a146425a8175029207e421384ff07460d441af417587ee0e440ba4181852a0cac04684b4827b096409e414982ae0da209ec2e906320b741678236808712b408e8152807f000409e84b701e612e401f84ad051212a40fe860506ce17b201fc4b9000204f425b80f3008600fc302837d095104f6185804304da12e4000813d095a0a242548177053a129c01384af06ce0b2c0fe81fb0a7610940788264827b) (ReplayFast.packedGroup 6 0x53410181bf02c2129c0a483390382147414184a5095a12bc08e806b014a103423b814506f6096a0aac04f052612ea0a6c3f704e5044e087857e821b05c410f40eb835606b409981548143075c137404f84e60d1c11a8215009e044c11183a8809f02840b2804e81430d1c027c0a1046e05fc0e0804e814302840bf83f7014205341c940a18142064c1d2835b072502861d484b1014203ac00284a5021a08540fb40eb81d606be11e84b281d702841a38237098612cc10181af0a8d028610a80a103ed01ce039826101d6158a149c0010961020e04184a6846708cc1ff40f582d603d4108407f80fe129a137c0b5094d098e0e984a6829f053c25341098212129a0d9c1bb0365018e0318262831301cc0c442638b8e175413140918122067211ec5d104de08da02bc057079905a60b48236823f047c2544139827208f2018c03109510a461c184a88017002c254409d813a12a2073c0e70951007609c801c851f1504254428d869a12a2144c403095100fe01f84a8850b15942544283873212a213dc5350951009601284a884f304e41a741df83be12a20f1c13903c507260e484a882cf059c25441d383a612a20e6c1cd095109de2cb84a88283050425441f386b212a2027c1f3009e028213ac41502ba160a139c215072509c60bd83aa84cb0634132426f85c60e4a135c051055607fa066c0cd099601c415a80d080a3063402840cd82ee0332068c4bf092e101c0a884d302ee0dcc20984bd0b0e0afc068418f80de01ac0c74269831a0792132c0fd03fd07560be83c082d705ac25441bb837612a207ac1d5095103a607480f5079d08a60a28228810302040d1825284c70dd41bb843a8227044c12081f684bf06c413d425b85a609ea02dc05b011a09aa006c021003e05f4006403384ba00ca06bc33b0682035a11fc3430b8908f61ec801c83c3006c0ca823e82ab02bc055850a8007132c00184e081fb043407e803681bf04e40f040a1874a0ea4050815501bd056e086823c82b3056c0ac83b884b305140c681da84af09a4047828684a7006c14f80a6849b0aec039851706da152428d4249831a08c20a4c1490725091e11782470459061607f818503fd082e0b8857882cb05941c940078342082410580070165091605680af0981090e0cc81e4848303fc0888036847f0634117423d832207fa08bc087022e0a2a08cc37909cd03361618118801706ec06682090222002a02fc0ad00be030a10cc219086a10ea11ac17f046d06260bc83c70311057e0af84b28457064408881fe84530634114422383221552027c1f3009e079210ac1650429087e0c68368842b070411b420382920e5a028c195021e076a019c03300a10456185811483ff0c7c25b41f7863a12da0f9c31b096d079618c84b683b70c8425b410d821a12da088c111096d03f607e84b681ff03fc25b41d985f612da0e3c2d1096d070616784b6836f0b3425b410f821e12da0d8c28f096d067e14b84b683330a5425b4195854212da0c9c315096d064612d84b6831b096425b4185860212da0c0c303096d05fe17e84b682f70bfc25b417584ae12da0b4c2d7096d059616e84b6829f0b6c25b414d862612da0a4c2d9096d042608484b6828b0a6c25b412b82e204aa09ec4bd095d02760b281cd09ad01c60bc8379082601c408c849109a6054427f809c827705f42fe412b834a159a092c087087d047e0ea85f280930bb402440978022025a069c25d01a5046e0e881a10421045e17483a282270d5c0f583aa81f7103c25f85be81d70db41b784d081cf0594106400386fe000a070c2910515035e031843a819b08441058169001502e60df83968163063424d4061857a0fa202ac06102f5009e126844c801b0dfc0d683c1015602b42334003804e00341e081ad073a0cd402a8002813b009c006858707820e74029847a810b023418b4013802612ea037c06b0b3900260bb8008809303b4249404182f213aa017c0130949009e0d5814d0739007611a834e8027004c00e8005096617cc28284a703b60a74256401d808212e40fb8095003a12b40d3801302ee059c25a808d016e117c20a841900de018420f843907fa0ec41f681310022027407383a1094e009c2578379035a02c415382a5050d007625c8013000a12cc0b38041096a02341be80eb005e12dc1618085095e07042ad805d013605041f1801d06a500be009800509660df405d81f7012a0a6c0178221061d010600981f7012a01040d38048816b01ac26340498026059c0944041897200142598167008212dc1be80bb010a12bc0e082a3028201240954085819a157a038c41309ca1382020c0850965004e05a80130952129c075800509660104256817700d602e425a808d07cd010600284b30be6129c03881c5017212bc25a808d01d6148c0be8159033a106421c859d013a01a402082ef0156035a05cc5ef017101c60758005096e090403880e1095e07141c384ac81c303ac0be8508816b004c00284a9094e03ac05a84ad00d615d40e3840f096e10e4038809a816b12e425483430026129c05a82c3071e0336303849a816b12dc00284b303ee025412c829b010a0884187852904520b3413c8579024a0652042c02f0af9004e04284a9002612b42ba84ad000a12cc05d83850bd207dc20384d301f602d425785530969004e00280bb070a)))) (q (q (ReplayFast.packedGroup 6 0x21c21283ad0966048c02584b50a2a011c0bd828b006f074c0e183f7005600da025c575080e134c21f84bf085605dc1308091011e01dc1d883af02b203a40fc404783de07fc17480e302c60d841fb81d3065a16bc25a4041807a003c25884b90686011402081eb094a12cc0798083008e12bc0b28196808f0de40634041801e00f425884b9008a01f4020854d01020a7c064827c808312c425c804500fa068c25982bb0146125c0238165095e006c02083b302ae04c2020c1a301ca0102023c4b90a9a0116256857502ee12fc022842b092e0afc15a843d008d010605380650a2900f6007804b0962010401681f3095a0a240e484af035e03bc15e858300ea101c20784bf09a602fc215854b043a03140fc8123015600f4083404b8962004c25c84b1001e087c25681770096014c19d8341064a061c20384bf09a610ac24b85b702d1014e10f84ad02ee016415f82b500a6061c25f815d092e10f40334059843e12b40bb838f00b2163a033c0d9085210540fd814703f9014e10f84ad02420b0c03384910936134c2088053098d019e16184bd0bf5016610f84ad02420e3c248849b09a610c420884c70566014e10f84ad00f6014c21f404b843e12b40bb82bb00960c940c384bf092e0162025c2bb02ee0e3c248849b092e134c218841103ce1664264806700f20c9c1da845307be024a020c1df005f0e541cb80fd07ed003e027800e804f12d425680270965005e07c84b4801f12e400b800f03e1005e017800f032a07a40e084af016604441bc8017036e12d4042816f008202740e6823f096602940fb804b024d010613181c5095a02dc22d8040810b02340ca84af02fa0de40e081110342081411584ad082a02142f3845f083e12cc02e81ad029e02a4065409d895e05f41bc84ad03c60c5c05a8153080e12fc25984d302a2125c0cd81ab0a7e0aa40a5833b0099005e01781c1001e056c252400f817a005c0c08161005e02cc04e800f02fe06440d08189041d06460d481810166078c1068189832209020bfc02f02c206040598017001e12d4084820d039e12b40c484b301d7053c12c400f896a12bc003800f095902760b0802f002e02f425a818102fe0ba404e84ad039612cc0a280eb006e06460bd81b081d704440c8820b03b502f60178195095e02f41a18379038200e400b8181016608c4115817d082a057420f84d9008206ac1c684ad026a06840e282c901d508c60b084b4817b00bc0e08111032a12bc00b816105d212d4115808d02fa105420c83fd04ae0a1c13380bd01af0a4425640bd82ba02f406b84ca802f00bc0c080170462043c2524017805e07040178181094a02cc0d28017025d08c6059820f0293069425240bd86f2057420f84d909c206b41c6805d015202f4158814884330ddc1ba82188457065411d846082a7021c0468153096906de0b08199036d087e01f84a483db004c25241bb831a06ec10f41c783da088a0ddc07303c906de11581b5838207c20bac105006d00a6128802882df04440b741298106065a07dc04f0971009e13080270bb901ce127823700e6002c1494073809e12e40db84b3038e0aac19c82b103fe04a4256807501f6160a005c04f097208c4256818d06720ac42bb82ad036e00740ba84b302be05ac252811900e612bc25a800b037604dc10381b4846304a40d84229836e15da094c129034204a40d1824f046e06dc0f584b282530d7409441eb894a001425841c58212073c10841c183d2078401b41b1831a14420d3c4b9096a12941b985c482a706c40b0828a8173070405c829281a707ac0b181ed006e097400c802b02a60ce41fb812f034e12b408e80d2834f071422485ca81a7006412e84ad034e15d420684770652084c069823105320882111c17b03dd037e0bd8036817702ec06f4115817604520f1c0bb03c500a605d80288197032c25341df83be129a0e3c1c7094d03de07b84a6804b009425340c98192129a082c105094d040608084a6842b0b9425341bd837a129a0eec1dd094d075e0eb84a6839f073c253407d80fa129a0fac39b03e9080e1cd830883ff0e9425d41f1875212ea0f7c3a7097506060c084ba83db07bc25d41eb83e212ea0f4c1ed097507860f584ba83a70c1425d41c3860e12ea0cac1e9097505ee1ab84ba82e70af40bd415587020552003c1b9000d056e0ca815a805705cc01540138002004a078c2c901e105fe0bf84ba833f030c06280210489064e19482130451000e27f815102f2000a0bdc06d01da03120bac195031a043c1354093812610fa0b4c1fd03f603640a3c19b028e03a20b2c1c3094d05860bd84ba822705c40894141898e12b2099c1cd02d60502044c36b06de03140d5801f02660222032c4af06f21494130806482ab0cf419b414d84ea152a0a4c4a703a6032a09bc19903b207fa07ec2d5094d02960db8168809b06ac0d68137015e08ca017c293097602940178149033e05ec11b817503fe079407e824f06ae0d940268270829300bc11081e0805f12c4149802f0975029614984bb096205fc05284a5000a12cc0db814504d102960c68293097605fc0ca83bf04c9013e02784bb0292129405284b3029a07040aa851d095a05942578423080e0634277826102c212d20b2c14d038202e40aa416183b2090a0a4c14d038201440aa40a582aa05340e0805102aa) (q (ReplayFast.packedGroup 5 0x740c9821b04b2088412480e5022e025a00ac34300ea02c429f400f895a12e400280010962005400781bf095e05e41bf804f00120094252806b014203b422f8407081e054427780bf03aa00340d68135018a02bc160805b087500960028001025612c200ac4b9009e12b40048005000212c415e8075023a05dc1f78407081e134c05f812b094a05cc100801f0085003e2f984b2801312b400384b900120012003c005000212c40eb802e800b00140038291095a00b40138007000a003c012806b01da0b0c0a08407081e12fc21c80bf092e01bc06180a9002a12bc0ca81b2802b01ac07685450586030c0bb837900be046405780f1067603641db83cb02760f342ac820100760052012c007000a00ac003800504c600f40e08207004a00ca016c4a5000a001c0a480308057098c0b5804a804f009c25c800703e5009e01384b9000e047c00240278972010400380050072003c25982bd094a00b40138045005600dc0da4041800e00140d280f5050a042c0e0403d81ce03dc08280408073001400384b904c600ba003c005007200f42578195000d00f601c800f007a129402384b9000a06840b8805905860d0c1bc838d092204ec03284b3093604fc1e28039001e00140d0817100b203b4023806704f208e4125828106a201740aa819e80cf0da40978011044e089413f809e80cb0b0c1a18379071a125c0f3849b027e0f14248815101da01b42eb809b042e022202cc1cf0097082410881050381011e0028103007300f4002800f0072012c011c4ad023a12e4252805306860b0c076806b081e103425f80bf09c611dc24b80c5008e0ca41c68021004609b410c4053899212b2025c4ad023a05c425c8343099212fc24b813d032a06f40e3820d03e203740ba404782be05b42594039807a001400784ad023a129401c85f303ae02840c78407096a134c0228037024a038201cc177094a04740af84b307de101c207845109a6138c25a80c10916011401b81ff03e20d440ca81c10336067425780390246022c0aa850a808b0784111404181be07ba01ec12b0009006e03f8252800b12c40f680050027068c09640058026129401e800f000a006c02284b8803712b402384b30be602ec08e84c9081a11dc00d829f00820884116824704260ca419c85d1046d011e2568075057a047407784c902ee103c25f85d3017e10ac25a821d018a008400f8041095e07e405580ad0999010606981c7006e07c2002c0410962011c0ee804b000a04a4259404b83ba060c0c540478962004c252803d095a0474020800f0aea103423b8047042a01fc1c9833907ee0dec09c4047896215d420384d3087e) (ReplayFast.packedGroup 4 0x42588009039a05ac13d813302860064014401182f200141bf8009029a07540a5804c801b068413b400b800a0a4c005800902ce129414884ad02ee06340068145021a06ec0358073069609640ec80e5096a0884046822f00220262009c005000212c400480d709660094252801302be00141b98177002a03542eb83250a91005619383230499004e25c8005000212c4004828e801f05242528101003500260098009001e12ca006c10901d50026004818d0026007404a8005001a0dcc1a18385002a0b1c0d3838d0332061424880b309fe06ec0d882e906a20e8a00ec013094a0024005c05100160432009c2930009003e004804f000a06340868229028a007412c81e5043603fc12f8202801b03ec004c00500260054299849b027e124427f8151001e129402482c301da00042588009003e14b40dc84af00be033c00680c500d20ed402b813a803f001400980150a661264237849703ce126c09f82c3001e1294036817300c2176c0608021003e09541d88446802b002400280010962073c2964013801e001400484b9000212c40e8802f034205c408d82090c06036c0fa80350229003e0098009895a0024007800506e605dc00a84b306860e1408e8001096204ac01184a500a601ac203840f081a05140d8810d09fe10e423b835100e6))) (q (ReplayFast.packedGroup 3 0x34400180550922018a005c00f00260006000800b09650006004800d007e12b40028001096200440bb810f034a03d425c8373081617e2008c4af0012003401f84ad000a0004258810f034a03d425c801104c6044a008c0750b060b1c008400d801a00242fc84a5000a0004258800d02120024257817d002a01cc1a5818d03ee04dc00b4015800a000408684b0801b006400a8005000212c4004801b001a12b200dc4a5000a0dcc00084b1016a12fc24b853f0672043200cc0150032002400284b901720a3200cc005000212c42f284b8802b12bc07d82c7002a12b403a84e100230464203833b068205440084015800a) (q (ReplayFast.packedGroup 1 0x12e400080050aba126c20880b5094a0a4c0a4812c800f001414980090521000e0028293000e12e400080050012002c14884ad0bf212bc0668071056a) (ReplayFast.packedGroup 0 0x4800505260a3c00384ad0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294600 : (runProg 5 (evenMask 217) (s2294600,get4 s2294600 0) p2294600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h31 h44 h50 h52 h58 h60 h64 h66 h73 h113 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u56 := (R u52 (R u51 (R u50 Z2648 50) 51) 52)
  have u36 := (R u52 (R u51 (R u50 Z2650 50) 51) 52)
  have u20 := (R u52 (R u51 (R u50 Z2651 50) 51) 52)
  have u59 := (R u57 (R u51 (R u27 Z3014 27) 51) 57)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u100 := (R (R (R Z4111 u36 36) u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s2294600 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1631 u28 28) u31 31) u64 64),Z3530,(R u1 Z5 1)⟩,⟨Z482,(R (R Z2168 u105 105) u122 122),Z3833,Z482⟩,⟨Z796,Z2415,Z796,Z796⟩,⟨(R u57 Z1254 57),(R u57 Z3123 57),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z264,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3593,Z264⟩,⟨Z593,(R u100 Z2267 100),Z3883,Z593⟩,⟨(R u50 Z884 50),(R Z2487 u128 128),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R u84 Z1431 84),(R (R (R Z3236 u31 31) u59 59) u64 64),(R u84 Z1431 84),(R u84 Z1431 84)⟩⟩,⟨⟨(R u7 Z340 7),(R u37 Z1911 37),Z3670,(R u7 Z340 7)⟩,⟨Z674,Z2344,Z674,Z674⟩,⟨(R (R Z1123 u82 82) u85 85),(R u50 Z2770 50),(R (R Z1123 u82 82) u85 85),(R (R Z1123 u82 82) u85 85)⟩,⟨Z1531,Z3333,Z1531,Z1531⟩⟩,⟨⟨Z443,(R u57 Z2067 57),Z3746,Z443⟩,⟨(R u71 Z748 71),Z2371,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1213 84),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1547,Z3432,Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1654 u128 128),Z3564,(R u1 Z38 1)⟩,⟨(R u27 Z496 27),(R (R Z2194 u44 44) u59 59),Z3854,(R u27 Z496 27)⟩,⟨Z800,(R Z2434 u103 103),Z800,Z800⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R u100 Z1865 100) u116 116),Z3615,(R (R Z295 u66 66) u69 69)⟩,⟨Z599,Z2299,(R (R Z4014 u60 60) u124 124),Z599⟩,⟨(R (R u84 (R (R Z1018 u82 82) u83 83) 84) u116 116),(R (R u50 (R Z2566 u49 49) 50) u58 58),(R (R u84 (R (R Z1018 u82 82) u83 83) 84) u116 116),(R (R u84 (R (R Z1018 u82 82) u83 83) 84) u116 116)⟩,⟨Z1447,(R (R (R Z3260 u123 123) u125 125) u128 128),Z1447,Z1447⟩⟩,⟨⟨(R u71 Z361 71),(R u101 Z1933 101),Z3701,(R u71 Z361 71)⟩,⟨Z694,Z2349,Z694,Z694⟩,⟨(R u7 Z1139 7),(R u120 Z2794 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1535,Z3351,Z1535,Z1535⟩⟩,⟨⟨Z451,(R u57 Z2080 57),Z3757,Z451⟩,⟨Z768,Z2382,Z768,Z768⟩,⟨Z1222,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z1222,Z1222⟩,⟨Z1583,Z3439,Z1583,Z1583⟩⟩⟩,⟨⟨⟨Z141,(R Z1658 u128 128),Z3570,Z141⟩,⟨(R u27 Z512 27),(R u100 Z2251 100),Z3873,(R u27 Z512 27)⟩,⟨Z804,(R (R Z2461 u44 44) u64 64),Z804,Z804⟩,⟨(R (R Z1335 u82 82) u89 89),Z3204,(R (R Z1335 u82 82) u89 89),(R (R Z1335 u82 82) u89 89)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u100 Z1870 100) u116 116),Z3619,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z621 u5 5),Z2329,(R (R Z4076 u60 60) u124 124),(R Z621 u5 5)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u51 (R Z2620 u49 49) 51) u59 59),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),Z3321,(R (R (R Z1495 u85 85) u89 89) u125 125),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z386,(R u101 Z1941 101),Z3710,Z386⟩,⟨(R u7 Z716 7),Z2359,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z1163 71),Z2806,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1539,Z3385,Z1539,Z1539⟩⟩,⟨⟨Z455,(R (R Z2140 u44 44) u58 58),Z3763,Z455⟩,⟨Z775,Z2392,Z775,Z775⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1595,Z3449,Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z1734 u33 33) u36 36),Z3578,(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z568 u44 44),(R u100 Z2258 100),Z3878,(R Z568 u44 44)⟩,⟨Z810,(R Z2482 u128 128),Z810,Z810⟩,⟨(R u27 Z1355 27),(R (R Z3210 u122 122) u128 128),(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩,⟨⟨Z334,Z1905,Z3663,Z334⟩,⟨(R (R Z646 u69 69) u73 73),Z2340,(R (R Z4165 u60 60) u124 124),(R (R Z646 u69 69) u73 73)⟩,⟨Z1076,Z2753,Z1076,Z1076⟩,⟨Z1527,Z3325,Z1527,Z1527⟩⟩,⟨⟨(R u1 Z398 1),(R u120 (R u100 Z2054 100) 120),Z3718,(R u1 Z398 1)⟩,⟨(R u71 Z733 71),Z2367,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1184,(R (R (R Z2858 u103 103) u115 115) u117 117),Z1184,Z1184⟩,⟨Z1543,Z3412,Z1543,Z1543⟩⟩,⟨⟨Z461,Z2161,Z3784,Z461⟩,⟨Z788,(R Z2408 u39 39),Z788,Z788⟩,⟨(R u57 Z1242 57),(R u57 Z3112 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z3456,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3531,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z485,Z2170,Z3835,Z485⟩,⟨Z797,Z2418,Z797,Z797⟩,⟨Z1288,(R u57 Z3124 57),Z1288,Z1288⟩⟩,⟨⟨Z267,(R u100 Z1849 100),Z3596,Z267⟩,⟨Z596,(R u37 Z2285 37),Z3886,Z596⟩,⟨(R u51 (R u27 Z935 27) 51),(R u52 (R u50 Z2553 50) 52),(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨(R u84 Z1434 84),(R (R Z3237 u31 31) u59 59),(R u84 Z1434 84),(R u84 Z1434 84)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 Z1913 37),Z3689,(R u7 Z341 7)⟩,⟨(R Z675 u30 30),Z2345,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1124 u82 82) u85 85),(R u50 Z2771 50),(R (R Z1124 u82 82) u85 85),(R (R Z1124 u82 82) u85 85)⟩,⟨Z1532,Z3337,Z1532,Z1532⟩⟩,⟨⟨Z444,(R u57 Z2070 57),Z3752,Z444⟩,⟨(R u71 Z751 71),Z2372,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u120 (R Z2908 u116 116) 120),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1551,Z3433,Z1551,Z1551⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1655 u128 128),Z3566,(R u1 Z39 1)⟩,⟨(R u27 Z499 27),(R (R Z2219 u105 105) u123 123),Z3861,(R u27 Z499 27)⟩,⟨Z801,Z2435,Z801,Z801⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R u100 Z1867 100) u116 116),Z3616,(R (R Z298 u66 66) u69 69)⟩,⟨Z602,(R u101 Z2304 101),Z4019,Z602⟩,⟨(R (R u84 (R (R Z1019 u82 82) u83 83) 84) u116 116),(R u52 (R u51 Z2601 51) 52),(R (R u84 (R (R Z1019 u82 82) u83 83) 84) u116 116),(R (R u84 (R (R Z1019 u82 82) u83 83) 84) u116 116)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z3262 u123 123) u128 128),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1934 101),Z3703,(R u71 Z367 71)⟩,⟨Z701,Z2351,Z701,Z701⟩,⟨(R u7 Z1141 7),(R u120 Z2795 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1536,Z3352,Z1536,Z1536⟩⟩,⟨⟨Z452,(R Z2086 u33 33),Z3758,Z452⟩,⟨Z770,Z2385,Z770,Z770⟩,⟨(R u120 Z1223 120),(R u57 Z2924 57),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1588,Z3443,Z1588,Z1588⟩⟩⟩,⟨⟨⟨Z152,Z1712,Z3572,Z152⟩,⟨(R Z515 u3 3),Z2253,Z3874,(R Z515 u3 3)⟩,⟨Z805,Z2462,Z805,Z805⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3620,(R u71 Z320 71)⟩,⟨(R Z625 u5 5),Z2330,(R (R Z4137 u60 60) u124 124),(R Z625 u5 5)⟩,⟨Z1025,(R u37 Z2710 37),Z1025,Z1025⟩,⟨(R (R Z1496 u89 89) u125 125),Z3322,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z2026,Z3713,(R u1 Z389 1)⟩,⟨(R u7 Z720 7),Z2361,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z1165 71),Z2821,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1540,Z3386,Z1540,Z1540⟩⟩,⟨⟨Z456,(R (R Z2141 u44 44) u58 58),Z3764,Z456⟩,⟨Z777,Z2401,Z777,Z777⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u57 Z3106 57),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z1600 u91 91),Z3452,(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R u100 Z1749 100),Z3579,(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z569 u28 28) u44 44),(R u100 Z2260 100),Z3879,(R (R Z569 u28 28) u44 44)⟩,⟨Z881,(R Z2484 u128 128),Z881,Z881⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z3211,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u7 Z335 7),(R u37 Z1906 37),Z3665,(R u7 Z335 7)⟩,⟨Z652,Z2341,(R (R Z4166 u60 60) u124 124),Z652⟩,⟨Z1080,(R u50 Z2758 50),Z1080,Z1080⟩,⟨Z1528,Z3327,Z1528,Z1528⟩⟩,⟨⟨(R u1 Z402 1),(R u100 Z2055 100),Z3722,(R u1 Z402 1)⟩,⟨(R u71 Z739 71),Z2368,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1196,(R u120 Z2888 120),Z1196,Z1196⟩,⟨Z1544,Z3413,Z1544,Z1544⟩⟩,⟨⟨Z462,(R (R Z2164 u105 105) u122 122),Z3801,Z462⟩,⟨Z790,Z2409,Z790,Z790⟩,⟨(R u57 Z1245 57),(R u57 Z3116 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3458,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1633,Z3545,(R u1 Z36 1)⟩,⟨(R (R Z491 u66 66) u73 73),(R (R Z2191 u44 44) u59 59),Z3837,(R (R Z491 u66 66) u73 73)⟩,⟨Z798,Z2420,Z798,Z798⟩,⟨(R (R Z1309 u28 28) u30 30),Z3158,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩⟩,⟨⟨Z287,(R u100 Z1857 100),Z3613,Z287⟩,⟨Z597,(R u37 Z2291 37),(R (R Z3957 u60 60) u124 124),Z597⟩,⟨(R u84 Z1013 84),(R u52 (R u50 Z2554 50) 52),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u84 Z1437 84),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 Z1915 37),Z3690,(R u7 Z344 7)⟩,⟨(R Z678 u30 30),Z2346,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u7 Z1132 7),Z2773,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1533,Z3339,Z1533,Z1533⟩⟩,⟨⟨Z446,(R u57 Z2074 57),Z3754,Z446⟩,⟨Z758,Z2374,Z758,Z758⟩,⟨(R u84 Z1219 84),(R (R u120 Z2909 120) u128 128),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1581,Z3434,Z1581,Z1581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1656 u128 128),Z3568,(R u1 Z43 1)⟩,⟨(R u27 Z503 27),(R (R Z2222 u105 105) u123 123),Z3866,(R u27 Z503 27)⟩,⟨Z802,Z2439,Z802,Z802⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z3183 u30 30) u58 58),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R (R u100 Z1868 100) u116 116),Z3617,(R u7 Z304 7)⟩,⟨Z605,(R u101 Z2311 101),(R (R Z4031 u60 60) u124 124),Z605⟩,⟨(R (R u84 (R (R Z1020 u82 82) u83 83) 84) u116 116),(R u52 (R u51 Z2604 51) 52),(R (R u84 (R (R Z1020 u82 82) u83 83) 84) u116 116),(R (R u84 (R (R Z1020 u82 82) u83 83) 84) u116 116)⟩,⟨(R (R Z1470 u30 30) u31 31),Z3317,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1937 101),Z3707,(R u71 Z368 71)⟩,⟨Z705,Z2356,Z705,Z705⟩,⟨(R u7 Z1145 7),Z2799,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1537,Z3382,Z1537,Z1537⟩⟩,⟨⟨Z453,Z2117,Z3759,Z453⟩,⟨Z771,Z2388,Z771,Z771⟩,⟨(R u120 Z1224 120),(R u57 Z2925 57),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1589,Z3445,Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R u50 Z1729 50),Z3574,(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z546,(R u100 Z2254 100),Z3875,Z546⟩,⟨Z806,Z2472,Z806,Z806⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1891 101),Z3635,(R u71 Z321 71)⟩,⟨Z629,Z2332,(R (R Z4144 u60 60) u124 124),Z629⟩,⟨Z1032,(R u37 Z2716 37),Z1032,Z1032⟩,⟨(R (R Z1497 u85 85) u125 125),Z3323,(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z2034 u36 36) u39 39) u56 56),Z3715,(R u1 Z392 1)⟩,⟨(R u7 Z723 7),Z2365,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z1175 71),(R u51 Z2824 51),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1541,Z3390,Z1541,Z1541⟩⟩,⟨⟨Z459,(R Z2142 u58 58),Z3778,Z459⟩,⟨Z778,(R Z2404 u39 39),Z778,Z778⟩,⟨(R u120 Z1228 120),(R u57 Z3110 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z1605 u91 91),Z3454,(R Z1605 u91 91),(R Z1605 u91 91)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3589,Z247⟩,⟨(R (R Z571 u28 28) u44 44),Z2262,Z3880,(R (R Z571 u28 28) u44 44)⟩,⟨(R u50 Z882 50),(R Z2485 u128 128),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u7 Z337 7),(R u37 Z1907 37),Z3666,(R u7 Z337 7)⟩,⟨Z659,Z2342,Z659,Z659⟩,⟨(R Z1097 u30 30),(R u50 Z2760 50),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1529,Z3328,Z1529,Z1529⟩⟩,⟨⟨Z440,(R u120 (R u100 Z2056 100) 120),Z3724,Z440⟩,⟨(R u71 Z740 71),Z2369,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u120 Z2889 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1545,Z3424,Z1545,Z1545⟩⟩,⟨⟨Z478,(R (R Z2166 u105 105) u122 122),Z3823,Z478⟩,⟨Z791,Z2411,Z791,Z791⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u57 Z3117 57),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3465,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1638,Z3563,(R u1 Z37 1)⟩,⟨Z493,(R (R Z2193 u44 44) u59 59),Z3841,Z493⟩,⟨Z799,Z2427,Z799,Z799⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z3179 u58 58) u64 64),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z293,(R u100 Z1862 100),Z3614,Z293⟩,⟨Z598,(R u37 Z2294 37),(R (R Z3977 u60 60) u124 124),Z598⟩,⟨(R u84 (R (R Z1017 u82 82) u83 83) 84),(R u52 (R u50 Z2557 50) 52),(R u84 (R (R Z1017 u82 82) u83 83) 84),(R u84 (R (R Z1017 u82 82) u83 83) 84)⟩,⟨(R (R Z1443 u91 91) u124 124),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩⟩,⟨⟨Z360,(R u101 Z1932 101),Z3691,Z360⟩,⟨Z690,Z2348,Z690,Z690⟩,⟨(R u7 Z1135 7),(R u120 Z2793 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1534,Z3341,Z1534,Z1534⟩⟩,⟨⟨Z450,(R u57 Z2076 57),Z3756,Z450⟩,⟨Z764,Z2375,Z764,Z764⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1582,Z3437,Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1657 u128 128),Z3569,(R u1 Z44 1)⟩,⟨(R u27 Z509 27),Z2250,Z3868,(R u27 Z509 27)⟩,⟨Z803,(R (R Z2458 u44 44) u64 64),Z803,Z803⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R (R u100 Z1869 100) u116 116),Z3618,(R u7 Z314 7)⟩,⟨Z609,(R (R Z2325 u105 105) u125 125),(R (R Z4062 u60 60) u124 124),Z609⟩,⟨(R (R u84 (R Z1021 u83 83) 84) u116 116),(R u51 Z2613 51),(R (R u84 (R Z1021 u83 83) 84) u116 116),(R (R u84 (R Z1021 u83 83) 84) u116 116)⟩,⟨Z1476,Z3319,Z1476,Z1476⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1939 101),Z3708,(R u71 Z369 71)⟩,⟨(R u7 Z710 7),Z2358,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1148 7),(R (R Z2804 u114 114) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1538,Z3384,Z1538,Z1538⟩⟩,⟨⟨Z454,(R (R Z2138 u44 44) u58 58),Z3762,Z454⟩,⟨Z774,Z2389,Z774,Z774⟩,⟨(R u84 Z1225 84),(R u57 Z2928 57),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1594,Z3446,Z1594,Z1594⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u50 Z1732 50),Z3575,(R u84 Z184 84)⟩,⟨(R Z567 u28 28),Z2256,Z3876,(R Z567 u28 28)⟩,⟨Z807,Z2476,Z807,Z807⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3644,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z635,Z2335,(R (R Z4150 u60 60) u124 124),Z635⟩,⟨(R (R Z1046 u5 5) u17 17),(R Z2722 u49 49),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),Z3324,(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z1498 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R u120 Z2051 120),Z3716,(R u1 Z396 1)⟩,⟨(R Z728 u31 31),Z2366,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z1182,(R u120 Z2841 120),Z1182,Z1182⟩,⟨Z1542,Z3395,Z1542,Z1542⟩⟩,⟨⟨Z460,(R (R Z2143 u44 44) u58 58),Z3780,Z460⟩,⟨Z787,(R Z2406 u39 39),Z787,Z787⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u57 Z3111 57),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1606,Z3455,Z1606,Z1606⟩⟩⟩,⟨⟨⟨Z261,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3591,Z261⟩,⟨(R (R Z572 u28 28) u44 44),(R u100 Z2264 100),Z3881,(R (R Z572 u28 28) u44 44)⟩,⟨(R u50 Z883 50),(R Z2486 u128 128),(R u50 Z883 50),(R u50 Z883 50)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 Z1910 37),Z3668,(R u7 Z339 7)⟩,⟨(R Z673 u30 30),Z2343,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1102 u30 30),Z2762,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1530,Z3331,Z1530,Z1530⟩⟩,⟨⟨Z441,(R u120 Z2057 120),Z3733,Z441⟩,⟨(R u71 Z745 71),Z2370,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u120 Z1212 120),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1546,Z3427,Z1546,Z1546⟩⟩,⟨⟨Z479,(R (R Z2167 u105 105) u122 122),Z3830,Z479⟩,⟨Z794,Z2414,Z794,Z794⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z3118 57),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z3524,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2294600 ok2294600)
