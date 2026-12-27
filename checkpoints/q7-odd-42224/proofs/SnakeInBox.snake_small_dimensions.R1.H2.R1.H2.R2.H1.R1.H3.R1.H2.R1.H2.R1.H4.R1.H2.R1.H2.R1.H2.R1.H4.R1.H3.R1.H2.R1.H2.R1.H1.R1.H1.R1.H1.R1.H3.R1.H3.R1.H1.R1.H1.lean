import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2236542 : Store4 := (node (node (node (node (node (lf 155653) (lf 8560081976655523119240) (lf 1153045214564843680) (lf 3375473)) (node (lf 918820095555379332) (lf 136901614297269) (lf 139104127639725) (lf 92369177608216)) (node (lf 100615582834835) (lf 12101460473106039078920) (lf 208915598770268) (lf 13087703092)) (node (lf 123705863905425) (lf 14161584277) (lf 3522857) (lf 16643981391))) (node (node (lf 4630585349) (lf 11068532859376786292772) (lf 1603340847750594596) (lf 3187075)) (node (lf 5435957257) (lf 137451504222362) (lf 1007735) (lf 92369446043676)) (node (lf 84122774184073) (lf 1794255) (lf 3162371) (lf 14362787926)) (node (lf 29140078338083) (lf 999917328870719638) (lf 3440961) (lf 136354877866086))) (node (node (lf 188423) (lf 3288703017) (lf 1071984270166769830) (lf 10200743943)) (node (lf 10403111059) (lf 680003) (lf 8121147479) (lf 94569274638376)) (node (lf 102815008776339) (lf 13758931085) (lf 3211535) (lf 16912957564)) (node (lf 95119098552453) (lf 14967070875) (lf 3260747) (lf 95119098552453))) (node (node (lf 92918464454789) (lf 103916265447573) (lf 16040943843) (lf 13422878792)) (node (lf 86321931657349) (lf 56630687899719) (lf 2056315) (lf 12215222316)) (node (lf 14966579351) (lf 5436416017) (lf 3244315) (lf 13422420040)) (node (lf 127005875364007) (lf 123710025162911) (lf 3514795) (lf 127005875364007)))) (node (node (node (lf 1335429) (lf 1400875) (lf 7181475939) (lf 3482023)) (node (lf 1433745) (lf 101716973658265) (lf 1957999) (lf 12483493912)) (node (lf 118209782145171) (lf 1044949476249747652) (lf 140754468946108) (lf 117659824472116)) (node (lf 1335331) (lf 14094467220) (lf 3440941) (lf 123159664394326))) (node (node (lf 4630683653) (lf 6936768500368374268044) (lf 1892455) (lf 3416479)) (node (lf 10805715085) (lf 103916399599773) (lf 1007699) (lf 12483526684)) (node (lf 101715631349909) (lf 1925339) (lf 3252619) (lf 16644489336)) (node (lf 55528357437477) (lf 66526426882121) (lf 3547567) (lf 55528357437477))) (node (node (lf 1237127) (lf 401449) (lf 128108608430249) (lf 11274616839)) (node (lf 29139004465171) (lf 1728707) (lf 2039929) (lf 11274838056)) (node (lf 10477894764999764770828) (lf 647239) (lf 3178773) (lf 14362001475)) (node (lf 774711505958748292) (lf 68725718605853) (lf 3342673) (lf 774711505958748292))) (node (node (lf 92919001391241) (lf 101167217803412) (lf 8389501035) (lf 14362402902)) (node (lf 10268876933) (lf 127008023060679) (lf 1007723) (lf 109962706092076)) (node (lf 2214830097) (lf 123709085524113) (lf 3178785) (lf 13422592072)) (node (lf 1384489) (lf 53332690018385) (lf 3424613) (lf 1384489)))) (node (node (node (lf 1335443) (lf 102815948431523) (lf 15772475619) (lf 3252619)) (node (lf 1695903) (lf 833265998702641304) (lf 131407344681134) (lf 10201194520)) (node (lf 1253401) (lf 1044949476249731208) (lf 1007711) (lf 136351522422836)) (node (lf 15235063971) (lf 103367511432038939215151126) (lf 3391797) (lf 138552827412566))) (node (node (lf 13221568645) (lf 8707709974640019669132) (lf 13208400242012120989734) (lf 3539325)) (node (lf 11879587985) (lf 139100905971885) (lf 679987) (lf 10469629980)) (node (lf 828746454143238280) (lf 6241787981) (lf 3449251) (lf 13423296584)) (node (lf 55528894341157) (lf 53332287234073) (lf 3227975) (lf 55528894341157))) (node (node (lf 22541666164741) (lf 97318390276241) (lf 128108541313192) (lf 12080021511)) (node (lf 29139004465157) (lf 55530236715013) (lf 206716307161176) (lf 13892911144)) (node (lf 846764701413228684) (lf 1695943) (lf 3277079) (lf 819267)) (node (lf 1324080283297005574) (lf 68725718491165) (lf 3539287) (lf 1324080283297005574))) (node (node (lf 1155085) (lf 101167352037526) (lf 68726792478765) (lf 1106020)) (node (lf 12147990677) (lf 1646665) (lf 16980598971) (lf 123156845821996)) (node (lf 6509830169) (lf 6107619411) (lf 3227943) (lf 14362001487)) (node (lf 10920688686960707141640) (lf 12986944728738600452128) (lf 3408231) (lf 10920688686960707141640)))) (node (node (node (lf 1089541) (lf 1053937981860438178) (lf 59930162520133) (lf 3449251)) (node (lf 1140957193) (lf 103366643761306) (lf 202317522370608) (lf 10201366552)) (node (lf 10330573015638421454868) (lf 12175328519692063703106) (lf 141304224751841) (lf 1597622)) (node (lf 1017906985415508131) (lf 122060220809414) (lf 3522869) (lf 138553498501216))) (node (node (lf 13221666949) (lf 16040452267) (lf 127008828350631) (lf 3441023)) (node (lf 1543675923) (lf 401441) (lf 1859795) (lf 10469802012)) (node (lf 155037179535378) (lf 7315628109) (lf 3383707) (lf 15033909344)) (node (lf 95119098552483) (lf 6241869907) (lf 3490121) (lf 95119098552483))) (node (node (lf 40134926016521) (lf 169328347856932) (lf 109412288176133265261609002) (lf 1523719)) (node (lf 10268876947) (lf 13490495621) (lf 17181909224) (lf 126455112319016)) (node (lf 10805829783) (lf 5436448841) (lf 3473689) (lf 16643981379)) (node (lf 100617059377319) (lf 6510338139) (lf 3408225) (lf 100617059377319))) (node (node (lf 95117487743109) (lf 101167352037526) (lf 8389501005) (lf 16644104312)) (node (lf 47830433718291) (lf 44535120437257) (lf 2072701) (lf 138550008840236)) (node (lf 123705863954585) (lf 1728659) (lf 3408169) (lf 819279)) (node (lf 128104447402121) (lf 141302345490593) (lf 3539303) (lf 128104447402121))))) (node (node (node (node (lf 286725) (lf 8560118005452542083208) (lf 140752589553824) (lf 3408241)) (node (lf 647185) (lf 101717107875993) (lf 139104127393965) (lf 94568200896536)) (node (lf 118207768879251) (lf 128106595147973) (lf 141304224768189) (lf 109963242962996)) (node (lf 725166411895472272) (lf 1720516) (lf 3195179) (lf 16644694136))) (node (node (lf 1409392645) (lf 11068532859376786243596) (lf 1603336999258325028) (lf 3219847)) (node (lf 3288604689) (lf 103916399665325) (lf 974947) (lf 94568469331996)) (node (lf 101715094462613) (lf 1925327) (lf 3187075) (lf 15033876576)) (node (lf 55528894275619) (lf 53332287348809) (lf 3473729) (lf 138553901154406))) (node (node (lf 319495) (lf 3288702993) (lf 1071983720075411622) (lf 10201653272)) (node (lf 945840594210685075) (lf 811075) (lf 974951) (lf 98967321215016)) (node (lf 120409073868947) (lf 1062963875027648652) (lf 3244303) (lf 13423370312)) (node (lf 99517145063557) (lf 1126021967331868826) (lf 3342667) (lf 99517145063557))) (node (node (lf 110510650499205) (lf 101716973625493) (lf 15772442795) (lf 1695751)) (node (lf 99516339658901) (lf 98530627489893313900199942) (lf 1024123) (lf 12483657772)) (node (lf 1318945) (lf 6510223377) (lf 3391773) (lf 13893173320)) (node (lf 6715398561535624495238) (lf 1008928926708908190) (lf 3539297) (lf 6715398561535624495238)))) (node (node (node (lf 1597573) (lf 163830185680930) (lf 6778806307) (lf 3506545)) (node (lf 1695889) (lf 136901614280873) (lf 909419) (lf 10201096216)) (node (lf 118209782210711) (lf 936859236700815496) (lf 139105000063164) (lf 123157382692916)) (node (lf 2617548835) (lf 1605780) (lf 3457325) (lf 14362116182))) (node (node (lf 4630814725) (lf 8707709976289488486564) (lf 13208400242012121219142) (lf 3441021)) (node (lf 10805715081) (lf 139100906021037) (lf 1007667) (lf 10469531676)) (node (lf 6789122479188201341064) (lf 1053962173398220994) (lf 3285391) (lf 16912924796)) (node (lf 29139809902597) (lf 48934106505241) (lf 3178821) (lf 29139809902597))) (node (node (lf 1368199) (lf 3288670225) (lf 136904835670185) (lf 11275395112)) (node (lf 15944596496389) (lf 1859779) (lf 206716307161176) (lf 13087604776)) (node (lf 10478164982626875768844) (lf 778319) (lf 3227925) (lf 14362894422)) (node (lf 810740302977712260) (lf 68725987057741) (lf 3359063) (lf 810740302977712260))) (node (node (lf 110511187435657) (lf 103366241058964) (lf 7315742765) (lf 15033171975)) (node (lf 12147957909) (lf 7896134315035445444742) (lf 1007707) (lf 11543371820)) (node (lf 53328528777233) (lf 941365585509941392) (lf 3277089) (lf 126457259802696)) (node (lf 26940786663461) (lf 53332555735073) (lf 3457381) (lf 26940786663461)))) (node (node (node (lf 1597587) (lf 129204227498147) (lf 15504007331) (lf 3375481)) (node (lf 1695919) (lf 1116994424628641944) (lf 7449747505) (lf 13892780056)) (node (lf 18143619768329) (lf 647245) (lf 974959) (lf 138550545711156)) (node (lf 11476983971) (lf 103367511405016791359471638) (lf 3424565) (lf 15033204832))) (node (node (lf 10000375941) (lf 8707709976289488437388) (lf 128108608643271) (lf 3359103)) (node (lf 14027071633) (lf 139100905971869) (lf 13651140118577370775602) (lf 13892812828)) (node (lf 828750302635278472) (lf 7315529805) (lf 3482023) (lf 1523791)) (node (lf 55528357404677) (lf 66526963769369) (lf 3342663) (lf 55528357404677))) (node (node (lf 40133852209157) (lf 3557187619) (lf 136355079848104) (lf 12080701492)) (node (lf 10182728842672787832836) (lf 11953832472922519257092) (lf 206716307161176) (lf 117659019165736)) (node (lf 846763051944411276) (lf 1827023) (lf 3375385) (lf 1597540)) (node (lf 1324114368157466630) (lf 12839366271999406604316) (lf 3277149) (lf 1324114368157466630))) (node (node (lf 24740957921293) (lf 12349530278) (lf 8389501029) (lf 15435874311)) (node (lf 12147925125) (lf 44535120453701) (lf 16846250171) (lf 11543543852)) (node (lf 6509830161) (lf 5839151123) (lf 3309863) (lf 14362992726)) (node (lf 1333088032240467976) (lf 12986944728738332016672) (lf 3424615) (lf 1333088032240467976)))) (node (node (node (lf 872488965) (lf 1053944579064422562) (lf 59930162520101) (lf 3473785)) (node (lf 3288473613) (lf 137451571470506) (lf 1657385143260282928) (lf 126454038577176)) (node (lf 10330573011789929414664) (lf 1695949) (lf 17249042680) (lf 13423263816)) (node (lf 1351717) (lf 122060220809366) (lf 3350935) (lf 15435874404))) (node (node (lf 13221798021) (lf 1450033) (lf 1071984270166999238) (lf 3473791)) (node (lf 3422740499) (lf 21475229728) (lf 16779067602) (lf 126454307012636)) (node (lf 102815008792731) (lf 14027432133) (lf 3178761) (lf 1523812)) (node (lf 99517145063587) (lf 6241869851) (lf 3162443) (lf 99517145063587))) (node (node (lf 40134926082057) (lf 169328347856916) (lf 16040960235) (lf 1523847)) (node (lf 99516339626131) (lf 13758931077) (lf 140754200363192) (lf 136350717116456)) (node (lf 14966595743) (lf 6510223437) (lf 3490073) (lf 16644595832)) (node (lf 127005875314855) (lf 6510338135) (lf 3440993) (lf 127005875314855))) (node (node (lf 95118293082253) (lf 12282282134) (lf 8389500973) (lf 16912449543)) (node (lf 1252013892092182534) (lf 12101460473106039095364) (lf 1711436586065690716) (lf 12215287860)) (node (lf 88521223381137) (lf 14698602707) (lf 3424553) (lf 1695844)) (node (lf 128105521160357) (lf 140752589668560) (lf 3359083) (lf 128105521160357))))) (node (node (node (node (lf 9518817198302440767492) (lf 8560118009301034123400) (lf 1859683) (lf 3441009)) (node (lf 148439304372230) (lf 136901614297257) (lf 138554371817676) (lf 98966247473176)) (node (lf 100615985504407) (lf 128106595147913) (lf 140754468946156) (lf 12080242740)) (node (lf 1008894837821505680) (lf 1720468) (lf 3244331) (lf 16912449615))) (node (node (lf 2483134469) (lf 130303739125925) (lf 13134568224772871192612) (lf 3375485)) (node (lf 5436088337) (lf 103916399665309) (lf 974899) (lf 98966515908636)) (node (lf 101715631349911) (lf 1794243) (lf 3195139) (lf 1491044)) (node (lf 29140078370853) (lf 66526963769431) (lf 3506497) (lf 138555109113976))) (node (node (lf 581639) (lf 401453) (lf 136904835915977) (lf 10469212167)) (node (lf 1220629) (lf 1614019) (lf 974935) (lf 12215189544)) (node (lf 981871590655615122) (lf 1695823) (lf 3260687) (lf 1695811)) (node (lf 99517413499013) (lf 68725987057755) (lf 3178833) (lf 99517413499013))) (node (node (lf 92919001325701) (lf 103366442524836) (lf 1941613) (lf 1695879)) (node (lf 10537345173) (lf 98531217785703672605851654) (lf 8389615723) (lf 11543273516)) (node (lf 18143888220177) (lf 101553310987325458780586000) (lf 3490077) (lf 117661166649416)) (node (lf 8486285992611741450374) (lf 1004422578034032798) (lf 3375461) (lf 8486285992611741450374)))) (node (node (node (lf 1204359) (lf 163834346430498) (lf 7181492323) (lf 3539313)) (node (lf 1302663) (lf 136901614280857) (lf 909415) (lf 13087473688)) (node (lf 6715326495144419672198) (lf 1044945627757707400) (lf 140754468831420) (lf 12080414772)) (node (lf 11208532131) (lf 1761367) (lf 3522861) (lf 126458199326806))) (node (node (lf 10000343173) (lf 8707655931444491223180) (lf 13208400242012121219110) (lf 3473789)) (node (lf 11879456905) (lf 139100906021021) (lf 811091) (lf 13087506460)) (node (lf 720660063086346376) (lf 1679437) (lf 3350935) (lf 1523779)) (node (lf 55528894308389) (lf 66526426882073) (lf 3227973) (lf 55528894308389))) (node (node (lf 1630343) (lf 401425) (lf 136355080093896) (lf 11543085063)) (node (lf 29139004497941) (lf 1613893) (lf 25233924214) (lf 109962437656616)) (node (lf 103914654638229) (lf 909391) (lf 3211543) (lf 15033172035)) (node (lf 810742502202318980) (lf 53332555702301) (lf 3424599) (lf 810742502202318980))) (node (node (lf 110512261243017) (lf 846777897163456660) (lf 68726792478821) (lf 15033491552)) (node (lf 99516339626117) (lf 8486430125394151096454) (lf 16980599019) (lf 13892943916)) (node (lf 6509830173) (lf 1008921229322190992) (lf 3178789) (lf 136352864600136)) (node (lf 10920688686960707141640) (lf 12986944728738600517712) (lf 3539301) (lf 10920688686960707141640)))) (node (node (node (lf 1597603) (lf 129205167038635) (lf 15772442787) (lf 3408249)) (node (lf 927837191354318982) (lf 1116994424494424216) (lf 7315529777) (lf 117657945423896)) (node (lf 48930482233353) (lf 745551) (lf 909407) (lf 1523894)) (node (lf 15235080355) (lf 103367511432038939215052822) (lf 3473717) (lf 126458870415456))) (node (node (lf 13221601413) (lf 11879702695) (lf 128108608643239) (lf 3383707)) (node (lf 14027202705) (lf 139100905906333) (lf 2056419) (lf 117658213859356)) (node (lf 828750302635262088) (lf 6241755205) (lf 3514795) (lf 1695930)) (node (lf 55528894275589) (lf 66526426767385) (lf 3408201) (lf 55528894275589))) (node (node (lf 22541666230281) (lf 3557187603) (lf 7449976939) (lf 1490951)) (node (lf 86321931657363) (lf 13758963909) (lf 25233924184) (lf 123156577386536)) (node (lf 846764701413179532) (lf 1958095) (lf 3408153) (lf 15435874371)) (node (lf 100616656707747) (lf 1826911) (lf 3318163) (lf 100616656707747))) (node (node (lf 24740957888517) (lf 12349530262) (lf 7315693645) (lf 15436144742)) (node (lf 6641530511650192507012) (lf 48933703852103) (lf 16846119099) (lf 126455380754476)) (node (lf 10625756950164750401552) (lf 1761491) (lf 3326247) (lf 15033172047)) (node (lf 1333091880732508168) (lf 12986944727638820388896) (lf 3457383) (lf 1333091880732508168)))) (node (node (node (lf 1409359877) (lf 1417261) (lf 59930162274341) (lf 3506553)) (node (lf 2214731785) (lf 137451571470490) (lf 202317522141232) (lf 136349643374616)) (node (lf 10330573015638421454856) (lf 1794253) (lf 17249042656) (lf 1491023)) (node (lf 29139809902627) (lf 118211594469526) (lf 3375425) (lf 16643981412))) (node (node (lf 7231862348606289805445) (lf 3288703017) (lf 1071984270166999206) (lf 3506559)) (node (lf 10134659219) (lf 565315) (lf 991351) (lf 136349911810076)) (node (lf 102814874558611) (lf 15906513101) (lf 3178765) (lf 15436562534)) (node (lf 99517413499043) (lf 14967070931) (lf 3195211) (lf 99517413499043))) (node (node (lf 79791760605864921497911300) (lf 1387137825643986964) (lf 15906726115) (lf 548871)) (node (lf 10537312403) (lf 918844288368394372) (lf 17181909176) (lf 138549740404776)) (node (lf 10671579287) (lf 6510223433) (lf 3522841) (lf 16912449603)) (node (lf 100617059360931) (lf 6376087639) (lf 3473761) (lf 100617059360931))) (node (node (lf 95118293049477) (lf 101717107974313) (lf 68726792429645) (lf 16912539772)) (node (lf 1252047976952643590) (lf 12101460469257547055112) (lf 208915598884972) (lf 12483723316)) (node (lf 123705863938201) (lf 14430134419) (lf 3457321) (lf 15435874383)) (node (lf 6789194545579406164104) (lf 123709957996704) (lf 3539307) (lf 6789194545579406164104))))) (node (node (node (node (lf 1204357) (lf 8560118009301034107016) (lf 6913040483) (lf 3457393)) (node (lf 1302673) (lf 136901614297241) (lf 130307833036972) (lf 12215058456)) (node (lf 118209782161559) (lf 128107132035269) (lf 1153060609606910140) (lf 13893009460)) (node (lf 1008894837821472912) (lf 14094467220) (lf 3391789) (lf 16913129596))) (node (node (lf 2483200005) (lf 130304812884133) (lf 1603340847750348836) (lf 3391869)) (node (lf 5436219409) (lf 139100906021045) (lf 1007715) (lf 12215091228)) (node (lf 101715094462601) (lf 1925315) (lf 3227907) (lf 15436529766)) (node (lf 24741763391493) (lf 53332287348761) (lf 3522881) (lf 24741763391493))) (node (node (lf 1122439) (lf 3288670225) (lf 136904835915945) (lf 10470088732)) (node (lf 29138736029715) (lf 1630403) (lf 7986798679) (lf 12483625000)) (node (lf 1286173) (lf 663631) (lf 3326223) (lf 1695939)) (node (lf 810742502202319010) (lf 53332555816989) (lf 3244369) (lf 810742502202319010))) (node (node (lf 110511187370117) (lf 103366442524820) (lf 7315742821) (lf 14362001415)) (node (lf 99516071190661) (lf 98531217821735768159698950) (lf 8389615707) (lf 13087637548)) (node (lf 2214830105) (lf 123709085556937) (lf 3522845) (lf 123158724870216)) (node (lf 8486322024707295297670) (lf 1843297) (lf 3391845) (lf 8486322024707295297670)))) (node (node (node (lf 1335431) (lf 102816082665643) (lf 6913024035) (lf 3391859)) (node (lf 1433759) (lf 136901614182553) (lf 7449960551) (lf 109961363914776)) (node (lf 7895918115861830975622) (lf 1044949476249747592) (lf 1007727) (lf 126455917625396)) (node (lf 11476967587) (lf 103367511432038939215151174) (lf 3375413) (lf 136353804124246))) (node (node (lf 11074084997) (lf 8707709976289488486540) (lf 13208400238163494748198) (lf 3506557)) (node (lf 14026940553) (lf 103915996946589) (lf 811059) (lf 109961632350236)) (node (lf 828750302635278484) (lf 5436448837) (lf 3416479) (lf 1597626)) (node (lf 29140078338053) (lf 66526963769417) (lf 3293509) (lf 29140078338053))) (node (node (lf 1122313) (lf 97318524526761) (lf 136355080093864) (lf 11543830572)) (node (lf 29138736029701) (lf 55530505183301) (lf 206716307161176) (lf 11274936360)) (node (lf 846764701413228692) (lf 1712335) (lf 3227927) (lf 15033983072)) (node (lf 1368103) (lf 68725987057693) (lf 3490135) (lf 1368103))) (node (node (lf 6198790635083801870468) (lf 101717107859607) (lf 59930565189677) (lf 819207)) (node (lf 10537312389) (lf 8486466157489704943750) (lf 16980599003) (lf 117659287601196)) (node (lf 2214797329) (lf 1728595) (lf 3211559) (lf 138551887888456)) (node (lf 1333091880732508196) (lf 12986944728738600517664) (lf 3359079) (lf 1333091880732508196)))) (node (node (node (lf 873787397950718084) (lf 129205167022243) (lf 1053968771877191842) (lf 3424633)) (node (lf 1187857) (lf 138001260044443) (lf 202317522370640) (lf 123155503644696)) (node (lf 10330320810210796666888) (lf 876623) (lf 1720442135784570974) (lf 1491011)) (node (lf 15235113123) (lf 103367511432038389123694614) (lf 3506485) (lf 136354475212896))) (node (node (lf 11074183301) (lf 11745452199) (lf 128108608413863) (lf 3408255)) (node (lf 1204243) (lf 851282596235411612) (lf 2056403) (lf 123155772080156)) (node (lf 1269787) (lf 7315497029) (lf 3547567) (lf 14362820694)) (node (lf 88255274378863047984037892) (lf 6376104027) (lf 3424585) (lf 88255274378863047984037892))) (node (node (lf 40133852274697) (lf 1482805) (lf 7315742763) (lf 1491079)) (node (lf 99516071190675) (lf 112713432342661) (lf 141303956185273) (lf 11275108392)) (node (lf 10805829787) (lf 1712209) (lf 3424537) (lf 15436636262)) (node (lf 127004935774371) (lf 53332690034775) (lf 3375457) (lf 127004935774371))) (node (node (lf 9887797112474236461060) (lf 101167352037526) (lf 7315693613) (lf 16643981319)) (node (lf 1237015) (lf 48933703852101) (lf 1135045110511911098) (lf 136350985551916)) (node (lf 123705863954589) (lf 1794259) (lf 3375401) (lf 15034081376)) (node (lf 1333091880732491784) (lf 141302345490641) (lf 3506535) (lf 1333091880732491784)))) (node (node (node (lf 2483101701) (lf 11068262641749675245580) (lf 1603340847750594628) (lf 3539321)) (node (lf 3288473609) (lf 1126003273486385306) (lf 202317387923504) (lf 138548666662936)) (node (lf 10330573015638421438472) (lf 1925325) (lf 17249009888) (lf 1695926)) (node (lf 55528088969251) (lf 122060220711062) (lf 3408193) (lf 16912449636))) (node (node (lf 73735) (lf 26941055115281) (lf 1044962122311188646) (lf 3539327)) (node (lf 10403094675) (lf 581699) (lf 8121147495) (lf 138548935098396)) (node (lf 120409073885339) (lf 15906480325) (lf 3162383) (lf 16644522104)) (node (lf 99517413531813) (lf 16846151899) (lf 3244363) (lf 99517413531813))) (node (node (lf 84122371432581) (lf 169328347742228) (lf 15906726059) (lf 1597575)) (node (lf 12147925139) (lf 1630279) (lf 16712007864) (lf 98967589650476)) (node (lf 14966579355) (lf 53331750363153) (lf 3195163) (lf 16913031292)) (node (lf 127005875298467) (lf 123710025195735) (lf 3490145) (lf 127005875298467))) (node (node (lf 112711552966797) (lf 101717107974297) (lf 68726792429613) (lf 85772107743256)) (node (lf 87421443301523) (lf 12101460473106039095304) (lf 208915598884956) (lf 12080144436)) (node (lf 123705863938193) (lf 14698569875) (lf 3506473) (lf 15436734566)) (node (lf 8560118009301034123428) (lf 140752589668512) (lf 3285391) (lf 8560118009301034123428))))))
set_option maxRecDepth 524288 in
private def p2236542 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c1f242ef858e0bba175c2c705d50bb616382ec82bf0d4c0af47f380921fca48cc353069e246248ec48d10f3101c216454d88aa145a2a2c5450109001600288790a99246e12a82530356149a292c5250009018603081fc92330ff43bb49178f86109a092c273024a09ea48ac4af0841244e0848274922312bc12e490f84220a6a486c4f30535084e1098198921718cc30949098a2e0f541cc4907821609d2482c0190a4d240e083839e915b22b409a4901812a23fe024804b04e123f615488fb89e6085414d48f98d0206b434c44d3897e134a47bc3dd0b7915a6042853f0c4215a247ac4e309fd23ce174839e8a47148c2d545ff809e04b22a2c5ff0a8923c60d686f291df1ce41ed873690a309d4139810510a123b616f82cd061123ae0d881a50dad23960e3861289232394252849091cb133c3db88e48c4f138c25e85938c4e13fa248c25b0942164c24884fe91d30f541cd48e784220662472c86b0f650f5e1b883d7071d01ee03d817b02a914863108521000916b630885ac8c2f185c30c860486f70e741cf837b07c5238e3e5862491c31f2c2bb45c3879e13fa18cc5c30631237e14584de91bb0a8c13548db8a3a137246cc1ad03ed235e0e7827a91ab0a0413a48d384320a823f1c11f0fc6096a420c4650a15189e4208626911311cc44484d491a317ac2104827889601b4186457d904e15f2419c4fd1002127a317c2e1085d17ae41985ea8ab718bc2ad455d88e613f22abc6190aad14de29b855c919f091429845418a820212466c7e3023d232e17088c9880e10aa463c28f09b9231607582669187073426848c181e2099a45fc4b708060cec1c148bd888a1362118c07f0461210e421857c8a6714cc2be48bb82da14c245cc18d04e522de3e481f68af718642bd45318a62135245ac0f704e91f263e4857a8b7f16fc18c48b3904215e2458c407083d22be0e781ee915b013c0fb48ab848a0aea454c28704e5229e0838274914b016c08f48a3820e228614182748f671ecc26745d383aa09ca2e0c7b309a9069e0d381f68a57174c18c852b0b81227e0e7842e913b12dc43f489b89aa046430e88998bc2156a44bc7c90aad22561558215046114ee0bc853a9127041c13b4891876a13521e0c44507811ece3d9825a911f108425384fc8b9712ec15083770b95223614d829909ea172e0ae8144839b1ecc12c41c78c6a172a004c1c700120732445c473099622263db84fc910f02c404a4549800a034c29086210a9122161ef837b0731220e1bb8382910303a41c3406780ce0b64186487f85aa0e0a2ddc4bd0999148e29185bb063121f6083883e90f7101c21048798c46149243bc24d06c6127a43ac2ef08920baa248c6190c5508e622d849104720a6a1e0c2e9107e12e421f415f82be0f041f14873897a133a438c4a70956108c3e2825890df1c440d6879c90db123c28b486b895613fa434c865012a219e09d829c90cb083c14d4863891a125a408c13d1021159627184fc8a6b14d42b248618566099a42fc51f0a112176108829e90b7039442cc3750709215e156850890ab0764138485388fe140222bc21f0446115c10647d789720e122d3c2bb0b4e1f5c2674809874a133a103c205031a081a2f7c8090bdd21460ec8094909f1ecc266484d8562158e0de826a830718a42b1415b87f6100c0ad818290970cfc282484983b6080a423c1bf0b230ac4132452f84be14bc2c84845891a10b2421c5330c3514be297859f057521062978615099520fe174839c8a63185c298883d8b420aea41dc4e308fe13f23e9c2bb0fa6109a41cc831106f179c266483590320aea2c5c2230b1613f2419c6090c5920c62038422905f005c16282c7061920b612e882b8f8a108a414c1d504e118be2f0862e904f14cc2ca47b5869e0d4418745678a6e159a2c5c62d0c12162a2f3c7b50bcd209624f84271047180c410c6290bcd207e0dd8264903b0ddc1c2481b8a62185c26648198b4e1f5c266455f8c46157a2c3c6290b0d205e06b82668fa71f4c2f348158f62167a409c0d90261160e311858290230de406145e98c3217a2397c72f0cb6005a407c28109b920361ed83909017105425d48098c6a18022dec0850632150431185bc900f1f4415d45df8bc2177a402c3ef0c4e18a42ec480386ea0e72400c7cf0c051ffe24c85170ffb18cc30047fb81be099a2f9c6190be518ce31a86328ff313c425d47f78c32185a3fac7cb0c251fce0ae80c1021914e629c85cb07211fc624684988fdf059c15d47ed83b609ca3f5c6390b9b18642e647e986ee12ea3f3c3ad0ec9166629b85988fcb0dd41cc47e38b2218a42aa47e181b21f7e1bc83848a77060404a405d810a017429f86210a7516ce078826a8a8f16cc296c0850a5a151a3eec3cf07dd1f6e0d282588fb306c412c47d78a6e187a3eac7bd0c551f4e314859e8fa3167c3e7c6290c4d1f3614384dc8f9718d42f74007800e00440e447c98c321682294c005010a149431185408a4f001429485268f8f10843e2c5950f8718242f547c18a6e169a3dfc0050632149c30885be8f7b14c42c947bb89fa1ee626687b78c4e1ed631486148f6718543d8c6290b211ebe0bf817701290c9e193801687eb0d6c1e683f48f5b0f1c1eb83ee8f571eac1d283af0ec91eae3c483a90ecd1ea61d283b30d291e9e39083a50e45) (q (ReplayFast.packedGroup 6 0x92402d835d023e15642ab85fb0bb6127428a83f293f7146426c49f984fa174a484c375121127de28c850893eb092449749f393d60aea3e4c7c903e922de45b82ba93e30ebc45d49ef89da12ea46fc44b11bd27b60b1813493d717ec2d149e9851627823d4c0cf0a5e0aec00f87a893c708dc4f149e7836a09724f2c13d0539278e0c9821893c306fc151826493bf16843f749ab835626aa2a3c547085527763e087ee8a8f151c171484f909e096a4edc0e5070927661c18385019700e416e405180a2032c08f49bd88de26f24ebc39306e614a24eac1071005274e07c852893a3145c3fe8496900315944008498935f183431f849d0a2e0d5c4d749919282099c0de89909393272423f862d8f8618b427e49cf898a0f6c28b49cd89fa200424b49cb88e606b427e87d504b1258e26281c70c660e3c4b18516939311fc4ac49c788f6090441940ed8d4e03b430c49c582120df441f40db855e036c13549c3850209a23f7c2490fdd270638184450e1d26fe29585bc937b10244ac49bb895a10ba4dcc1cf04e526de2df840b0a4d26d632286ab0b7926ce2c185409363104c0ef843c935f0f541fe49ad83be110a4d5c54113530674292452b848e05bc15d43d38a560f4a4d3c347069a125a4c9c40b132526963bc87510cde16f24d1c2450d8126860b388ce933f015c08f41a780a2069a4cec16f0a85265e4cb811c933707dc0c581f49333074c0fa499792d207d24cac787002a002c0098628924b1fdc2dd416589de13b4349800b1249015602a8165023d264e0cf84209323036c076872e931f094c12a81ab0a51263646b81ee924b1a4c27684ef1249262e02d81f29313010401f811c930f0d1c1a6849c930b0ac415986a293070b2416584ba93030d1c1a583f292ff01540b7811e92fb0f9c28f4005800a03f24bdc34d0696145a4bcc947093925de2b881d292eb1234261851692e7119c204842092e3122c23384988fff12343ff496f898a1e3a4b6c42103de10140e7843c92d7205412c45238a460b4a4b4c1cf12cf03dc13d48978016225a478c1a511e12596020803f0235042e085839c92c70b7c244843a92c30694297495f8d5a150a2dac8210b6925762c0853712ad256e0b882ba92b306a4210495783ee07d40cd81cf04d209dc06280f70235255605e810e92a705c40b386b692a31c7c00a800b002618624a7c1c70aa525364108420929706340f2494990461262085c10b07c60e624a3c5df0c1525163c581a90ddd250e14084de896b12d425b843f04de0e724a0c28104c924fe0f781f7039e013c21f830d080a0b3421147eb8a2e1fac1c74825848211dc1ae8824927b22e40e4493b9042180c3f84939888a137a172c5430b520b9249bc407085d24d60c884ba9203002c4804933888a10f243ac00b10e924c61ec85bc925f016c0fb423f847e01cc111492d81da036c31049238e6a248a495c1bd04c9249e1f3851c9247249c491492986b616f2493c5090a1a13b427784830015249600a80130c45248e284850d09da13bc2418901802a004c3974897802a004c3034875802a004c31048698482127a42ac3490a8e0b9a3f3c245093d1ea644b811e8ebf06a40fb475b896e0e123abc4690b7904ae128824f120103fe06c810101fe04ac42a80690129121601d848504651d4e108890d00291d3e47d80128e971ddc1d986928e031c043bb47478c460eb430747438f521e241d686968e3313d41e14701874a1dca373c6e70fce1a3a373c3a9076a1a52365c6cb0d2e0ed43b346cb87660ebc34746ad84a60954293468d867e0e220a0c4730dad03fe1bc80ff0282030a334c50109fa0f241e884e50b7d197e35081ad0d71050e0a183248c9f0b141c4456d841e08442cd8094836f1484293856d0b7e11f40db4647855221a200bc66d002d18a633e86288c47190c31146218cf2188230cc6570c31184632986108c1f19a430746098cea1822303c6470c0d17f633885fc8bc3192c2f045d58c9e17522d8c6610b6118d61a888748657199419542c7809a0b1a177c35105dd0bae1a882ea85db0d44176459b8cca166a173c34905cd0b961a482e485c70d2417142e7857e0b9a172c2bf05c90b8e15f82e28657197c1954015802a0caa005c00b0655004e009832a802f1d3c00b46298ebe005a311c68d002d18863ad80168c331c6400b46118e02005a307c74b002d18263ab80168c0f1ab400b45fd8ea6005a2f0c6cb002d175637380168b631d0c00b459b8e8e005a192c325002d0b1e163801685930b2400b42c5858a005a165c2cb002d15d62cd85748b5f17542d745718c2215c22a7c6110a9d152e308854a8b5318442d845258c461492042c621010916062d485808b1b16a42c645b78c3216da259c6290965173e2f085ce8b7317842dc45fb8c12181a2fac6090be9116631a84588967183c25944598bf6116229fc5fd08b1021629f80848a87150c042492184fa1fb2428c28310a108e61aa823880bb00fc02e491f897e133244ac481112921d6163887483a7010c0e941d18086074207dc04101f50b4e15e82d285cf011417342e5808a0b92171c04505c50d961a3836481fb010407e406f808e01ba1b5c34f06d50db61a7836c821f0124087410d809204320f2c04b03c9078e02581e283cf012c0f343e386a60f8a16ec2c505b9105e165841687cb) (ReplayFast.packedGroup 6 0x2162183c73906ba1cdc47783a3140e1b1c1248715050e1a240b8850e856f072c004873909d6092438a82870d1205c441e80090e72072c38a82870d1205c4398830709d609241c686590e5a1ccc2bd85e90be60adc39e848d057616742d186330bf61274261848d06c60d6c2a384a7081a24c428b42b7856e09240e584d705d215fc49f873a89d7282c0e54307839614443988737001223bc275853d05be072c39c86590e5a1ccc38a82870d1205c4183883c8aff072c14086fd050a1b1c0d6873a860f05c426285cd071e0f5c25483070a2e122c494850e860f0c1c31f453d8396002439c83a7141113ae15b8737001223bc0e584d7140a13ac288c249141513ae39c868902e20aec34483a70b4216942bd85df07e60d5c187804f0e2a0a1414086c70dfa107646c873a86f7241c1bd4077810a14f403b441981d60e121f4c24d05750ee61b1854285c713a450e420b84920aea0e5c0090e721964396873309be082c398844508961cec39e86c7091a09240e583db07b20b8c0b9836313e61272171c2490986123420385430a8e16a43e582e30c0208b44b889288397002426f820b0e62112c3638249088a1cf4261848d0e76101c38a83e90e721964396873303960ee449484e908ce1ffa1dcc4c309d6145c2fa863a8397002439c82e7049219643968733093a18f43018517104213a42758a1303950b9e1b189788417002426f83e90e720d74411873d088e1cec363824904160b9c0b9805907e6178c2ed85dd0b0216dc2fd81f70602107424f42e780121ce41f484df10461cf439d84470d8e082c124835d05ce176430183f3093e05b423284770d521b8c15a850b096e1642173c6590e66150c004873907d2137c411873d0e76111c363820b0a22144c124835d0f6220841dc849f08ee1b8c17384190a1f0fcc259c3070bc5106600484df10461cf422386c70e761c5439c86590e5a05b435482b513221bf40d6842304b20b4435642e78ae216a4256840b0832106c0e981ef0aee15fc0e385b90bbe0bec18083f305ce013c02d816307221a2407b81328773196439985430ae2153c2d480090e720fa426f88230e7a1cec22386c704161444289848b0a1e09241ae86010c1a181430581c70b0216dc2ef83f307da058c0b8816d0d121aa450b82e7077212b4205839103a603dc0fa804f02650ee641086590e5a1ccc0e584750b7a0ee42598391017603ea288c24906ba19643968733115e18f44bc86030c0a182c2a188210b6e177c2d483f302c605c40b686890d52285c17389cf094e13a427585bd08ea286a105c2490cb21cb439985110a2a22bc300860d0c0618143e088210b6e082c22cc1730575082e1ae854110aa160c20489bd08ce11644c9820a90470bc400483e90e72196c21482ed10460f543f288ee9047130c246835d0cb21cb4399863d0a2e13a427589790b7a208c39d497982e609344bc83f28c7b18f431d85df0bf60fcc15c849c943f0dd41c1482386ba101c23a82cf10c6208c20f4a1d89d616f250dc2cf083d285e17f804f142b039409a485587b624c442a82cf05f5284e23a85bc942312b421543e98012137c1f48a10941f104425d43e98e721c54509873d091a1ce438a8a130e7a130c32d86590e5a1ccc5078601142e0b7c1768a15089617cc39d86c70c72101c124822d12e20fa44948a1989d6145a50bc4c3071a196439687330fca0f5450b873108961cec3638407049212744b883631252151c27585f30c72145a50bc3b113aa1a22507c7390e2a284c39e84c30f9618cc50a87e507aa283c28b4a158e7a0b7c21584070e75284e222873107621a2408389d504f310dc13c4a0f894e12845074a118e72196439687330e6e13141d18731088a112c39d873d0d8e101c24682490e2a284431d89cf09d213ac494849d0c021f2c507488185b22202494c363125128462468407098a17d62fa8a0f937210b2506c4b10721248e3e5842a922f06b443d42b789ba0adc505422d845a127215bc2b70e2922be1ae849c902b205412d47d388ee12622c8c17102da1a244ed86a888bb13bc284433b92461b8a15bc2b700121ce40b8833b0492117415d859f0f621cec23b86e305620ad437e86a9035a033412f445d86761194286433b89b20adc12480090e7205c419d8731088a1cf44f987f0867705c4124835d13e6127a183c7c105750ade3e68688845b17bc2154227885617dc2f985cf0c720e3c0fdc4a9139d072e2108959033606b437185910df9056e0d684228013146426c80090253146426e4009940e282428c812902b61424506800882b71cd425b84ef09da0e0c19f890080131b1c39d86fd035a04a423287350012056c2418481056a24043548377019a0e0c12f82cd122e16520adc73b0dfa06b409484650a321b8c15b823d02b6072c201848708be11740fd838b018a0374077825f0e5e16540cc821b8a6622ba0fdc2cd060e109c39885ed0b0224ba0e5c12908ca058c0a6838b059a1f4a0adc519067e0cf41c5814d0805002611380088253146439a850d0a0a12dc27784ed0eb60e0c26c84dd1202098416d8341067622fc094814d02b603d415b80890162004410d822d03f6072a506c2810e29282e50386c6941328143444a07850a1c52502c2870e29280e07480d90e5d280606f80f30e5d27fe07b811693fb0b843f5455982e2))) (q (ReplayFast.packedGroup 6 0x3341d9811f013e14a24efc9df1441289614181050265288e09a8159026128860a582f104261964396825904be094c12a80d10a4216ac25280090e7e133430a88210846108419b82d28297084c004873f0296277c12c825f094a031426686151042287650b842293bf1ec430a89de90570e141c180c5059a20ac12f4a17859a0e2a0c1c1690a85052e004873f0e62084c32d81ad0346285c21482ed0296060c004873f097e196439984d10c261f2c2d3816702d21a2438a89d50e6e0b8421783bb83a20c062b8854285ff0324293414b80121cfc25f82ff09a2052c30a42ff80121cfc0c1c3a9076a1cdc34489d50e29052e004873f097e06d40d186590e5a1ccc268861d0b72052c06280c90a4a060c053809f06020bfc16682e10e6e0dd41c341838cb21ccc2a0414b8f62060c0da81a304b6095435685250ac2150404dc169013605240a583bb0271286e3568a08942f06b436387310e7a285c066873d14361b1a50bc0090e7e1c540ed8a170d12059c1da89671135286e3448a178e2a284e0ed828304e5106e00484bd0e7d102e25184af035a073426642138426128c25780090e7e19643968733099a187c30d85990bf6102c12c841b093e09342a1421386ae101c39e84a3095e1014004873f099a187c2cc825b04b20314066819b035a06c434486c70dc6284c398844900da0c4416a82d9070a112439a865b06f20ddc417890103ae084a509c0090e7e128c266861f0b321cb432c840b0e660d842a14a0b834606d435685251413032412d440b895e102c12d80c901a2149a503c259140b12bc2114a018346149a4fec1ad084d27ce04f80a1093d277e00485bb0e7d26fe050809d07e526be245849a88e3139423884fc935b0b841ca4991859a013c186497986ea04341c2495f81e20e124aec2af0b6524fe25584fc8013002438a492781ca0e2a2dac7cf0af10bee20f85b505f5233627384fe919313fc27e8339078a16fa2c8c1730b791076239842680ab091c22c400980aa002440786fc8013002436382850b210026004874100aa1f34344841d049224fc3984871819a059c397c8cd04bd18ee12f8259019e1ab2316c473035a23642bc87b10beb20842edc91504b1164602a84dc8ab311b42df45118bd2045208dc0b3061504563158564822706b421388710c59015600487410bea138c2888689022a1964396873302261074398811b050a0a0436380550df9046e20e8731022617d4004874109c61cbc2888689022a1cb439984df0b221b1c124805b02361bf44ae82730c62073c48484ff0aca07d423c855907a5046e2fa841d0e621cbc00487410b221b1c08984e30a221a2408a86590e5a1ccc02ac11b0c62242427f856508f226fc2de83d30b4203342ab80548b2300243a084471191046e2c085370f821cbc2888689022a196439687330492016c29589f5133615040d589d30a4a031c08d441d8b2218ec26f41138e5e131400487410a221a2408a83dd06e2249c14282810d8e1bf412485db0c4a18c40e387c107220aec089841c927f016c20e85db8bb6159220ec6310b021072493c0090e82138c39785110d12045426f863b0e62249c39e873b08e61594318893f088e1b1a49fc5810492016c4ae88d90df9249e1b883dd098a12344fe491b859a0e22484c46912111d5e3ab85bd1213139427e4907891616f2402c80509fd10c60e784308e5f1cbc39b48e388e620ca465c44b09bd1cbe397873a8fff096c48d825e8e5f00243a084730e5e137c4a184e30aca0a1437e862b0d8e17a40d6891513951cbe26b863b0cb61cbc176843704e51cbe26b82730a221a2426b80090e82138c28e863b04ea042407b8731022a1f941ba83f907060e1406280390e5e07540ef86c70e7a016c124848d0986046c29b89ae8a230a1c3ff828709be18ec39880090e821444464c73d0e7611cc31e88e30ac91446262828709be18ec39880090e82138c08a86590e5a1ccc223873b0d8e11cc1248565100220cc312862b09160d841ac81c70bd223dc2de8371071e0e4417980f7084e0adc2884855817203ea41ec1ad03dd208e261848d11911ffe4538736822b164426f863b022a1a2432d87ff0e6e041c4ea827905d91ffe2c884df0c761cc400487410cb60e3417585db0e7600243a085650c5617a431287cb09c618f439e84470d8e0924400883309120bdc213841f0a2210144d6463d898a1234465463b80121d0449c844b0e7a1cec363830788e60c1a2fac009124d04560048741022a176e239873a8bb30aec24f816f06c916de2a181f5133625da08ac59100121d042db86fd1286159431286310c661f042c085d90d8e092415d8115137207d22dbc59100121d0432c872d0e66159431285b70c661b1c26f85d980121d04271865b0896111c39882ed0e7a0eac261848d12121cda2e6c0c50709164614286c705021bf414386890b221cea2dbc6310b531f042cc852b0b5206ac0ce85298a52257c12d4529818e14a22d4c25f04b2033c4af45918cb21cb439981ad0b2218c43e0859904be096406786ad0a56150a2c8c0090e8215fe271855c8ab315ec4ef453d879e23d2288c19b035a1bf450089c2860f09242468800856f077c13d41cb86ba0fca004c0090e2904361ce839902c202f408640098012072c15b83070e720a1414386c70d120ec42ac84eb818a) (q (ReplayFast.packedGroup 6 0x180c305858d1042177c111842703960b440b98076944f1234513870b0de209144a44a27891a2984513894915b72b6c3774a27848a2b6c5134ad9959a0a1426b837505de0c2452f872715b2091451386f115b7089c3744ad995b229843854ad9891a25243704a5f8f36297c3c9429f855a13c400a813f053e065c3f44ad7959a2b443c387a30ea61c4c37c8245091a1e7c4a4c47712912b361528acc929325245274ad5949e2b4e2f486050fe311dc12287f095a3104c0eb8447087a1fac142872b082613c415684bb047212dc2854acf842e0a6a566c28b103d08d624685bb0c2e12620abc48d0b761e82092c157046a0492565c70d0e1e11cc49dc93b10f52b263cd81ad0e1d2b1e2c081f4958b16543de87c30c56223a561c44506212b060ef82b7024609ca55fc4c50e112af631584af0bd2108255dc30308852ae61088ab4956f0a1c449497792ee150a55ac4f105352ace01082f90401239e0eb88e68297052c2dd4ab1891a28ba557c79d08e61e9241bc83710f52ab627885088ea708441548aad0ea508c610882a904622ab625b829a955709243614aa984921b52553c4830902005242ec1bd12b91d4e42e82a9046221fc3a947c58dae1b7410386d88463084442e82a9121e1d4c278875b018a03940788383059a0cfc118819b03721f1436e869f0ede1c4c3cf821393ea15e43d8882104251f1655386c30dae10743e2825e954f2a9c34281130d312a9e553857913ea1c0c0898768954f1ec4410841d04be1c32552c0cd02ce14ba551c9d302312a8625084fc953f1ec43e7886b04b52a7615d825f04b2091c54dc54315330344356485d855204fc27a885c90872244421892e952f17a43fb84210946133254ac6ad11912a4e23f81a90b152a4603e8232951f16040fb4a8d841e08a2545c4f5027e0a7222fc45f12192a261d98872950f06b40db40fd817203f244ec71509e613d444e8950950b166431d4a8389c61edc2b284ff08fa0f142de44f793060c9c19284f69503077c1394a7f81c628b253ec1ab033a149a2b4c56902e929ee0de81c50c51239e20981b911cd209609f81528e3304fc38c44858352209207fc2db0909003600680fe94f3012c026844094ef0d441aa84408eaf09343ab41fb898e07ea242c03509091efe15e87be920f0d344834929868e24a24e9c04113a523de1a588f681ff0a0c07f4931869624c2528c4b914a1080615e8200936b1ac44da4a758506174a539c4c110110186128806094e30a143f549018e6a240243ac78310e9212627988488c6b013431a42ef809a0bba176c04d05d91cfe004873e94df064c0f24a6d849207ba535c57d04b127b62bb859d03da0aec02789ec94d3039c0e1826894cf17942114a65842a0a7a00ec01d0a9126a612d825901a226a2531c2d1036a108a069c02701a5298638182270e11297e3b482270f15044e239811294bb0dd43c7434380f200ec112834294b70ec41d1869d14b327543c74a1185c2071c3e58a110725295e077862080c3070403042eb809a0baa52ac1d904e5294e2ef81ca94a30e0c1c28039017a0b2a527c1b108ee21ea526c4df06ea111c1768a4b8216292618e885901960e0a523c4730e49089e2468226948b104c0eb843c86bf0d7c1f94a43855204f40a9462f880e18ba3dfc2cf05a21efa520c4e30a2d28fe1bc8269147b06ec0e182c894770b6c01e494d8c06129c4a64a39817a09d24ddc9bb072517be2f78498946f06842934a3588f615920aec0c102b928ce261848d08e612643008a3184e61f2c0e788788937119424d4a2f88e62002516c2a504cd28ae1538008945313c4153829c944f09143774a2193722882288c2450de9081e2398511040d288626288b503f517ce1c2838301be0b12103c47310f5079e10381e68b9f130c48e41fb87b6123443c85f70be6173c31c81fb0721280e153873e919b05c4466415d82ba043a4efc1df04ed07fe1f283fc815b07fc0568202936f138c402c3cf1009225e3598896927f00ec16447eb888e137a113c2e1098a0e8c1ed8227094e12b43f5488786ea27620abc157110d244622482e90881233602d83b1023d212627884f513290f0e1bf80bf0785204e0d68255018e09723dbc4e508da13f232dc1b10bcf179c0e6c1cd09a9179e25284af0b5704ac2684561878e0f641f74409881226da2acc101102512461e780cd076612421e4c3c91199148612f825901920344255825310d6149c27e83c907a2156220dc1b108fe24fc12c43ed878e0f641f6421387060e1416680c51222108a100c5210b560b4a0a5c7b70ac904ae2f384208137277c0cd81ad0d8e026c39e814b089204ac344806d0e2a0a0c424412b80121cfc20d881913be06b4363809b0e7a002439f8167057608ec066814b0892066c38a81db04f6080407b804f022e226430e84cc8137277c0d886e3035a1b1c0da81a30336052c004873f0cb21cb439984bf04261ce4266861f0f8216642b3812b0d1203340b3825b057609543568561013614a2095c06d0e6a196c38a8283140607f4127812b0a762892501c2830e6a196c0ec81d50a76280c09a484582d20fa2109c0090e7e277c0d686c7036a068c0cd814b04261964396873302da247c309861f0f961f042cc853705762884344806d02da002439f82bb047612fc38a828303fa073c4224a2182da) (ReplayFast.packedGroup 6 0x22fc07a814d0a191dce1ba88590072005c20984bb09e21ce23b1c3fb0e8a216435980dd0d6d1d161be8109073a146426c843704f51cd60f484c5098612f408882570f421e3c14a872914ba21641c1891300720a5438fca810c411c1e42c8039138a0ba416a8621110a21d420989ee8ddb26e441e46d1894a29ac0fb46b3894a033440a87ee8d271e843c7872914ba1db4174831b0fca042c331c3bf09751006252825904b606b420043fb82e2131425283fb035a092415d859f0f62100412d456d89de1fa226dc8590f19100606288590f150fee0b883ef84920d56252896b05750d4e25084a513950d461f7833107e50d3e42c87908637104c25c883f01230124528408b81160c6c3c184c301210c6e25e808b86361e0c04585ba863710043c3834f06a60c6c3bb851907f50c6e18d8090865b111c14784de86370c6c36882270ec6112c38f8323850a137a18dc35106a62b32119c2ab0465022e0458783063602463bf80910e3d0c6e04587830da20c6c142871e86371c7c200878701161e0c18d88a90ee604a4368832d0eed0c6e0458783091a10043c3861b0bf618742ef8693063614643bb84df02e21b443a2866308961dec3b183b106ba072c24e8497049a119c23a89308637022c3c186130f961b441a8835309b61dec22588230ec60b84566408b81161c1c38f84010f0e1b44191831b04fa211c39a8849054e03021a2c2b30ad9022e39a89ed08021e1c30f87c10116142c15682ab0d661bb412282bb02c605b448c408b88ca022a180c2ab10bd022e1aa861b0bf6184c3e5808b0cc60d143bd871f10821dfc41b848d034621e424c81d1049a0c024f6c40115be1e1a1aac3550e3d2106368844910810d5656c877306aa0c6c3bd86130f961b441a887630c7a1dfc0ed8443097227624d4c1a30a51251e0b983e8925300ec16e490381ee09c2480c92907e51b4604586d09083022c36881db14ed1ed62468701848a251a28dc4bf0f75100638f84010efe130c246808b0da21dec2398565029618943c187cb050a26e443c440181221e0c190877a8123022c36881db088e29da045c2490122138c045878309f21d143318345069e0d4c25e851b099a1eec30f861508f211a43e087cf057613fc0b184010eee0f142c8462d833615ae166842689af11e41e88500864311cc0a5417588f613f2060c4870a1502463c3808b0f061c7c0488acf09ae09241a783530a62058c1fe409181161e0c2dd861b0bf6187c2cc87c106460c8418d890109e218b414e84d707ce092415d8091014a210424f40918d260c843a28663068a02442a185450a8215ac0ba8147028a02dc060827504fe1c1c53e89a90ccb2a6412f462d86460c8418d890101161e0c25e82490e8a198c1a282a7055a0aac38388970dda0694266861f0f82166415d825f0fb605a454d456d81c62b8226bc08b0f061c043bb832106460c6c48084d701161e0c124832106460c6c15688bb112d135e045832306420c6c48080a18a3e2ab2045c71f06a20d4c3f2877301161a4c2b683a7014207a431687630ef61ed426b844514421dfa316c56d07b6022c34983a70965166e278850a896705c412484b3039515b605087770a321e1c124834f06a60ff40b182bb0b3e1f3c2b284730ef5024e15a850a81170a1c316859b0e0e028426481e90cca024c048808b0646131448187870a32137c3bb83db04921dec0d6873f055a13c44f2829b04e609d44f1856d039e29bc07b80e1088a10d44f687630976071c1d18a2b86de0e4249ec83d1326074a481c4f90c5a02841a783530a3a05f41fe48a986a20d4c481462d8ef6166c383831b06420c8c44b862d0f0e1d143318345035a11cc5628521157a0962316c31b06420c8c44b859b0e0e028428c877702da092415d85a10af61dec0d6883d154a18b438f459b8b3624f44548786927b24f43bd49c986f20b2249ec93d060e1dfa49ec59b127a1bb41518734927b166c49e8a2b0f0d24f63bd81a908ee09241a8835509c613f44e489c70c6218ac20285810bd2110c21d8427039e11140f882f90ec5166e2cd81e90e3e0a044a08267006e24f22cdc71f0502250413380df0b352b9e2468241128f11ec40048a9854e1cd2050c0a10e0e203c38f4857893e251c0e541e38326078a316c693039e22a2050c2490e8a198c1a2877b10ae138c08984730c5a272c41980210d5a02842a148578ef606b438f824909920c84191831b0f0e1cfc4248857112e2a943e6869295cb03dc1ca47c9839e1f22571c27f04d12b8613f826695bf13c439a4add814e16f23a5c2a704cd11662a1824308b11c06380874a95b30d441a987e4952307045484ad7879e189a568c1c1006608ca2cdc1bd038a166a567c35106a60eb4566470186a20d4c48187008f6b0d44045834f06121ed416c806e85ff0bfc2df4acd8fca1dca551c27d13c125fe13e82648fa308f40d282208c171f442b2429f92fe2a8a111cad715a213c4156850b04461dfc27882ad13ee1ddc19083230636254418d8323053e0d441a9828503aa121c108819909720e643b9832d844e232c3b1429f8372121a111c4f1055a088c567829e84471d4c15684f1065a142428c850b08ca0cfc19e82230976065c14d4223959a051c56c88cb06ea297c513877d0ce61bd438785110f2a1e343b581b107b60d741d1849f0c1a)))) (q (q (ReplayFast.packedGroup 6 0x11544574a1581ca2044323807b009612d425b84f309ea0e2416282db0015012e024804a843f133c30f858d0b3213c411e81a50b4e097c0b180c50536082410f807102a9012e025827a8bd717ac2134a0f82da26da4f7c0d501c2183a4f6c471152927560d2823d057605cc2a186ad04b21ef43158a349353294c2d24811820220424b0c23d12c126464c68867012926360f0827a8da3207c13386d104c925ae2768a0e886f104c21b495981be03cc4c148d782162afa45fc13d018514ce00580150a6522be4a385bc91270cac1f0410b897a042a39ac039058d1b4601b86208a67004c311412582da201c09245078556141a21bc1df087d0e7e02f813480d701ac099c17b0269042e099872907f2042c343832d073d0fe62618726873f1b1413c87350e4909e626287208267042c13c81330d3a130c26282830f421e3c0ed889286a7076c13841338a6610dc1a98a71020e0a14465832309ba0bb41cf83f9156e07e40994533850a0d4c21b8513820e0dec252c4df088f111c22582ec886f042c14287eb117d0d4e14287ed11e509e613c83530db507b646b81ec86a7042c34e84c50f1e041c12b886f06a50f062db873e86a7092425282590b2a14cc4c64305855a1cfa13cc27907820c1426288a706a50fbe21b84de86a71e4436983530f150c160858681060a1a7a13cc279078204a21aac4c50d290c161a9869884f30f040858279117e23cc08384df06f61144182813302c6130c12b86d915920fba13cc3c10a260d5408384df04f20dea1aac3c10a26131436987890f1609240d683550da2058c0b6804f142a1ad2289c10b094a1a0434b88f9049209642ca89390bf61a3c28988ae886f275421b8ab692330394489c07b096923ce26184c50f1922fe261869a8b870dd42e143c182160a1c26286950d3223e41e048b39226188231ac4430c6a10f2454c0dd14ad21464d482589097120c43a4159829e054c0ac80a9030d2106156829c906f0dd425d482d8026002c00a8016902b0cac3e3c013002a0b123d7c013002a002c304478785b20b123c1cac504b11dfe05e80f48ef70924298477785b20e2a3b1c2d901de0e2a026c049009a0e723a9c4a10ab91d3e0e782708e8b09144ad4735835a0f02383c76b07561e32359c8eb11e21b022e1c2b50a1600e41c1848305b9049625085c28117022c092469381162a9a323c08b0ea50dee045837a8017022c00540138116004a006c08b0019005604580148b9b022c428453b811614ea25ac08b0c8d025604580948947022c3d744338f8e0962200c0ef07ef0b6c1c543e1811623ec3a7800b130500b6016838a86cf025c2a1410b897a042c1b384c5094a29742e6825b097a1e943de862b155e15921b3c4bd0216131452e878f098613e41f0873f07060bc427888870f3a0cfc1b3850b03620aac37b42fb855a2ab201cc38300720e12065c383070a212c065423188ce16f20a6c0af016a0812085c4c3098a08c41fb83750222129442c8383018a100408587270d8a111c26c814d0a321cac52382fa829b0bc442c8039097a147439f872505ba0cfc1e0859b03620aac370410b8986131411883f710b20314252810b029a1b643cd828509ba146421987a2829b042c08884c3046213141fb885908020bc40628257096a05342528693088e128a0a6c375070614640a64693894a1364191851909471b74219c47305f7096c3ea8564821704442618231098a0fdc42c840105e2042c36c82ed050a200c0248a4c8217130c262823107ee21641ba83830072044420082f1096a0b7418e810b05be0cfc16684a3078206c4349844708661b5425d83b106ba0bec0a086dd09e21b1a349c23109b20c8c28e86c10d8e16de155859a896b08c425a84470dad12d611883230dad10061ba84010e4e1c6c174810c88031004230c6d90ed6110614288ca88030fec26f832305ae1b321fdc447088a1b321fbc6d30f1a29c43904367894612941c1836707090f863d28a5d0e521e3c3d0876d0d261c1c1c143c186ea128c252885907060d9e06282cd10590b5e18d82e905ad05363a2814c869f13b4277887485af200c137843e84bb128c23b89588463097425e823106a61e72118c4c504621ef420042318462016c12e84c50986168429584010b2a14cc1a987790cde09242db423184ba130c11883530f3508c6262834f0f16022c1fd834f0f26097425e84a50e4a0b5c35986af10b2031406e80ef04b616c43de862b0aca1cfc23d82310dd10b5e22284d9088a137c4e282d7088a0f8216bc08b05d222142228441078210fc230804908260b2c00582d706ce0c221f0c08b05d212d44e2804b03be0784137898311e60f841fb809500c60c3a1a7c35304bb131426184bd0946129439a87a50f221e8c1248763069e09743bd85950ede14cc3e182e9088a1e7c46c899108450d3e062834e8ec706b43cf473589861cd43b1879b098613143b1877707f61e5428c84bd094612940d6825d0b2a1f0c21084650ee614123bbc0c509b51d8e3b18a1f0eed1dee252825d0afa27d23bbc3fb098a1e2428c824909b21e2c22281ad0eca016c3684763859a0fec26284a30ec61e2428c84d90f1611140d684230eca22cc4fa476387f607a408882570ec61c8c14881288ee713c439f476387f6044412b87630ee6146445e814d90b2221c01c833f1096) (q (ReplayFast.packedGroup 6 0x17fe1c582cd0f3a21bc418407984fe01e42ff86fd01ca2ca654a86a88bff01e413f86fd00f217fc58dc91f1652041c58d4b298c2618cc3a084e312f6196439689ab0e6d17fe03c85ff020e2b7e363891f0c3e16642c08adf0222051c0f2872d003917fe03c86c700f2247c30f87c10b0217fc0f2885915bf1aa439986590e5a21b439b41e58dc6048e3ad82b510bd01e613f80790d86079409180e501d20364352861115be1c4c48f86150f9e14f256fc16d15be1c24591c3a50ef52b7e278837515be12ea0f2c27f00f2079407b81070e120f6c1d284d50c262c7e0e3839115eb0dbc1c241e584fe01e438286ff0ca20794389891f0c261f2c57a89ab0e112bd640182df04f6073c21784070e19079613f80790d86216438483a509aa187c5758b270f821a9457786de80f301e436786c90c920794062812301ca03a406c86a10bc221b4369837515be1fe436e8af1879e2a7c30a84cc95bf065413d41e580f2192436486cf03ca1a8443688590da52a7629e842d885a1892436c16d07b60e9453985a70c26187431985df07e60d443d6886c83cb01e432486c90d9e2bac36e89ab0da6041c0f249ab87b60e9453986270c26187c30e83cb078a18cc3e085df1482123c2de817305761ece05383f283cb10a40f286c10f6622ee31587f7123d1ece41d86d680f3247c30f86150f8216643e78079018a048c07281eb1436096c12f86ab0c8a1ac412982550356149402a854083d710a448f861f0b3203943e080c504be069432f816d15be096c37582bb0dca193412a8af4824f247c30f859904be184c31987cb0f6612ac257825512f622ec12381eb085e011415f89aa80f3247c30a87cf0c3e16643e08613038e09fc0888b1f01ee041c0808105024e2c8c03c8a1b0d56191435a83db074a0e562a4839080f3012448f861f0b321f042788395074a1eac57886b50ee2199c3a482ab121e21940b68a9d130602540cd807905b200f21cac0f7123e18742ef861f0b32184c31981c715ee2c041ed8af3072a0e441a484a906e20dcc4e7848f0a92295c0b683510b7d2c8e48f861f0b021664088814715d62c8c1d28749003a2c9650a86ee9647051c48f861f0b02166430981c702222c0400e8a151641007611e81a50fb607dc12f825304aa00fc00e4b1f923e18543e7861f0b321f04309863316462c9450d86bf16362c7c35a4a1b82da0aec123853d0f0a1d7433d8a9d0a8606ac50d8a569637247c3098b1b10052c96591891f0c3e1f042c085ff0b322c92593c42915bd2c962148adf0d46193437586e502da1acc54e4b2395d623a650a88e883cb0aa432381e504f523a648f861f0f8216042ff88e9164117fe11e81a5157e17fc0fb4b21923e184c31986f90dde2c7e1ed8b0291d3247c30f85810f8223a40f6c23d034a2afc0f685ff82c617fa474c91f0c2618cc37c837511d22c0a56fc4f1163d079656f81e5096e13d404783e307352c6e16f8b1a963f0aac0c94b1d90920a7258dc48d04f61f2c21840b986e602e41c94af9837207f4127825101292b7647b897491cb038406a88e4920b183c472c2270b612326513878a83b307640fe48c38376070c00b485581c221522b7c5250ade074242ac0d5002d1d3e0dd81c30c1d152e0e387cb071e12b43a7842e86bf089c3b640d394a6051c069870f0e061c2417084cb11ca0e52069c4cf0c26187c30a81c70c661f043e78b0101a619cc3be88550f45034e2678613038e2c0430e85df0c2a1f3c319835f07220e5425884a906e60d2417085170ede123c46488c30b82152c069435f8ee21e4433387650c4e29041e583c5091e16f40b9835e885b18cc4ba440f8e92199c332819b03fa073c0ea842d0c1e103c4824a6194c21c3a529cadd0ed61aec0b684cf14a6187256ec4cf0c2618740e386330bbe2c040b58af307220e54254837106922be428b816d091e169c1f9835115b905ae3b286b502da05ac58d49ad91de1cf42678613038e1cc44d6873690db029c171886d0b792c6e1a889810cce1ad4171852d0ac2145c2478318817702ec1c84b1994aa025258bca7f0d412c5657082a70d8d2c4e152873e962308f43714b0f81d60a9c570450789e2141a586c2ab16112c2e27882ad16130a6c583c27314df08dc5374b059192153c05d4afb899e184c0e38633028e044457d8b0311de28561548a149607138c4ba4afb96021e4457d876e96030afc160874907b60e3a57dc3db15f516462388591157d2bfe11e81a5157e07dc57ec09d0ad1064e0c98ade95f70b842a4838e95f31aec17086ae95ef135430f85990e12199c3b887490d6a288445d8af594ae29aa579c041008a0e52578c6b50dde2bbe0b68abe95db0ab442f4aeb855a028222cc8730c3e1f0405d854f08b1064e13d819305352ba60d68a9c95bf09ec14d823703c92b661e48471157e0c640b4852c959f2b84566c2a70e712b1627183db100b05b44024abf847a0aea55bc27f14fd2abe30a87cf0e821b8c41d873a954f09fc13a4a9b84fe229a54cca7f0e712a5604d873a82d705ac1af4a77817615142a84549899e187c2cc84b106e61ecc12c81ab033a1522535c2470a85295e53e86649443095406487b290ab189c2b280fb9442290205dc85501f602ec3d942e586920b92528c16d149b09142d346658cca0962523c16d0ef528861e283cb115f) (ReplayFast.packedGroup 6 0x2bcc580834502da26040f5434581b203a407282c79582181a117c22f0d69079633987550efa1c3c0f586ba8177023403c838d020e039407480d910060dd416380bb15821cf205dc7f908261c3c35d822f014f187c266408d811a029c13f88a7017503ee07b89de81771b4c1d2827f162a1b7426786150f9e1b1c29e8b16814f023432486c90d9e216436983db14e6184c30f86150c661f043e780a70dba159407d88f4814f023436188590da629cc30e85df0c3e1f0430981c7074a1b1c1ed86490d9e044457586a102da0fcc15d80a70a8a0e142a8836f01750236266808d0c3e18543e087cf03ca09fc1a287410a9214f4354454991820abc557434584fe0d1413386a9056205b455f86e283cb187c2cc87c1011a07940b682bb048e1ccc32c872d0dfa060c2a141e58c2618cc0e3808d02221aa442c86fd03ca1d04271897b0cb21cb44778737074a152420581ed94ee0e420f2c08d0c26216437e861f038e07944778737074a07b2205c24702e6169a046c08d0b7609fc453874b0c3e185430e87c10f9e177c205816d0b220f6c1d287dd157e099c336c2a30df116460a38b20881718543e7861f0f8209fc453874b08160e941338a7f05461afc3518627157e11c41e283cb02e626d2205c27f14fe1ad2046c079011a13340b684551646102a22ac6150f9e115429e871288ab18543e7861f0b321f0450d440b8c3e1644117c5990f8208bc1f087710cce1d240f543e1820e09ec401837508721fe2117c5990f8219cc3aa877d03d5023626681110c26187c30a81c70c661f3c205838d07b60e945798b01045e1a9435881ed011a115435f408d8d460aac278838506ee0de42ff8145011a243c1f083f70c0d17fe15584f1053907b62cc81ec845f102c1c68613038e0e9458083db15e618543e7861f0f8218cc57585ff142a1c4c38286df0aca08bc47a45ff942a0e941ed8599022217fc0f6c1ed0fb603dc50645ff871a0e9458083db15e61be4375845589c61594520854908aa2c141c8440b8816216435a459190b21c22205caeb081504ce45384b5160604ca205c6150f9e187c3e088590ee2199c3a487910aca23d41e283390b222c9214bc40b084507b62c087c103d908be1e283390b2101e603c873900f21e5c11786d5052e03ac38542978cd61d343ba8111123e187c3e085990b0207ac35b8aff10aa191c378422f8e721b54335874d0eea08bc385827f0e961e6427184cd0c3e18543e087cf156e1adc3dd88f506722b6437882a304cd08be335874d0eea044448f861f0c2a1f042cc85810f9e07ac35b8aff0de2022c2ff879881170aa4336856508ca01ec25a84f309ea20b403f815302aa0a5c045822e8bff0aa433684f1122507ae0ad818394ae0954504415b830629ac15d412786a21eb42de407982b61cfc0ad807903d6031407580e5114e1aa439b83a50d8e049c37e41eb82b62c6c0ad807910b207ac1a2826705621b1c354816d0e6e0e94588853083d72b7c37e415b82b6031407580e501d203640f587810eb219dc36d898f0e2107ae0ad80e501d601e40f588a7085a0e9457b89aa885b22ec590439589ea12ea0f5c15b01d6036407480e5018a01e421685ff03d61b3c364864915d107ae0ad80c501d6039407480d900f210b42ff83a509e21354309861f038e1f0458081eb02da049c55f861116561b7a0f5c3a507b6135430981c715e60444352839503d517fe27886d30e121ad4307816d12c22cac377442d89e2041c1ba827711fe260c0ca87f882b701e445388e90f1e0f6c2ff87a502b6099c53f82a30d7a1bdc1e7842d15f711ec280442d89c610b254eca9d0d79056e453815b0f1d291e33c8afa8bff01e447486db0e9617fa474c079114e291c47486d313571b7432486c90d9e26aa474c8a711d2099c53f82a316620e9435a86ef164205b431887c1157d2cc626a86130c3e185430e81c70f821f3c2ef8b0116420f6c5798b3102da1f7455f86f896431e4429e86b491d3229c48f861f0c2a1f042cc87cf11d22bdc1d2870914361ad257bc91f0c26071c5808af707b62bcc590891f0c2a1f3c30f85990f82286c598c6bf0d6226aa474c91f0c3e16042cc88a70222051c47483a50f561d24384806b003a1bbc47f8afb8eb612d2474c91f0c26071c4538b0115f60f6c57988e916431c4c38289aa91d3247c30981c7114e2bec1ed8af31602051c08888e9072b03dc1ca4afb923e184c0e38b011022051c30f85810b320444333870911d200740248b210716191c3c38afa948f01e44538a470d9e1b243248aeb0da62ba643686a0948f01e43a588a7148e0e943b886670e921c2448f861f0f82166457586b502da2ba43c54a4780f21d2c5758b31148e1a92598c74b09aa184c0e388a715ee0f6c5798b010c3a177c598816d130221b2598c74b09aa184c0e388a715ee0f6c5798b010222152445a8390965f0a9c1324b2d9406099a581c4b50c8e017c307407980f21cfc03c827f0e221b6c33b87590f022c0c06280e501d203644c7c6bd0c4205b459687a50a7a18c43e085990576097c12d8247131d2cb638880c512c21bdc2788b2b8556243a581c07910b21e3c5958b030f49008e0118456960709fc0adc71107b61b6c581863710420e2c166879d080e056a595c07904fe1b6c2ffcaeb0d7a05b4105859f104217fa19bc3370401))) (q (ReplayFast.packedGroup 6 0x3840a2822f06cf174c304422f8506174c4724145820a0a0c3c689ef03aa2be446440d3850611641778131105203844f78609058a209c472406b803a284c035879701a61e64271835f0f25034e03587950f2e1c2c3c984cd0c2a208428f8a4f0e721bc4045c4f1081d01ae035801d0506034c3f687a509c61e84451878f07b62a7407286790506022c09a80690b99022e45081050cf20a0c04540d3803a284c035801d028a08bc06983a5085a1e32069c11106ce0f6c21a806d114203dc069443586ce0f6c21a88730c26071c30e85df0c3e16643198283114203dc1c884b10952096c4e780c5026a058c2d3849307e510d63528a0f0e250d9e3c88ad70d690d7e23987ba845f007414188ff114204141178069163108be450810501ca0a0c09a808b82f62c62035c01d14260074141835f028a01ac388870f0e120e9426583670c2501ae00e828306be022c035814511fe08bc3d086bd013613c428f83670bca293c37b840f85561422117c2ef00da0a0c207878d0d7608bc1ed83a502da18742ef83f306ae174c13a830b02021e1a207c91f0c260a0c1b3416b8fea132a0a2c8a3003901ae00e808b050623fc072806b0b99022e00e828311fe0bb4045816b003a0a0c1af82ed0116103c0728af50289103e388870f0e061c243d5840e828b249c166807905da007414181450f421db43c786f7080e296c17083db03620dec5334145924e0b3403c81110f5621cc3098615038e208421a83db071e0d245758144886b1e3437781b11061103e17083db086a132a1afc01d08ae228c3ce879b0ef219bc3a886b910da1e2a0b5c16b0506103c1af87a0881f0f6c3d5850e82d70a0c3c787090eca1e343b886670e921ad43d589f1144221cc11d86130c3e18743e586330b32177c0b585150b9a09d404b80690202103c2a1450f916a294a22bc01d050623fc22b873b14aa13c41568867012a03940354459820203540984457803a0a0c176808b0f161e743cd876907b60e94228c87305c210d61bd8612828b1cfc32c86e308b226b2091cadb0de90076091801d050e236a091c01d07f6048c36a801d050e092426f870b028a11143ca8793091a252439c86f109e22c320a2c1230daa1c2c00e828709be11443c9873909e2115c21a86f10556051221ac24908ee09d41398101039e10d441e85cb0af208242c387d0828b0a1c0a244338956129c2194485854607140de838506f213da091c01d02460fee14388ff01d609a41c5838500760de445c82c886f7071c572854a868b0ddc4ec4123803a1f34091851c82670dbc1c74123803a04cc1a28009003a048c36983db050e137c1fd83a309e2115c350816d0396175c0e3827304ea10d407b8a2b09750d1600e81330d86002436c801d050e1b5c27883670bca293c58686c082670074091834502661c2455583db0dfa10a414384df13820d74091870907461c3422b86a502da072c2ee85fb093e119423b85b70dbd04ce00e8009003a0d1400e845702460a1c26f844502660f6c278824906f612140b682bb0b4215ec376448584920f6c35783a304e609d40e7843501ee20f425d857706de14e21bdc7690d720e8c1bd4457855a115a0a2c27304ea0a7421a8101020a1fa40a24457850e137c22280e5124e0e142cd8377067e0b7422f800a82670a1c47f87710cce1d243c58765035a092409986b502da0aec45b859f00b21ec43328542826713c4072892710220b3409984850ddd0d161a28009050e1c3c386848d155613c41b38601093211dc584845585561b7a1b3c48d14610d16004828716160a1c12483450ce61d543be8ac90d7605b415d852f116e167c062804f0f6204d4511818306ce06121a2c48d068a06b413981cf14da238443c4345891a09243bc866f0ea20d1435c4451850e0ee622884de86f70d740b6850e868b05b415d859f0b461ec42fd818307721272163c6bb044e1aba0f2c2491465048e14388a68117041c1bd401d803a1b543cb808b04fe048c3cc84cd01d609a4335874d0eea187c30a87c10f9e2a6447a86b707a20e141c58ad906f200ec37881bd002d048e0758ace811b040413a408b803a1e5c385808d0f32133436a866b0e9a1dd4088861f0c2a1f042cc85810f9e07ac35b80e50e72022c57f86f0811b00743cb870b099a1b54335874d0eea187c3e0859903d61adc07287390eb62bb203cc0e50245007603c808d0f42007413f80eb04d209d4139810103be188401d838a80e7167c3e78afa803b023436d86770eb21e04388801d0d7a02ec3d280730e7d02ee29e863100f71f042cc81ea80e71c440b6820b0b3e1ec427886770eb21e040c1802306021bda011c5850f62161c11e81a50fb6150c129807308ad0076388873f028e044457587a5003a1bdc07282a900f6291a00ec6770eb21e0405d80030b3e16843d8857b0039000e0d2823d157e05cc2a08583000618c451a4003800616642c6802304bd02ee0d284e313aa167c3d887cf13da0962046c0bb00f21b6404680e901b22b042f040bb811a03ac04680790176133430f84550f82166407280e901b20b1c0f240bb899a02ec046861f0f82166437e87330cb21cb407281eb0d5102ee05d84cc845f29cc3c640bb8176023403c86130c3e18740e387c10b32177c07280e901b207941178ac10c2108be3e0859901ca079411783db074a) (q (ReplayFast.packedGroup 6 0x98c30c8a4300fe03b22f2c5cd0b4117764cd89988baf168c2fd85a10af6167c41082490352152c23b848912d917362ab857b12ad017e124867d0f0a1d7433d872b050e09cc13a81cf03c2077c3cf8105020220f429d8629012a15e42bd805f0f62168409a81eb01c21afa15ec2bd0586107a0a8c4a302a1044e15e81130ea108be4bd87fd130d03b611784f30025036e35380db01da23722adc55b0231050636186d9091a1b7436786c90c92050436b87c5100215940da81a3049a16c631885990a5116461248569057516161248a35034a2a3c318421b847a069412f8273043616522c1c87911c220f20f2c1e50d3115462e988b2805f07840ef853b039200bc09a454b848a1f4a2a4c1c5037a18822a2c83b08fe06a42f5453985be227a289c0bf0541143e0d48477127513ae36382a50d41083647f85cd00d2060409a41f1835226f44c981f10442083401f89b2894b0dfc3a082b10dc50dfe153866c82b305bc2a040c3827a056452180c300fe12dc1bf822e89371cac13e86dc88b31bdc22c86bc89271c9451c85fc88c30df4084839a88b3191c49644358e46002600484f1054e28a421a829a88af102c391443584a202fc140894111fe00dc0c7898280ef09f4133401b803601da216c27d0e9602fc36844198a1213c419d440b84fa211a1f8c23d0ebd0f360dd81c30c4509461408266845716b4169418586c626fc28a849b0a15051627880a90c8e23f4420813f112502a6241850a803f027c00f852881430cd40a2401d803a0612044c8c304d9020640b8016809312041558215112a08ac1288080803b000c00e88c70112147200ec089003a028439487a70091028600e80890e561ca442d86a70f7214f2024c6550e2e1c7439587290e42138c31384cf07960f14309861f0c2a18cc3e087cf139e22bc2b240478512011c024408980060074050828f065a12941b680a9051e01b42258827061e0b54044436d894a0dd446587e51006058452483e28143007439480a1079a1c8453987150c3e0ab415586a70dc205b41b643cd90b61a9c0b6871505561b841e3c0a706db1f0445541f988be2542050c01d0141079e15d824d016b15042a18a0b0cc90286050871481130db404480b503ce05320bac47706ba1f9a071c0650261035e1278a8c81771bec38a8289054e207c3a58a6901ae186203cc1bb03861862039c6ad03420962001c01d00061c8a011c4150ff1000e00e86c5004601e400e800301761cac37d86a701d60a340b683cf0e2a099c15186e1047a01cc15d40bb800601e400e86fb01c61c52001c023003a000c32a87170e3a1cac05d86a68007008c00e87150e56138c0fc86e10006167c3e7817483f3195c072838503db191c15484b706ee0de4164829b0802085400540038e3a1c5c32a86e100062752011c01d0d8a01e400e802300121bec07581f881a70aac2788377053608542858483112d008e0f6801d0e420f6c38a80d30d4e05b4105859f0b4616942fd85df04921ec40b6871509e21c7438b86550306150c01183630dc20fc415583c7079a142c2df8465135d034e2788657124e034c156850b08be0fb619f848683db07b41d1c0eb10b107b600e86fb003a07b210fc4130ff107b642d86a702da1c940d6824909d614ba03cc01d00f207b410f87290e561c8437d87a709c60f6c07584cf100a185435387cf0e2a0a94135872510761b840de81c50fbe186210fc079003a1bec00e871509e20a9c42f41ed80f200741ba84190df501e600e83a300f21b1408887290caa1c741f687210f4e102c1b783db14e607b43094079803a1b141d1801d0e52195438b871d0e421e9c539861f00f61c5435382ad00f2087c37043ed8caa1c5c38e872b0176276c35343a3803a1b1400e885b0e52195438b871d0d4e01ec0534233831e1862118c35711d908be09e8a65002507ee23b8a4f1279038e071828d145907e6146874a83db071c0f64035806a0b720c2c01d0e45051619c8426816302942b440a98e421c9c113871a8147028c3d9406186fa22fa00ec01d00c201ae141804700d60122023c065008e03ac13481bb13920e12024c0eb026209a45348049037628f4327406b81ae04040984061803a01ac14180b1003a01ac53880a9045e0a0c3c9879511fe1f34465851d144e1ce453a80d300c2156400b406181d2288c03040d3855613c448c40a9803a0a0c03580a90163137c0fc82728153034c00e828300d623fc0fd87cd1196228c52f851d028a040408280a907461dac513806107da16c2054c2831196297c3c688c9085a0186246840701d2070409a8185016202a4030803d039e0b3443c85f11042107c2328233001107ee069801d050601ac47f88cb1146297c0a280f702020414118843506ce089c0fd8a270b62073c57c44358506232c52f81450202041411883db01ee07a4074813502c6061421a846103962c7c2eb443583f6289c0e780608463297c14186b50ee2199c3a4878d0eca2324118842d8c1e0fb60ea8af884630d74246840702da03a40e08135030a025c0548061007a073c16688790be217dc41085df083e0fd41f68230828b0a0c098882901b203a40a2422f8506144a069c01d01a601a400e817b850623fc450810516310516482860881a70074141806b11960074035828311fe228c069810508b2295404a817b026a) (ReplayFast.packedGroup 6 0x776017818305ea077419687250216007414785d3041a03a4249432d805e060c17a81dd065a0eec3938183065a042c00e828f0ba6083406c80e90c110eee08583ba83ff0194074813483bb00bc0c182f5021600742be81dd0f361c94085801d050e19c413a8273020a04040ef81e10b0a17f20eec67108521c9414383b9091a1cfc38086f3114e09d41398105020229bc17b88810bfa06540ee84bb0a76025427a836903fd15f601781830afa0bd42c586d90fea192c085801d050e09d413981050202077c0f085850bc1162e11f82f48b0b14ec04a839f81d20e7a2bec02f03060bd41f7c10b0fb90bde25c84b703da172a17ac70d05ee007417a87130a321f3437d42f78986235c38783ef0df50bd617a81e9040e1ee217ac6fb050e137c5558ab10e1e27041f788d70e1211cc27187050dfe194451784fd1066122c28a862506b20d840e385bd06e209d407b839705ea0e4211fc1ad1095060e01781830d0208fc34f82f70d0d151615586888a1b0dd442c89fb088e043217bc44114e20a1409486950d1d08fe34c81830d0e0bdc34041838d0a161434f86870d3207a447c850d0d1213c412481830d2e1a443458641047e1a3c22285450cfe0ab42858239136229e4146838b070a0b644e4454582da01ec15d852f0bda167c06287b1071609641668a04847f1a2427882490d2e0d7411f867f055a142c232849f0c1a180c2cc85f4847f1a5c1ae82490d221a2c320816d00f60aec3068627093e08fc341450d8d361a640f488f904922b5449d86830d1208fe23285b68307146428683e70d221a2c320869903061a6c3ed88bd00b217b4306868909e20bec15580cb0cfe1a0c25c854503f707ec2be81ea83071a640f488f90a1a1a443458641080e20ac25b850508ca245c2f686890b32163417d82ab0cfe1a0c0c1823f0a85161642a868480370924271847b034a271c2c2858b06b2006a42ac1e90d3223e4425c4e3139611cc25788d10ac916d62da8564908f0aa447e8a8b0a650a3606e80ef0c4500be017828d0d3a09fc39448418562152413548318d26142a2a2c5a30bf616842bd82490352189c2a581ef0d1e12240e789328a1b142428684b702ca0fee19f8382851b0a041468686805f00bc39483fb005e15143fa8831003a0fe419686c4906303ac094867d0dba28fc1c247f58e4a1b14103832d0e4d151601785450465189e23b81a90b3e16842d188210af617ec21381f705f2127a119c2330e5515161fd802f0c4e03ac2a2448584ce121413447a7806204d22a2c4e30e2a1c94393847304ce092449c84fd10660a8c38d86310dc216042a282f90ebd189e017824915621c921fdc02f0d0d0d560788860805f00bc1aa83fb00d61b6a1fdc3fb06ab00bc34e868111961a3c1aa869f0c4e29c434ac69706da1a6c113869486ab1a0434c82f7840e29c434d42078986081a017c02f05ee0d543d280eb16590d561fd82f7805e1a74004869e83cb03cc06f8622805f0bdc27c81e9005e000c28e84dd0fe900be17b81e511fe13e40f480eb04ce09a41aa879b090a00bc139435581d609a40cd84e308e613f431585e9142e109a17bc1e50d3a1a6c124868b0c82138c27c89390d1e1a6451788e30f4e122c1ac83610c4a18ac0e385e9106209a41c2819b06de0dd420e869506aa0bdc17988f7071d20c607980df1502188a0f2c1e501d62b9c39f848d049228bc3ce86f3054609423f3c7e703ed10be0228043085d20b60ed827a885b0ab454584f113ca08ec12286f70c8e10b447d862110962b423e2c5190f89209e0b387ef13460aea1a9c27d06a5206e09e8608902309f440d826504ce207c47f8109006e260a0cbc463032e105a193c4f1054e0a6c514827d10220994133881f11fe00dc05f8326903709f413a4811881609f44f182708bbb06fc46e40998e7e026451442338e2a28a427882a7165e1d2c14d8037017e08ca2b8c9970bba15c44ce480593ba187a400c00b002a260a3fec54911b9018608480608feb2a6c4b74049912a00cc02445d9855a0aac35140db81b61a9a2c1c2a71569143e120850e89670ec4259403f88e62a5a00dc03f00350fbe14383ee824f260409344a392b61762216c2a909450c7e0858582841b0a0c10640b1868e02c204cc2a70859012618f80488037026400d440982162882161c2c308111fa62638a10828b0ab40a2400f801e2be2332c2b501510b9602282e48c5f131c31740ed855203b21a0c4f1108108de08584cc806b0d0401a41e3846e078a22ac2a708a904de12a825a804b13c43e082bb0492091436486c1004a0aac09b829c8acf05a415d40258b32159c332825b0292009435643e984a60fa2251c6470cf20a6c4f2820f0c42128c03e81548fcf00fc57e4639903618e23eec48d145e092410347db8a321a6c45e868e8fa729c43b547d195aa103c37047c588aa10623dcc685065a1c3a1f4c6ad0a5226741f443bb83d2081e246847309c615941038ab1139a189412683470f962474021818b07751ece2b881d08f571e8c490872a8f4f157434f46ed85f6022c336c6a10d821acc327c2451549189e140812883f708f40d281ef0086261c0ad857103f517de15586e88be32ab438a4591856a143202cc2490f82160403d859100b2236206dc6e1055e2a2c06d45eb838a237206dc6a7054a1b8432380db038a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc39f872b050a29c43d18ad50df20ee435f80cd04be163c13987cb050f073c2e7421381f6006c3cf876f035a00bc143879106ea084a143c02f00b606b433e83ab10e21afc17b8286877319f417a432d81de055217bc2f50e7d0a1e0d686f9047a1d7c2bc87b11042097c12c80c5095e287200dc02f01f6095c088801b06ea0134143872505ee1b5c538879b05da200c24681090e02216450f80390de603d416286470e7d0bde07d801b050e00bc39287790ea219bc1ba804d09c6042c12b81110e7e0bdc47882f50d7201ec318863f0aca13fc1e4833910b200e407a80b708c229f41ea854d0b7d0bde3b4805b0ef21d44337824905ed0a1e07d802f050e1c6c32a87170e3a138c239831f065a15940da81a30b610a1e07d823f050d0dc641d82430c622a142a14367834606d40d88370803703ec00d83670e4a1b5c142878b0ed200bc538879b091a1c0439f86f3075619c417a82750d7203dc0b380cd0fd2154c08c436781f60d9c38d831f0362138c38a871d0e2e195432b86e105ea1a9c239832d0aca1f5405a4367803603ec143c28706ce0c7a1b8c7b10f9e096c2b287b7079209540db4367834606d401784e3021611cc10385650c4a18c431586330b3217a44bd82bd065a14a43398a710c910cb6126836111c50c7e239819f8aca2af43c1401b81f6067c00d878a860f0f6c259401b8ed200bc1d5802f00b619c43bc87510cde07a439f801b03561acc17a86b902ce033408f87e302b7155c35685a102b5006e02d86710ef221c435c82f500361bca17bc8b703ee26742bc87b10c750bd60f682f483eb26244a78af2833f08fc07dc02f03ea067c389872b06ea0a044af86bf01f61b741c280f301be174c31440fb85021dbc3cf81e900b603ec1dc427794f61be207dc24902ce0a0433e88b70fde066c0d485a11282270c2ab837f018a03cc06f811701f613da0fac19f0e56067c38981f50dba1e443b7879f14e21e8c170848d10461f2c300854b0df227a439f41f5833e07d43954217847a22da0fac19f0ede00bc3c883ab0e260a0402d82490b9a16843f782170d7d067e0178111033e1c3433882f706ea07d436b828b09be111c4bc85d3051d07d617b802f0e4a1da402d83750502257c35c81670fde09242d088b70aae15ec0cd81f51386073c06289ff04ed0bde17b86d70e4a0a2c3f5879b0ce227e418389e9090a03cc06f84f6860f1ed437942f78ed200bc02d878b07560bdc35c82170e490bde3928281049217943f742f58c8e08c2147c0390be5036e35380db118109be239824906ba215a118c385070600e406e82c4833f08c40cf82070d8a1bec14587eb0e4d08c60cf826f04620a1e36682070fa509be103826f14e21b0c140837511aa09cc08481df00721782137c3750db20bb43878285100604241c280f306cd08c60cf802f040e09bc53886c30c9619243698281098a0eac1188a810d82121407980df0bc109be38386d90e1e23cc33986750f1a0a142e982310dea121407980df0c1108c623985650c5617a415e8625038e138c122870111c614541ac836111aa241c0fdc0f704dd067e183819f0ed61c0c38d8281005e2a0433081e104621aba0cfc02f033e07ea137c371072107ee0f080310df61a9c0cd81a912ba1b820cfc30703f600bc02d826f0062067c382865103d2138c5558473106615941b0863112ee2b1a137c28104de066c4e180f301be03c4139860703be1aea137c031005d08c6078838513860e2c1bc893e842f0a0458988c083f700bc0f0c4730c161fba0eec3751495060e1d883ab0f11055e23e85bc806311cc2da89f4805f00c4006802f030621bc36d879d02ae1ca20c1c031001a00bc388879d03621bdc0c183c1090612041a288748307003401780310f3a21bc36d869d0f4a081c3d08a130e5100c600680310e51055e006869d00da00bc388810b003a1f84096862103aa0a0c0ab800f0dee2b5438f87a082af05e4512405985c6145a018c031001a07ec34e403183ba1cfc017800d0e2200c436d810b0d3a00741f387810cee1d6412481830f3a1f8409686210cf217b402c821f15820adc1bb838b059a0b54213887508ee085c17b86f6825b03a43bb40598c3e18342fc85ed0f3a1e840ab844f080e208c24e8231084500c60ee802f001a1c443ce876d0db6042c34e801d07ce1e0433b87590e7e114c02c876d051e0a1c1f082eb0fc219e421b862101d21f5c1c5843f00620784137853b02590a1e3b687a105da0a1c52c428f8fc219e4453878f050e1e8438f827301d207841c5853b0f4d0a1e2fc863c841b081c3d041ff848e159a0eec00d03ba1a7439481fb805e1c44085801d0fc208340748a750c4100ee01d82c483bb003401786db0f4a1c44425879c83071f042c0807b0fce0aea02fc51508550036006802f03060bd4085801d03ba1e7c28c87cd0e4900360ee802f03060bd4085801d00be0a3c094872b0216007414788ff02521cfc52a8a750a7600340ff862880bf00bc0c182f503ba0a1c02f86c50216007439f82490e3a1c5c32a87270e56146427882fb117a1424353871b055601ec37085ed0c1a189c0fd405f821600743e685190dba017c3d14287805e060c17a81dd050e042c00e86c515aa06b4124893b0e561b8439f84650a32141a143c10b003a1f3414385190dba092424689b9063d) (q (ReplayFast.packedGroup 6 0xc439f4055819a2582018c4f1022200c402a805f06ea032c1b682850e4a1bec4bc872305da087c07d86a70e3605c432a87170e3a0ec402b81b50346022c4a385430a4e02dc39a408b819a167c2d087b10aae267c05a405787620334397825f00ae165c2ca85df0f86072c1fa89731261018612281b11549017e018805509e2044402f80610ed21c6c1428a7104ea1dac0ae8ad50bee0a72030c03100aa017c27884f90222018415689e513ee021c0c187250e3a1c5c32a87210e46088c0b883db0c32072c00c85e30f8216644a383e910a10186018805500be0514094806080a70f6c066872f04be014c2cb85951132177c3e1811906a215841f980f905860be4211406192a6060c2788111011601840918150825313c40948509050a0aac39086a70dc20eac0b38060828b00c402a805f0a32022c4a98183022201840a281518e4a1c7438b86550e421c8c1ed8150828b14642788123850a29c413a815d053a0aac09186f080c3091415d87a90b42155c030408b8d6a1a9c35b8a71058d01860668aa5023e04640d881a100ae1d443bc89d30f15017e37d82850fda2984094870a80ab13e41458009046500c6088803100aa017c36687030ed206b407d808a80bf0444018805501f60dd402f8061028903ee1ba804d09e2170c07d414589e20dd4065814509e20dd406586c50d820774155890f0ff20bb421c809104f50516124805b12a60aec45b85a1035a197c2ab8793019a2332030c375009a13c410e806101f70ab4118850b143e1fe420a83ec80c30dd44758245154a1a8435c86450d561ac402d89f5089e15e41c2899d0f6203143ff405f89e21bec36187050ca2017c02d86df08aa1fe4487814511f6105c3528aab08521fbc2d085570af615c43e283ba80ab002451480550fe614640af83750735015600482a70be100c6088803100aa018436687030ed21c6c0d6808701171abc1248aa480c3235c278811100c2022c15689f7010e1c8c36283070e41022e04583b102e203ec1ed81f509661b5c36786c90d4205460e585e30f82166408bc947016903ee36980fb0d69022e08b83ab011603ec0a84087828a021a045c6d50d82146404540fb80b603ea0a8c4f10d461adc06980cb8a32032a07dc871035a19bc3a8877901f5045e37787890556146420c406189e2044437d86c30dbe115402d8145053a1a94555815d0fde1f2413d4055806213c402a87250d8a1c6c39086fb0362016c1d5844f10e205c43538723055a27da02ac21d0062044402a86cd0e0608f44788087154a1aba02fc05f02e2045a02ac111043a00c446b80550756021c030817107b607d408b88eb02a21b5c36786c90d420334552887104be090c02985970b2a22642ef87c302320d441f98561024e03e416182f908de10920a8c05b042d045e361870d00b6113a030c111043a00c4043805f00c21e4c36a805b12a6113a043c4f1055a0d04285829b02ba117c4f1827a80c313c428c82fb0a0a032c1bb80610d721a8402d844f02c60ffc20183e5067a021c1b5406191d6193a02fc6c30e1a1c2c02d8519089e0bec0b386a480ab08743c586d30e12251402d823d154a113c35a817105f614643c4403180120a9c362871b0e4217c41d58519086a05c41ed82491352256a00dc01b0e521cfc02a802f00361db40188797076205c43ce87a50f0219dc3ac811100be045c388837106ea1bdc0a886bd0c8e0aa4107807f115201840a981550c4204ec0c380ab038228ea0a8c9b707820f5407b83a1105a0bb208bc27d0aa2070c079826880bf0154017801b0eda00c43cb83b10f4a1e743c086770eb21e3c562805f0d7a1c441b886f701fb045c107405580361ca400d87a50f3a00c43cb86db0eda05441c6802f0db61e0433b875900b60ec40b880550b3e16843e785570af62a0c123899680ab016c1d8817100aa150c541854f0c6214dc46680fd0239054600d802f0f4a1e7401887970eda0ec40b8878f07b609ba08bc64700fe1004230403180621cfa08ac7fb0da100c600d872900361e74018815106f61c443d2876d0f0219dc3ac802f06e21bdc14c87a1105a239c07b81090c42045435e8401041d045600c802f0eb219dc3c081e902ce033418f81a306ce155408b80570a521ef423981148533006c3d2879d00620dec1f7871082a3006c1bd87110f4a05443b6420f855223f4545887482a300bc3ac86770f0207a43c783ab0cf204441b886f707de1e8441680f702ba11f435e82a911fa2a2c14c8875041e01fc0a8447d82ce033408c85550f620d9c12f44618c4203745214371907606c431883710f82166415d863b13390dee13e801b0f4a1db402f878f0aa22974079838480bf24843d08407098609f401783ab05c2278437b883b0c4a1f2c02f837a88b31ec40ad444f8352085a1f0c6bd07c223f437b403180361b6c00d876d0f4a1e74018871110de212a1f0c6f70d7a11641f04031805e078401886bd0336111e15285b287c30aa4545887511ba01fc5218548878303342ad853c87771c0c1d8870a8307060c3b38183074e1d92109c2f70dc106ae1e483d10ead056e31d8a7d018e1ffa07dc167019a21c43f1811f0356056a00dc01b01f61e7c10986dd077606c437c81b50cf61d743c2867d005e0bdc39586bf14e20a1406687a304e6073c2e785f90f8216641f4825a8777) (ReplayFast.packedGroup 6 0xe9c1ed8249091a1fbc17385a30b4a17ec2ef8971024d036e016800100361c5444e80af8536065c3fc4085805a000400d807593ee01be25b84ed09de017601c838305aa2052016c02d00ea1c4c03786dc80a31b8432380ed0c3100b600d8051005e044402e8375009a1114174883f005a25e421b81090f0d0176017807502660504085805c80eb006c028802f022201d422282e9128625e203ac14500a20dd44af800105021fec140800111aa09cc39f8a6f1119017e247812680a3017c36e80510e2601be3cf82490cf61d743c2801b05e200bc0d68aa50e7e1afc1dc86f908ee2b543d184450bae14ac15d8159010a06842e285ed0c1a128c213832f093d017e017805111ae04cc02e86cf0c921b2436b81830d42192c36486490d9e00bc1b882f70d8101760178113047e072c33786710b5218c42b28a3508f21bcc0a882f70d7100b61868309015e00b403740558972104c147405180a200bc088801b00020024362872b0e7e006c222802f0002092439281e108e615fc51780db0c6218ac24481a90b0217a44b64051805e044400d8001028a00264a0828104a224e4139894b011e255446a4001803600bc088812300020024225832311be13642818859143e0dd44bc82d905d21cfc15680f5002202fc25d841708c60a82004c123000204a4004873f06ea00bc00d82ab055a1fe418d805103ba19b2028c70d08aa1c3c3a289eb0fe1002609481a68003048c02f801b05e200bc00481e900a209e409486fb0e4605c439083a707b61cfc0fa87250e3a0aac15686e10d4e06c40668871154a097c04f859700ba150429a85df000201d42af87ad02720522028c01b08820026091800902521bec0d386c5005e1cfc0b882ab055a1b8402a86a68013048c0178009034e01440f8815f0dae1cfc15582ad0d820184350415f805e079c39f817105560ab435981c3074e0924552815f0bb107c6028801b024611140f386d70db22b5439f82ab0d81079e017873f03bb0aac15681dc83871bbc02a86b480a3006c00481a7005e05c409182f10d861c2438687050dfe0e9c1ed873f055a115435281a9047a0aec2cf85a10b46169441085570bf6177c02887ad06a211dc4b88523084d069e091805f005e1b543c9870b035a2aa4552873f055a1ada094c12902450026004812282bf0f6c4b08abf018a16742cf87b104b212ac25887d712c5049622282d68247006c01781250896048c19181c30e55049602f851d003600bc45e812502be1e7c36e87a3049206b42878aa50df21cfc15486be824b017c28e801b117a1cfc0928147054a014c389870d0d862aac0d48aca824b1474092880f028b0fe4392872b0fba1c9a092c70b0e261c34555870f0d4a04943ee405f8036069c28c88bd028a079c220873f0a32095c02f41e78036069c28c88bd005e051439f82ab055a1bb40eec6b304922a942ec86b915aa1aea0d3c1dd034e006c220872a83bb006c0d38441005e05140e1c1c30e7d072e271897b0ef203ec31b41c38e4a1c7432a871703060dc435382a90dc1069e00d802f028a0bc40af87850eba19ec3cf86dd035a0924552873f0d7e0aa437c84770a1e1e8c22285d70a56150429685c9034217b430689fd093e0cbc25141a1835a16642c0881304b2069c129852482bf00bc39f815f0d9e192436486d703061a8415483710d81060e271855d0c6216643e0816703cd057e089823f0cde1de42d486310aca28d423c86f302a20aa435c415192121fbc1e4859f08b216fa0a2c01b0246146445e81510e1e1c342468145005e1cfc15582ad08aa1a942a589eb104d05460948123824604ce389801b0266051622086fa8267138c386855d0c5617a431885810b1a1f0423986510e0a194c01786c315561fbc2958ab10d4a264c17b897703e21b7a091c73f00360a9409180310d721afc1228ab10d4e1aec222894282470a8c017801b02ce048c1bf86f303c21b0422086e08247006c12282bb0b3e1f3c091828b088208cc41d87248247006c12282bb0b4617ec2cf87cf104228d43cf86dd08ee06a4227849f0a96109c0278357091a0b3456187a281f71f3c2ae405380621a9415486de80630a9415186a280371cfc00d8053006213c41ba850b01970e0c19f888680631cfc01880cb0e2200bc00d82ad0d7a0aac37b80610f39032e01880cb0036014c1c68a5d0706221c19f87730a15032e094801a80a71cfc017801b00621db43c7879d02461c44065879702e2014c27880fb02221ca414e815d105a089c3d0405387561e0433b82ab055a1bdc35e81b100a5032e39f80310e5200c43b6879d00361e3c07d81230e2204cc278850b08ca00bc3c086770eb2044414e815d105a1e8431e80cb0bf210b41268599016a1af2099c01b005e00c415582ad0dee018435e4129854e1cfa091c1230e7d045613e81148247006c07d8031054e045413e872881f71cfc00d803112de1e743b686db005e016c3c783ab0f0219dc3ac84f101f61c4443788710d7a0ab42858465049227d42bb85790af6071c4108605084e264c24f82d105e60d844e989d681f7006c27880310f3a1db436d82eb0f1e0a9c285823908a6119412480cb0e521e8433c84370876256425c80f984d60e243468928819718f424685ee8117146426e82850a19017e27886fb0e4a1f443934057838e04ca018c01b005e))) (q (ReplayFast.packedGroup 6 0x5961c082d502ca12ea0d0c85907161b9c16681e70d32213434181a908ee109a042c011003612f42668615104204e434384c9010a21641c586e705b207c45408295056609ac0cd81a0810b1a0400d84c9018a0a340788685052a086c34480498c8e1a0a008c01b0272190c02486e706ea004404286888023006c02486e706ea00e4343885903b607d4008892101e907d631180bd04f5012600d84bd099a1854410861f0b3204e434c81f503ce07c406281e50d0a096c12f8689095e066c0d886830b6e01242328483083e14cc0ffc2cd110507d62248699003612f4266861b0bf62914244868911ce152c34141398d3e04e434284e3003612f4348868b0c8213343dd861f0c2a16643e788f5067207d433f807b07921a643e785210f6e06d40d182ff06cd07d634f81390d1218543e7861f0b321a1432182f50d06106c34c4139803612f40fa867f01e204e437384cd03ce185434c885d0f9e20ec34141f9924a18aa0fac01b097a1a1c49086810d221a2c32084cd0c2a1f3c34c87b702a107c614681e7870a0e2c1ba837905b21d1a07dc4bd09c6133c07d869883c713c434441e1897a133c30a87cf146907762788300816302c424f41cb84fa1a1a000c4c90001070e0b682ba83431a64166827d084610140d081bd0c460de40d3c7f90d1106860e4818f0b061a2207dc0fb0c29067623b816b0b1208820c9c3b509a10616239810b08661eea0c1c31d0652121a0b5c5e90fee097426640c381ba030a0afc3b5039905660ea800e82a70ecc56b4151897a133430a87cf0c3e1f0427181ff0792055c3dd414988fe223a0a2c181003905061d484bf02d618ba09cc37512bd01ce03981af0c7503fe15f82c10725030e15480c2807b0aa403e803d01fe08541144133894e08b2039c6ad00e504a619883d280e7096c0638072824f06d45004125853a20440ae832682471cf433a84b50de904560df897e82270a5413a40fd865603f2084c16f049a169a07ec013100103b63b887490cce16f206dc15300fe2c72057ca4300fe03b204cc6470c11022e309863312f501ce0398526810f0ea426540758e1e0ba43844071803612f4266861f0f82166442280b480c3138c1af404d835a0a5a017c68915361cda012c9230c25006e00087290002009435e801b00122bac39f401b8002009435e867900360bdc37b401b8012006c000804d004a1e7435e80610e2201c42858465005e19e4088824503622b543d0873f10ce01d40b1808506f20ddc1ba810f07ca26441b483fc810b087c1184075857614bc2cf80c50f6220841c58259059a12bc2124071860a0022030c01b0002002402680250d7a1e7415980f112be16cc285838b0fae0de40cd8465059a0b5416c88410c42109c24386f7031a17a422d86050fe21e8455d89b0804b006c0008009009a00bc0a3879d0222009438880610dee1cfc15585b70902120c43a8377103a00e407a80bf0539009600080250f39013625b887f069d00b627882a70a1500960048001005e009450180990e7e1bdc36d84f1048a11dc0d487ef0536167c104858704410026000802f0eb219dc3c0879d0f4a002438883710dee1cfc07e8001005e1d6433b878103061af2004c0010e5200043ce873f0002002437b87a5005e0a8c1f0811503c21b6a012c01b00021cfc15188fb004a243c25b84f507060b5443a40258cf20a3c25b837912b21ff2004c0010e5200043d2883b0c621f04271802f0e7e002436d89210419002611e8a93057601c40b181670d7a03c41528154800300bc00d81110012009446f8441010a022c4bc82df05d21bec1ba804d00021c94393872315aa208c37085f90f82166439f84f10e2e195438e890f022e08c43534025804a1c94012801b010a000403a87230e2e195438e800911be1bec39084f9005e1c5444e802d0d4e279411187630c3100b61ed83a702e2048c12680b5005a165c24585df024d0216012872b004a1c94004801b11be009437d87170caa1c7401781830d4e1c5c32a871d0cae00bc1b88212805b0f6c05a858f0b2e18cc2ef89cf09d2049a012c01b08820026017801b00120094088897905d20dd406d40258012006c012812512710096016800906ea000439f84f1015d002600d802f022200240128291127200b400480250d8a000438a87250df61c9c0d6859b0492119449d402582261b5c00481130d86021436a86d307b600bc1d38171005a006c08484290d92192436788d700020bc4088873f09e2021c14d86a104120334091824d0a860b9401285d10bc60f5c1c7835107e6049c25484ad120e125429f4123819a05c44ad859f0b42168c2d287b10aae17ec2ef80b5030a047a089c02f010a002401681110e7e021c091800109e20a740ae827b039e254c1248129074e044c3a887790e1a1ae40668aa50fde1ea40ce85a10aae0a7a089c8d7074e0f6c0fa824912b6235c2ce85a1038e15ec580883d02261a92094c7090f161ad40d680cd0a5d048e554870b0d6e2a940d68792821300b4000802f02221cfc278829d02ba064a004c01b000200bc08880090d8a0424016800100361c5444e86570536078c02a859b047224ca089c3db0b4616942fd85df12e21eb44804109805e044400d800100120214016810901e220741c5875b05aa142c0fc87148213254c39284350e42195438b87270d4e) (q (ReplayFast.packedGroup 6 0x1b2c3a182bb0b42168c3fb85fb099a152c25f87230912076c13c42138f320ba438582b304261c8a073c953119d0206174870b01ce02020cac19504e50bb611384ba85d70ab428542e980021e6417486b715d61ce2174c7390f2e147c17441238216048c26642e989e2051c085840f0de20914266861f0f820ba200ec01d0d2d0ba615d801d12a61a5a15bc7cb091a0b8421882b685cf0a0c14e42dd8f820aec0d281f885af041402041f1838e1f2c4dd404b809607c201dc04b007508c6025823080ab012c02a428f80960a3a0f6c04b03d90b460258a3e8597012c4ac42c9809628f2163c04b0be5050e0258142858b012c16242c380960b2a160c04b06490afe025882e812b012c164404180960252002c041000901c63db80c7083621ac27f850104b201c427381a3150d0ade24689030fd1068602581a0840712f400d4125885204920cbc429032d002e101800a80ab015400542a1905a002a14fc35300150a763f6800a843f087c0054299931a002a14bc9df00150a564b5800a852310dc005428b8c6a002a142c8e700150a0643e800a84f32444005426f94e2002a136c2b7001509464e2800a848f26c4005422d907e002a0ebc1d70015077e0ef800a84530ba400542278826002a0edc1db0015088e224800a842f110c0054157887a002a08bc43f0015033e2148416817f104400540b188520bba04cc429089901c606789e68097012c32b400b8e7a006c08b87a301321bd4288800b017e01c40a381570e1e0444339847b0216133430f861b0f8217ec05882ba8133002c3ca80bf00e205f41548099045901c603886ba833f06c423f819e82a703a41fb41238c3e18542cc8821006502fe05f87a3022f055c3cd80710d76045c30a88210c3e166438780330dea054c39e407182ae1c3c3be87550ce601c43cd40bf82ae1c3c34d800b0f2a045c30f86150b321f3c10b80c5019a1aec3cd855d0836138437a873d024605fc05f421782ae045c30a87cf0e1e187c2cc825b095615743cd41538b6e120c24087af055613e4123813e822f055c3878001046e1e82070c3a5101900ce3ec81b108ee2452005c01b001600cc1d284da81ab11cc26686151042107c25387ba806700cc07080d50f4500ce0ab870f0f36179c0ab870f0f36068c0da810b0996186c2fd861f0b321df43aa867310ee00cc294869a81c3055c387810b099618543e7857f0f35035606a86bb0f3613241f3846508ee08a437a40d582ae1c3c085800b0f3621643c683a50996187c2cc87c10efa1d543398116817f0aa4116409981aa038404c400b8e7a00cc34d800b0dea055c38780010f4200de1d9810b02e22932019c3e702ae085c387400b806602fc0ab824701ea1aec062870f006e1e840a987a3055613c4005415382ae1c3c0858af0806f091c35d81570e1e042c01980bf01ea00dc3d183cf0c1203143cd81570e1e11cc28086310b32097c5648226806f08741558223083100ce12386bb01d200dc019869b02a61e8c2db889509061ebc1bb803882a7055c3878491003502fe12386bb01b21a6c05f87a302a6006a05fc0bf0bfd091e07780dd013108b6323814f047e206a00fc25b04a6097c0858171023e007c2d3415782ae1c9a114c51f0b2105a6079826c824b2c3c278829b024a2c1a0abc15706f2037c1c2415780021e8425e816901e618240ab827d03761e6c266873d165e08b43d1415780021e840b480eb0d3603c435d80f30c12095c36c8167097a055c3d184cd0c3e1f0455f873d0dea115455c41bd90322afa0b4c0010f4212f4114869b04fe09a403581bd0db21bd43cd84cd0c2a05a412387a2845300043d082290f4621643c683ad04de187c30a87c11042094435d82b304d6066c3cd873d005a0e2c232856a84df000443987a084a3059c39e82a704d601dc0de86d9157e1bd2114c00104521e82123c74b0e7906f60e281bd0c1108fe03e832c8467184c26a422d8c2a1f3c41d872715461bd2114c3210f35002e285800b0ed604b43f0860908ca042c266861f0c2a16644108229074a1e341ba8a1f070a1e6c16680c5083e12bc12d422988ca08a440e86930dea196c3cd422981ca1aec0b6877b044f1b6453a8726801711941ae83af03a61bd42408483001603a406c8609121e1cf2111c5190039002e111881d0015088e17882dd071504a6266861b0bf618543e7847b12121eec280849f09ce0fac09441f98b021f9a0b4c7cf104206a40a4415783f2088c3cd816907921edc3be87550ce6055c1e885bc82af1edc3be87550ce6055c28042238f3609243a988348443059c066810b10e617042d3861f04a6166429b825f003e047a10dc473083d085e085801c842703c403b413785aa249a063c0c7026d080e03684490405083e08588850039040e1be810307390836085884e827f04fc06d4209899a006a008c0110d3507d648483c909ae16f43ab856683e30b6416a87c683a7091426a8617093d069e25c841500b9005619580150016004c0d0c2c505920e0a07ec81d01f906760e982d30b5e15ca0b2c4e508da13ea09cc5ad0b8d021627984ba8023006c25e86430d221a2c32086870272133430f86151042004434080850cfe01ec3428055034205941ba81a682cb07940ef864300aa1b9c139826304c21a640cc8209049205941c184b706ee20c434181a90339) (ReplayFast.packedGroup 6 0x152c301860510421fdc043870305b6088c005862d0621013e00180e901b218440c4870d0dfe01941c6828303d2013c03681210e060a5c46b840705c2006c1d4808705ea184c30e83dd0f9616e449b842b05fa123c16781d10aea06aa001c1010506000c03480ff008204140bc812e800704041418135000605ea080c06507b6000438883a50982228407b84cb0c26071c31983910952273c24682e681c701a41418067061e18440ea814c80cb228c032408d83ba185c0ba40658506019438480eb04d21d3c08088a080cb0a0c046810b0506038c0828a750c1e0bfc0328135028a295402040ff85062952071c2831052183c17f80e281a312fc17083a905de184c30f81c70b3203fc1c984b106e6096c06881c7097e07c41c980430962062c0e641d9849e0762119c5bb0c3617ec3098633091a12fc122849d106a126419980a508d608cc56e42ff81b203a430742f981d218a217bc0bf08b620dc145429185522a2a146c00302f2010204ac3790129090e12180ec83af0de416c8094822f089c0eb811680931a2433f80490519086e4be850881470f6c051416992561fec30381c502d100ae30f86150b321f3c10d4029805600a412f4241878a06fa0d4c10b024e0a44076817f849a20d2012c2ef05c2009209cc4cd0c3e1f0403840ad82fe010204bc407097e025c26484770c26185430d87cb104217ec43d841f093e066c0d9813905e60bc449b8099039e02b2010c021099905ae2dd802182d6187c30a86050b02208423b81a9048207dc213849f13e6008417c813885c7108416ec4050975082630f86150f821f3c0fa412b8406082201fc473007e18ac27d84a1094e04ac26641518f6e0542169c18f0075015e1ba805682670b4c2d681328253015441b4071857611ec30a87cf154207d40944009801201c20efc00903bd0a7e00482dc8443002411041f9801207e2094c0090251007e004801e80b3002402c41f5801207d20a8c00902a10a46004899c816b002405a423380120b8a0f5c00903d501ee004807a845f00242b4421f80121efa10dc0090a41084e0048528840300244e941ed8012151a0dfc0090b7906de00483d28357002418c4133801216fa076c0090a85022e00481b681030ef43314009801212f40f6405784520e62004c0090036015c25f80ed01161c141ba828f010204cc12486cf103e09f438e4133869a0d241a38133045d020602b808b01021c12076c7710036015c045870501da0eb434880eb05ee0e12076c233098e0d2c1a481aa81070924421405784021c1402b8081854e1cca02bc01b097a015c31c821280af015c3b0801b097a0204100870504d6133430981c70c6625ec254873301060ed407586908107006c25e82010e0a0c5c18a831301060d2c1a4838f01da0dd410f82ca8103006c04084bd03360804382834b069a0d1c10d86cf037e1bac23b89d1129a125a10dc4bd069a0d1c14f4081862e020c18983151349015e02b82010e09015e00d834d068e015c11186cf04362494302405781021dc4148801b00ae1a4440e82f7070e0a5402542f7897a0d2c1a4836f099a184c0e3839701ee2a9c38e4057897a0d2c1a483ad10e6184c02b8384852302043b8801b097a0d2c1a480f301be03ac0d08691044e0eb4439806f0c26015c25d408184520dd41d1838501e6037c04082910341077e23981de85eb130c22842b789860ada021c0430add0bbe2638086830f0f9c0c3418187ce0f8a001c181000505de0bb800282f305e400142e987be000a16dc369000505f60be800282ff05fc001429f899a186c2fd821b84921272109c34b069a138428b41178452045a100c0010f02042c0f6c4cd0c3617ec4d3898708ca0914375877908e61e142db87328357071c3e5838f095a06aa045c01b03da129c085808b099907b608581ab0f96184c26641dd875e134a0d5c349069a10aa086c10b0766133c30f83c5079605c430e85df130214dc4c486150f9e1d5c2d340c38c8e07b4118408981de12dc42482db0711007605e827b0a720e7200bc0f30bd5000e39c80010f2e022400e8aa90daa077410180030d2e1fbc35b82a9002e0aec0b1823e810308a4086401d81020074006c4c9001900763cb80810d2e007408584bf09821c2c3c48723020e0a7a00ec01d0103077408881ab0102070439c801783ba191c061801681031e4c0d5808100021e5c0ee87750e9a19ac10982f100e21c2c15781150e4501c6239810b046e06143dd861f0c2a06d40d184a70b3220843e7841f018e01c419a8200842700043cb87930356020408887750cd61d9c36588910c3e18542cc88210f9e084c3858185018e242444481a3094e139c3df821a835700043cb82e90e1608dc04089530d6e0ba438580cd0cd61d343ba861f0c2a1f043e78a9f03560aea174c72303ba09f44f0873884e709f41344139865e0b4c09c83648457128425385aa8427111c39c41df899a1eec30a84a710421f3c20f842109ae19a4015822a8333077c0cc41dd8de20204000879708f6052a081c615046d020600d87390f32020437884c903b9039e1148102811324942d0408181021b542648799097a000c26686970c3e1f0439c8aeb12a62afa040c2e90e161e640738acd05d21c2c144881f102e020404440e785d21c2c3cc80e708ae1bc2073c7930d2e0914109895301ce)))) (q (q (ReplayFast.packedGroup 6 0x40634484770022080c00d84cb0c2a208401086810202072c5974101833606ec1e6842703ca0de448d40ff800a1514002850b090202a400a83770022080c00d84cb0c2a208416e810c80230044081869f021e1904345810101fe045a080c1030201045e00d814b0b7611e423486130c3e185431987c10f9e07d44ba88f5076e06da081c68900221a6408182a705561a1456a80048207004400d86990d0e101c2788117048a09240028681021a102c41081030d09045e278850b08ca08d2087c699003600442dd861b0bf6185441084e30d3e1a2425384e1091a152c00282ab021b142c0548465090200540ff841e820307a400d82030d3e138c34c82070022222a07fc6810492006c10186410d161a7c26680d9829620d430a847908d205cc3e7824111e9033e00d8203028e033c2a28004819f133c30f87c1048a1d140e1867e819300044398710817b12341b1835b0f9618cc02c848d06ba0d8c1ad83db03da103449840bb81de03742fe40b9844e0b0a03ac11100021c441d983ad076a1c2438180b90e1a16ec30987cb01760b7c4118074817701bc1ba839910060ba4027805d101608c205cc0010e221c4c25e80610e1902b62838004814b12fc1e3409f854e049204ec72b012f1b1405d8686811f0f6450c408b82ee02b2043c90b139d01361ad819c806313c439d402985b203cc1c3402789ce0f142c94005800a1b82011c0eb07150076064808a800f0dd404b40058de6001400d800702161b943268009835a133430f86150f8216642c0882104922364026820b04b200a404e86ad01d9001600d80070216193401386830de6007437481930c3e18542cc88210f9e001437c87b7018e15740c28473094e139c0d1821f083d00160138683000e042c379801b003a1ba40c9861b0bf6185441086130f96002437186c109e2001415682eb08ca08e40118407091a208c20f82f3092d008e0ed82f7090e0cfc50f828b0972089c34680dd01de175200ec007003a1be401386e30d061bcc004801b000a13c4175864d0dca119408584cf0c2a208430f8599018e06a42ed40058036042c267861f0a6e166437286a3019a059c20485c104be046408f85a704a606d4002809f0401007617886f3004e1a0c00d8031000d002601386830dc6006c003825707660eb4377837500120ba438c804f07350026043801b004e1a0c1d686ef06ea0ed437486f30dc6001c08586e50c9a002411b86f90c261fe414a80230f9600e40f38405003a1752043c02700361a0c1d686ef06ea0ed402e86e880d704340db4053821e057404788d2804f1bcc36082e70d82009c374806d0506006c003810b0c9a1334309861f0c2a186c3e58599104217ec14385cf091a010c0cd81a303fa08ec41a849d014a1ecc076404384b2281c2ed825304aa00a419b4027800e042c00d86c100ca0ea4268861510421b9401384af04a60954531805300860502013c0070216006c36080650752134430f85990c26071c372825b04b2009c0d1805302820b8405c804280a70b9c36040318dca193400440078dbe001c37480530df201ac34180bd0dc6006c1da86c1010e21cc30a87cf0c3e1f04372864d03ea00c205ec0070dd201ac34180530df21b8c36f801b076a21cc30f805b0c2a1f3c2c085370dca193437981510d46111c0cd81f3125e073c15c89670239014e02984f10dc5014e00386e90dbe006c02983750dde0ea404c86c101b21a0c05e80bf8336020a05ec68302021b0204cc37904fa0b2413485d30595014e36f805301b21a0a029c6df0976006c00386e9076a02f426a861f0a6e014c00d83b5018a03c416586a30322059c45286e30d8209f459740538dbe014c0c880bf04d5014e0cb80cf0dc6115448640078dbe014c04c8007031e160c37140078dbe01ac02980070132098c060c28f03ae0e2a04cc6df00d61a0c02980990d82030407f81018202045a07fc01b075a1bbc1ba828e81831b7c0358053000e1a0c00d80ff075a01bc3778a1f06ea0b541c284bb04c2105406040ff80d61a0c36f8053022e059c04c80ff0d81045e35189850b65001e04c86c100361a0c1aa86a302ce001c08b826901e606843bd801b075a01bc3778375032a12ea08bc6830036045c1d6806f0dde0dd449a828e822f1a0c04c86c106aa1a8c080c16701ff1dec00d400781be001c13440e38446045a04cc0bf010f09f440f808700ed014e37c805301c61a8a029c0530dbe03c42d980990dc5014e07f80530dc503fe37c80e380360bc437286f3097a077a035c6df003609fc45388c500d61bbc26080d90df21b8c029801b0d82133430a87cf0dca19340a886f281b309fc46280bf854e1b8a05ec2ed070a00e42ea8295017a1b8c14c82190a25025e114822d012e1f92042c0bf010902661c2875b07160de4169829a812f05840c040878ff603cc2ea404f80721dfc1c2403b85b2046c1cf400b8fc200ec1c54003820201941c68283000603a406c8611009e2284082815902f6002c00d80870992025c386840701621b7c04c847706160b34569841e812f0b6c04c408780ca0e3400580b102f6013c141800301d2036430888a1020a056436f81d50e1a040410280e304761c0c1d4809709a5002e0bd804f0506000c07480d90c22228408281590dbe0754080870d00ca0e34137822705161c4424484c108ee) (q (ReplayFast.packedGroup 6 0x1d7433d8126809f20dc3c54045803603bc008809308ca0ddc02782370c26187c30a87cb0b3214dc41085db057a0374022865510460bb409f8965018a207209fc377076a0eb403088830072199c12882c481bb08dc30f8599018e06a2027c01b002213243a8866f009e0ecc4be82210832176439d404f803603bc00884f9009e047c06e873a809f19bc3a8837704ae006411083ad009e1e2c174839a8127024c0c58b2881df04fc0778b28827f04640548015026f04dc28540ef8126060406940dd82ee04fc06e80ef058100f60bb815b015e18a403e8825028226540b2803c82b703bc06e8628829b28dc121414980a2006209cc2a5003104ce11e8138825f092408581a5099a020c30f87c10b3207ac14f40ed803616ec30f87c10b3214ac0ad80ec824f05fc00d82370c3e166407680c7024e097a06ac1ab070903260aa801880671664019408789c612f4043880880c30444373888702221b9c1ba876900c21dbc1fd8731031600b4091807480c312f4030876880d7032437e810b046e185441087cf00d60ed43a08473030a157406a8909057a14040da84e7066a04ca035ca950e8208dc30a87cf1042042c444847301aa242427382bd0a020cd403540c9822205dc00c812f0dfe194403a871304120322097c1770032059c0c4810b046e033441a861f0c2a083412685990f9e12ac12f855d036a19ec3ae821282270a8408940d7821a035a078c0f100310486090814d025e052454d86c482930bc436382a70dba043c27586c90da6130426686150dae1f3c1e48471104211fc429814909fa0f440d984a70266107a0a6c6c7021e13ac34085bb0c3e04d63e08190825f1b1436686d70d8e043c2758135025e1a0209ac6c7054e1b74087847f01d609fc57188a703361b4c26083a904561eea097c3b51341048600086da823705f400c40e581ca006206fc095046100f6077803c81a704dc00a40698216202201fc28d026a04bc03482d680331ae401f80d30032186c2fd87f081a700042dd86bc817b12dc0d640b782e603ca046c947037d01ce29380ec80e3091409c4033845e01cc0764019803200fc35280010d7a16ec30a88210c3e166401986b8809b0464556403f8d7200fc35486bf01a6000435e85bb0c2a20843fc84050316119420f82cd070500fe00083210d79006605e803f0d5201c435f82a701be03cc13580b70d42046c12280010d7a16ec30f8581033607bc30d85fb0c2a208400c86b908ee0974046802102ea264c026842681bf00fc35480710d7e0a9c06f826b031e160a038c24500021af42dd861f0f821aac322807081bf1afc05e803f0d5200041308aad12fa000435e86a704fa1a840b586b8807f02f401f86a1016f09f435340a18346067c079403f80021af405e85bb0c3617ec30a88210c3e160432281e904921aa4087801701be05340ca819b0c0e07dc05b80a1007e1ae2050c6a9000202f40f480df029a043c35f8ab5024a062a01fc473093e264c20e803f01422aca06fc01704c603ac06f80f3052602e40908198817b02f40db8168817b02f40dc86a081e7037c07981a083731aa400086bd0b761aac32281c10ff6099c13280f30342063c0dc85830d7d070600086bd0b761aac32282a70d7e06e630f87c1047a01c20dbc10f0d5102f614e86a6811f18cc25f848d017a023c24e88630496119c23a81be82a305440288a8b0029026604c82ed05c60b2c0cd8272835b0ddc0cb41ab832a09ac0338094815f2a2c0574053843a014a0c1c21d030500160ec80048347177400240a9815200120b4c169000902be0578004802f005c0024093812600120cfc2850009067611f8004827f04fc0024197906200120cac563000900f601e800481af035c0024115822a001206dc0db0009064e548800483230874413418b8b6e00120c0c6650009034e069800482f7102c0024179964e0012007c00f000905de323800482e7243c0024165868600120b0c21d13c505764f0800482b323ec002415191fa00120a6c8dd0009052e44a8004828b21940024141842a001209bc48100090496112800480fb01f400241218422001208fc2b50009046e10e81c880ff01fc002411985560012087c2a3000904360e08004820706e40024067838a0012028c2a9000900ae1578004803b0e941d983af0d0e1c8438d837511021c5c32a83af0e360ecc343810300ce1cac392819f000a007435381370e2a0a44028401d8216133430a87cf033e0f3c0158165153e14041e481a3036a0072015c10b00561332033c067074a1c840858a1f0e4a0b3420384cd107218540d88821000a107c23285b70e29040e033810b02060b3439281ad1071040e1d28a1f0e41040648f80ff80f6187a033c3b30d0e0e9439083af0e36019c362865502161c94071c4cd035a010e30f86150b322084021406781ce08a4036822301c6019c15f40c38186001203ac0750d0903ee3c5885b0d71033e1588004811b11dc4344049923e1854410861f0b3202340d8804280231a2407d869f0092004400d84c912fa0bec33f80cf155903ee00d801101f50126080800501fe19fc34480490552211c3238a8b015e100431140ff81fe1a7c00d801110e618543e7861f0f82190434581f48203006c07f869f0022078207fc1e30d32006c00882030996187c30a8599104203fc08080330d09) (ReplayFast.packedGroup 6 0x14405a402980361324011802f00261c34014802d0f1500be2788089043500b600d80690c3e1f0430e85df0c2618cc39283db074a1d4433784bd02da01ec0e183510dae014402c805f05cd00a6009870d071a03ec01487510cde01c436b80650e49008e00980230e7500a60038229041d008e00d84bd05e2008c37e865901c61b1a011c01b00da1c540328003050601a430981c7013603941c2813106de03dc02e402189da04da00bc4f1015202b422e80d28027008c00b801b097a132401480130e361b1438a84f1054e0a6c266861f0a6e00f40174013805a006c01084f1054e2c3c008803302ce004c06280f302e6029444d80f704d9004e0168021161e00440b3801b00660a9c1358013006e1b3411e8062806f006c09a861f1121004e15384f10536063c514806702b202a40d0814300250086016801b097a1cc436384cd0c3e1f0429b8581007a00dc0678abf02da008201ec01b01d6013c0084037803609ac570819b002200cc0b3805b131625a408e402d80360214078803715c209ac008819b005a1cc404186c6805b0214078826b15c213c4514829b005a01fc092818f08be03e40b0837500a609ea01bc0f1010a006c264871509e20a6c017c74b04d60a4c0c7800a8053005c014808501e201dc38a8037145100a60f48023002e095c00d80290e2a027427882a70066268405b81a28053006c25e817b04fa0a7404f8731014a13340b3861300d600ba011c0170052008a01bc0f100fe01e41354029805200dc153873a806f00a401b80f3103e09f43924037818206ec1354029803612f4266861b0bf600a404280f1005620743f880368053006c25e84cd0c3617ec30a882100de07a412b80290fe211dc1e3809902ce025a014c01b097a133430a882100de05ec06780d50a1603cc05e846507060b3420f840701421c52011c017003612f4266806f0052142c232803d0046004430f86150f822084023819101aa03cc05e8383059a22c4176404781e209ac316838a807b04ac30d85fb0dae00a40118011003601bc285846504921264246812900aa1e2c1d684bb0ada00dc07980f1134202f201bc055071600dc02540298046004400d84bd019e021409081670379008e00d84bd0052008c01e8085024205b40de403d804603ac00d84c915c21c544be8aac804703ac40e801b00461f5c166804b008e2b8413580370e4a066c01e40478052006c25e82a702420086010873a806f0304037850b04d6116c0c682170606055a014c0eb019e035200bc01b097a1e7c05986dd099a187c3e080170186006c25e802101d61294570872a802f011c3b7801b097a02cc266861b0bf6187430986dd0f3e1a7c014801b02d6005c3a0402b81e200ac06a4017811e043c00b8173006d023e25b887f109100a62ef875d0cf6006c1d9817100520f6c1f9835100360ecc0e384bd011e09241b1897105ca0f5c0df40298e821cac00d876f0eba19ec3c883750052023c128800701720e52023c01b01661b7425e84cd0c3e14dc023869f017e013e06280f102ce013a05fc01b097a02cc266861f0dba011c34f85810f3e016c1f884a5017e09aa023c01b01d61f7c023827f0e55030e39580eb15c21d042528aef027102ee01a80c881671e7c00d84bd099a186c2fd81e90f56126c3a087f102b9011e25e80eb008e09a436e819b04ee133411e861f106a16040b188ac801f0754036800f020a09c2057c0e5070902ae072838a814705240b9409586ea032a00cc14f003100ae01580188117047c00c407d80fa0062044c2ad00310216159801880ff04f400c407387520bd2038c101003501ae1d482b680c714c400d4025898e0092030c75b01f900fe141803e8077018c01d405d89820382028c3a50145013e1da88a4807b12fc41c4037812a0b1a019c3b500c1007e00d801f0246007c01b803280731d443378070806700e43a8866f003e042c01e83ad099a293408480330c3d00f600f87510cde00e400c803d0f3e28d4049863102de00ca01ec78b06ea1cec01882ad0462142c1fd8183110e069c027401f8072006402e8321003e00f43a0805102ee056c0578629033a02240a2808a807b0174088810b008a01ac03786590e5a1cc411b80dd02be0ed430a84af04a60954084882114c601ca00fc0190992042c0b883b31512169c30f823b0b3214dc00f811f00d625f419d401f876605c44c4801902221d743a0801f00a205dc062815101b602bc03f813b0c5205540c38089016602ac01e829a80bb00e400c810b0cde1d4402e817107662a242d386150e7608ec3e7805100d605dc3cf80bb01da159405786d708ca064c2fe405d807200643a8866f01da1b5c39d805102ee02ec05785fd00fa067406b808a8073044406680850cde1d4406182210e760ed41d983ad00c201ac3c5879f09c6045c02e8039077e015a061c0850ea219bc0b380cd028e044412b822101860ed41d680610e4a187c3c58a1f10b2247c16c825101e9030e3e085990576097c06381af0299024e51a8245100d02160b3810b106a09140b380cd0136024c035c11109e2011201cc04504ae02141bb8385007201ac00c80f502ce0f0c04982e90f1501ae12b80c3046201ac39d4085808a095c02e80190ec6037c0d3806b009d01760b380930f3e1d44337878b0e76138c1ba8117010a0172049c10b0642))) (q (q (ReplayFast.packedGroup 5 0xa24168838480030004001800702ce024a004c003097a00043a8866f02661b5a003c01b0006000400386d701e21d4433788590f161304099400781e21c9403b81390e75000639d8001021e045439240018e4a00ac000879d097a001c34c80010f3a1b5c40284cc800f03ac570810f0e75000e00d84bd0026000c33d875d0f3e1c4c00f869f099a1cac00486dd00ca0a0c1c68007080e02c400580730a2a0092005c2830cf61dbc021806d033606c42ac800514ea0be43148a2300760102004c01b097a0022003c2e70e55000e009800700161bf4001801b097a002c266861b0bf6184c0e387030e1a13242788089003a142c4be8465002a0254384801101ca046c05d80aa802309144b887f10036194437f84bd00ea074c1ac836111ee00440fd81be802b13c404480148007002c381870d00061bf42788119002b008405483450029004600d84c902261bea001c01b097a133430d85fb048a05d40b588350d86059c37d80030021002e00d84bd0992002c00b8769075e1cec018897d009a294400e4017802e002a00ec0890a11005e00d84c9024625f4026809b01161062005c01f0022006c00e81230016005c04d84f10051005e00b84b7015d002e00f80110fc2068407481530716002c03080350042052c04d808a803b007c00887e10ed21c9439d8031003a04640148021015206840748060803b1d44337801b025e00b436b40078036004c25e800700de0074011801f00221f8409681a100520914091866f0ea2133441a861f0e4a00b436b88eb00f607e2016c01f0022006c032823305cd00a608c81728047007400d806f097a1c3426686151042008c08c818b004202a4232801506ee220c166841f080a0e52011c01b097a133430d85fb02d61fc42a586c30912088c37d824703b60a8413c80910515007600e86fd0036048c39d401d8e761bf403780450fc204b40d0809b002f0394045881d032d001e00980070022007c37e81710036132400b801b097a0f1a00bc11912fa005a003c01b0026132401184f1005e05b4014801d000e1c2453986fb0c3e000c3e086c3157e046410d400780360074264802f02da0e34003891f005a187c03281070f821b0c55f8178800f0dd4440800700ae039c05c8080805b1bec00ec01b099200bc25e802d00660dd401e80370caa007201bc375050200dc26684070c261f2c217403d8cba1c5c01bc0650502041c0248178803b006c264802f02da12f400e84cf00c6187c2cc824d016900ce00d84c9005e00b4390802d0e92199c00d84bd00ca133407f86d2805b05b400d84bd071a0e941ed806900c6184c30f861d038e16642ef8b0115e6) (ReplayFast.packedGroup 3 0x1a64141806d0009003639280010e1a003c00f800d0021003e00480010e1a1d4433786d70216006c03d80a6800b1564009800f000a17f4074803e8027040c08685fc80231e74000870d0ed2007c34c8065050607a4004829d04ea03dc068400980161e7c00d800900021c34085803880130024005879f09c6006c000870d003e1a6408587510cde1c9400886d700ca29cc04383a50c3e122c2c980270f820f2c046401180360004386800b0f3e042c3a8866f099a092406c400980021c3400f8699023603943ad873b0146052400c80c900fe0022005c4f90005002603e85fc800f11ec28d400180360024000869901d6)) (q (ReplayFast.packedGroup 1 0x14f431587f7001e007c00d8a730e4a019434c4005800a1c9400780010e1a007c34c82830036002c3cf84e3000e0a72002c00d0e4a003c000870d003e) (ReplayFast.packedGroup 0 0x80030642006a000c00900161e7c000870d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2236542 : (runProg 6 (evenMask 217) (s2236542,get4 s2236542 0) p2236542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h52 h56 h58 h63 h89 h106 h108 h110 h114 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2236542 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1019,(R Z2485 u110 110),Z3826⟩,⟨(R Z295 u69 69),Z1424,Z2788,Z3940⟩,⟨Z522,(R Z1844 u52 52),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4021⟩,⟨Z802,(R u106 Z2152 106),Z3515,Z4126⟩⟩,⟨⟨(R u1 Z39 1),(R Z1098 u30 30),(R (R Z2563 u52 52) u58 58),Z3866⟩,⟨(R u7 Z341 7),(R (R Z1499 u89 89) u95 95),(R u57 Z2919 57),Z3960⟩,⟨Z574,(R u101 Z1895 101),Z3317,(R Z4042 u27 27)⟩,⟨Z869,(R Z2222 u123 123),Z3616,Z4159⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z1195 56),(R Z2645 u123 123),Z3895⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z3002 57),Z3980⟩,⟨Z637,(R u101 Z1938 101),Z3384,(R Z4063 u29 29)⟩,⟨Z902,(R u101 Z2317 101),Z3666,Z902⟩⟩,⟨⟨Z179,Z1326,(R u101 Z2738 101),Z3916⟩,⟨Z477,Z1773,Z3105,(R Z4000 u27 27)⟩,⟨(R u71 Z749 71),(R u56 Z2030 56),Z3445,Z4103⟩,⟨Z961,Z2415,Z3763,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1023,(R u57 Z2493 57),Z3830⟩,⟨(R u71 Z321 71),Z1434,Z2806,(R Z3944 u29 29)⟩,⟨Z535,(R Z1865 u108 108),(R (R Z3207 u110 110) u122 122),Z4026⟩,⟨Z811,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3530,Z4140⟩⟩,⟨⟨(R u1 Z44 1),Z1123,Z2594,Z3875⟩,⟨(R u71 Z362 71),Z1534,(R u57 Z2924 57),(R Z3964 u29 29)⟩,⟨Z584,(R u101 Z1901 101),Z3322,(R Z4047 u27 27)⟩,⟨Z877,Z2231,Z3620,Z877⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 (R u32 Z1200 32) 56),Z2683,Z3899⟩,⟨Z446,(R u101 (R u65 Z1703 65) 101),Z3052,Z3985⟩,⟨(R Z673 u30 30),(R u37 (R u7 Z1971 7) 37),Z3412,Z4087⟩,⟨(R Z913 u114 114),Z2339,Z3696,(R Z913 u114 114)⟩⟩,⟨⟨Z184,(R (R Z1338 u89 89) u122 122),(R u56 Z2755 56),Z3924⟩,⟨(R u106 Z481 106),Z1799,(R u63 (R u57 Z3116 57) 63),Z4005⟩,⟨(R u32 Z772 32),Z2055,Z3469,(R Z4108 u114 114)⟩,⟨Z970,Z2440,Z3778,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1054,(R u121 Z2525 121),Z3854⟩,⟨(R u71 Z331 71),(R Z1441 u96 96),(R (R Z2856 u120 120) u127 127),Z3949⟩,⟨Z546,(R Z1870 u108 108),(R u63 (R u31 Z3227 31) 63),Z4031⟩,⟨(R u65 Z847 65),Z2193,Z3564,Z4145⟩⟩,⟨⟨(R u65 Z65 65),Z1127,(R Z2619 u52 52),Z3879⟩,⟨(R u71 Z368 71),Z1544,(R u57 Z2928 57),Z3969⟩,⟨(R Z596 u108 108),(R u37 Z1907 37),Z3333,(R Z4053 u29 29)⟩,⟨Z882,Z2241,Z3645,Z882⟩⟩,⟨⟨Z155,Z1220,(R (R Z2696 u114 114) u120 120),Z3903⟩,⟨Z457,Z1728,(R (R (R Z3076 u28 28) u52 52) u58 58),Z3989⟩,⟨(R Z702 u110 110),(R u101 (R u71 Z1997 71) 101),Z3427,(R Z4091 u114 114)⟩,⟨(R (R Z938 u23 23) u27 27),Z2349,Z3724,(R (R Z938 u23 23) u27 27)⟩⟩,⟨⟨Z247,(R (R Z1388 u89 89) u95 95),Z2762,(R Z3928 u114 114)⟩,⟨(R u106 Z485 106),Z1818,(R u121 Z3138 121),Z4010⟩,⟨(R u32 Z777 32),(R u57 Z2076 57),Z3501,Z4116⟩,⟨(R Z993 u52 52),(R Z2459 u64 64),Z3786,(R Z993 u52 52)⟩⟩⟩,⟨⟨⟨Z35,(R Z1072 u69 69),Z2547,Z3861⟩,⟨(R u7 Z335 7),(R (R Z1494 u89 89) u95 95),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3954 u114 114)⟩,⟨(R Z569 u28 28),(R u37 (R Z1888 u5 5) 37),Z3302,(R Z4037 u27 27)⟩,⟨(R Z859 u89 89),(R (R Z2217 u108 108) u123 123),Z3570,Z4151⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1171 71),Z2636,Z3883⟩,⟨(R u1 Z389 1),(R u32 (R u31 Z1614 31) 32),(R u121 Z2942 121),(R Z3974 u114 114)⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u37 Z1913 37),Z3341,(R Z4058 u29 29)⟩,⟨Z891,(R u37 Z2281 37),Z3658,Z891⟩⟩,⟨⟨Z160,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2722,(R Z3907 u29 29)⟩,⟨(R u106 Z470 106),(R u106 Z1753 106),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3994⟩,⟨(R u71 Z736 71),(R u56 Z2023 56),Z3436,Z4097⟩,⟨Z948,(R u63 Z2385 63),Z3759,Z948⟩⟩,⟨⟨Z285,(R (R Z1392 u95 95) u123 123),(R u56 Z2767 56),Z3934⟩,⟨Z497,Z1831,Z3158,Z4015⟩,⟨Z791,(R u121 (R u106 Z2100 106) 121),Z3509,(R Z4120 u114 114)⟩,⟨Z1006,Z2471,Z3792,Z1006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1020,(R (R Z2487 u108 108) u110 110),Z3827⟩,⟨(R u7 Z306 7),Z1428,Z2799,Z3941⟩,⟨Z523,Z1847,Z3188,Z4022⟩,⟨(R Z805 u96 96),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3519,Z4127⟩⟩,⟨⟨(R u1 Z40 1),(R Z1102 u30 30),(R (R Z2565 u52 52) u58 58),Z3868⟩,⟨(R u7 Z342 7),Z1531,(R u57 Z2920 57),Z3961⟩,⟨Z575,(R u101 Z1896 101),Z3318,(R Z4043 u27 27)⟩,⟨Z873,Z2228,Z3617,Z4160⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1196 32),(R Z2646 u123 123),Z3896⟩,⟨(R Z436 u89 89),(R u37 (R u1 Z1678 1) 37),(R u63 (R u57 Z3010 57) 63),Z3981⟩,⟨Z644,(R Z1957 u110 110),Z3385,Z4080⟩,⟨Z904,(R Z2325 u110 110),Z3670,Z904⟩⟩,⟨⟨Z180,Z1328,(R u101 Z2745 101),Z3918⟩,⟨Z478,Z1787,(R u63 (R u57 Z3106 57) 63),(R Z4001 u29 29)⟩,⟨Z758,(R u56 Z2031 56),Z3452,Z4104⟩,⟨Z964,(R Z2432 u127 127),Z3764,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1044 u5 5) u23 23) u29 29),(R u57 Z2497 57),Z3831⟩,⟨(R u71 Z322 71),Z1435,(R u63 (R u56 Z2808 56) 63),Z3946⟩,⟨Z538,(R Z1866 u108 108),(R (R Z3209 u110 110) u122 122),Z4027⟩,⟨(R u1 Z814 1),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3531,(R Z4141 u114 114)⟩⟩,⟨⟨(R u1 Z45 1),Z1124,(R Z2615 u52 52),Z3876⟩,⟨(R u71 Z365 71),Z1535,(R u57 Z2925 57),Z3966⟩,⟨Z593,(R u101 (R Z1904 u69 69) 101),Z3324,(R Z4048 u27 27)⟩,⟨Z878,Z2232,Z3632,Z878⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z1201 56),Z2693,Z3900⟩,⟨Z451,(R u101 (R u65 Z1704 65) 101),(R (R (R Z3073 u52 52) u58 58) u64 64),Z3986⟩,⟨(R Z678 u30 30),(R u37 (R u7 Z1973 7) 37),Z3415,Z4088⟩,⟨(R Z914 u114 114),Z2343,Z3716,(R Z914 u114 114)⟩⟩,⟨⟨Z185,(R (R Z1339 u89 89) u122 122),(R u56 Z2757 56),Z3925⟩,⟨(R u106 Z482 106),Z1813,(R u63 (R u57 Z3117 57) 63),Z4006⟩,⟨Z773,(R Z2060 u120 120),Z3472,Z4109⟩,⟨Z971,Z2450,Z3780,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1056,(R u121 Z2529 121),Z3858⟩,⟨(R u71 Z332 71),(R Z1445 u96 96),(R u56 Z2869 56),Z3950⟩,⟨Z551,(R u37 Z1873 37),(R u63 (R u31 Z3229 31) 63),Z4032⟩,⟨(R u65 Z849 65),Z2194,Z3566,(R Z4147 u114 114)⟩⟩,⟨⟨(R u65 Z66 65),Z1128,Z2623,Z3880⟩,⟨(R u71 Z369 71),Z1545,(R (R u57 Z2929 57) u58 58),Z3970⟩,⟨(R Z597 u108 108),(R u37 Z1908 37),Z3335,(R Z4054 u29 29)⟩,⟨Z883,Z2242,Z3651,Z883⟩⟩,⟨⟨Z156,(R u57 Z1244 57),(R (R Z2699 u114 114) u120 120),Z3904⟩,⟨(R Z462 u42 42),(R Z1734 u42 42),(R (R (R Z3077 u28 28) u52 52) u64 64),Z3991⟩,⟨(R Z703 u110 110),(R u101 (R u71 Z1999 71) 101),Z3432,(R Z4092 u114 114)⟩,⟨(R (R Z943 u23 23) u27 27),(R Z2351 u42 42),Z3746,(R (R Z943 u23 23) u27 27)⟩⟩,⟨⟨Z261,(R (R (R Z1389 u89 89) u95 95) u123 123),(R u56 Z2764 56),Z3929⟩,⟨(R u106 Z486 106),Z1819,(R u121 Z3149 121),(R Z4011 u114 114)⟩,⟨(R u32 Z778 32),(R u57 Z2080 57),Z3505,Z4117⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2460 u64 64),Z3787,(R (R Z994 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1075 u69 69),Z2548,Z3862⟩,⟨(R u7 Z337 7),(R (R Z1495 u89 89) u95 95),(R (R u56 Z2883 56) u64 64),Z3955⟩,⟨(R Z570 u28 28),(R u101 Z1889 101),(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z4038 u27 27)⟩,⟨Z864,(R (R Z2219 u108 108) u123 123),Z3613,(R Z4153 u114 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R Z2641 u123 123),Z3884⟩,⟨(R u1 Z401 1),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3975⟩,⟨Z628,(R u101 Z1932 101),Z3351,(R (R Z4059 u29 29) u114 114)⟩,⟨Z892,(R u37 Z2285 37),Z3661,Z892⟩⟩,⟨⟨Z161,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2729 101),(R Z3908 u29 29)⟩,⟨Z472,(R u106 Z1756 106),(R (R Z3100 u122 122) u123 123),Z3996⟩,⟨(R u71 Z740 71),(R u56 Z2025 56),Z3437,Z4098⟩,⟨Z952,(R u63 Z2388 63),Z3760,Z952⟩⟩,⟨⟨Z287,(R (R (R Z1393 u89 89) u95 95) u123 123),(R u56 Z2768 56),Z3935⟩,⟨(R (R Z514 u15 15) u27 27),(R Z1839 u52 52),(R (R Z3179 u58 58) u64 64),(R Z4017 u27 27)⟩,⟨Z795,(R u121 Z2102 121),Z3510,(R Z4121 u114 114)⟩,⟨Z1011,(R (R Z2482 u108 108) u110 110),Z3801,Z1011⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1021,Z2488,Z3828⟩,⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z1429,(R (R Z2800 u114 114) u120 120),Z3942⟩,⟨Z525,Z1854,(R (R Z3205 u110 110) u122 122),Z4023⟩,⟨(R Z808 u96 96),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3521,Z4128⟩⟩,⟨⟨(R u1 Z41 1),Z1109,(R Z2566 u58 58),Z3873⟩,⟨(R u7 Z343 7),Z1532,(R u57 Z2922 57),Z3962⟩,⟨Z578,(R u101 Z1898 101),Z3319,(R (R Z4044 u27 27) u114 114)⟩,⟨Z875,Z2229,Z3618,Z4165⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 (R u32 Z1197 32) 56),Z2681,Z3897⟩,⟨Z440,(R u101 (R u65 Z1692 65) 101),(R u63 (R u57 Z3011 57) 63),(R Z3982 u27 27)⟩,⟨(R Z647 u69 69),Z1958,Z3386,Z4082⟩,⟨Z907,Z2332,Z3689,Z907⟩⟩,⟨⟨Z181,(R (R Z1336 u89 89) u122 122),Z2753,Z3920⟩,⟨(R u106 Z479 106),Z1788,(R u57 Z3110 57),Z4003⟩,⟨Z769,Z2033,Z3456,Z4106⟩,⟨Z966,(R Z2434 u127 127),Z3775,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1049 u5 5) u23 23) u29 29),(R u57 Z2499 57),Z3832⟩,⟨(R u71 Z327 71),Z1436,(R u63 (R u56 Z2811 56) 63),Z3947⟩,⟨Z540,(R Z1868 u108 108),(R (R Z3210 u110 110) u122 122),(R Z4028 u114 114)⟩,⟨(R u65 Z840 65),Z2170,Z3534,Z4142⟩⟩,⟨⟨(R u65 Z63 65),Z1125,(R Z2616 u52 52),Z3877⟩,⟨(R u71 Z366 71),Z1536,(R u57 Z2926 57),Z3967⟩,⟨(R Z594 u108 108),Z1905,Z3328,(R Z4051 u29 29)⟩,⟨Z879,Z2233,Z3635,Z879⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u56 (R u32 Z1202 32) 56),(R (R Z2694 u114 114) u120 120),Z3901⟩,⟨Z452,Z1712,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3987⟩,⟨Z690,(R u37 (R u7 Z1974 7) 37),Z3424,Z4089⟩,⟨(R Z916 u114 114),Z2344,Z3719,(R Z916 u114 114)⟩⟩,⟨⟨Z187,(R Z1340 u122 122),Z2758,Z3926⟩,⟨Z483,Z1814,(R u121 Z3136 121),Z4007⟩,⟨(R u32 Z774 32),(R Z2061 u120 120),Z3488,Z4111⟩,⟨(R Z991 u28 28),(R Z2456 u64 64),Z3783,(R Z991 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1058,(R u121 Z2532 121),Z3859⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1446 u96 96),(R u56 Z2875 56),Z3952⟩,⟨Z564,(R u37 Z1879 37),(R u63 (R u31 Z3231 31) 63),(R (R Z4034 u27 27) u29 29)⟩,⟨(R u65 Z853 65),Z2195,Z3568,Z4148⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1161 71),Z2624,Z3881⟩,⟨(R u71 Z370 71),Z1546,(R u121 Z2939 121),Z3972⟩,⟨(R Z598 u108 108),(R u37 Z1910 37),Z3337,(R Z4055 u29 29)⟩,⟨Z884,Z2243,Z3653,Z884⟩⟩,⟨⟨Z158,(R u57 Z1245 57),(R u37 Z2703 37),(R Z3905 u27 27)⟩,⟨Z467,(R u106 Z1749 106),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z3992⟩,⟨(R Z704 u110 110),(R u101 (R u71 Z2000 71) 101),Z3433,Z4093⟩,⟨Z945,Z2382,Z3756,Z945⟩⟩,⟨⟨Z264,(R (R (R Z1390 u89 89) u95 95) u123 123),(R u56 Z2765 56),Z3930⟩,⟨Z487,Z1823,(R u121 Z3150 121),Z4012⟩,⟨(R Z780 u15 15),(R u121 (R u106 Z2093 106) 121),Z3506,Z4118⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2461 u64 64),Z3789,(R (R Z995 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1076,Z2560,Z3863⟩,⟨(R u7 Z339 7),(R (R Z1496 u89 89) u95 95),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3957⟩,⟨(R Z571 u28 28),(R u101 Z1891 101),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4039 u27 27)⟩,⟨Z866,(R (R Z2220 u108 108) u123 123),Z3614,(R Z4155 u114 114)⟩⟩,⟨⟨Z87,(R u32 Z1193 32),(R Z2642 u123 123),Z3885⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1666 1) 37),(R u63 (R u57 Z3000 57) 63),Z3977⟩,⟨Z631,(R u101 Z1934 101),Z3372,(R Z4060 u29 29)⟩,⟨Z895,(R u101 Z2313 101),Z3663,Z895⟩⟩,⟨⟨Z164,(R (R Z1312 u28 28) u58 58),(R u101 Z2732 101),Z3911⟩,⟨(R u106 Z473 106),(R Z1761 u114 114),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3997⟩,⟨(R u71 Z742 71),(R u56 Z2028 56),Z3439,Z4099⟩,⟨Z954,(R u63 Z2394 63),Z3761,Z954⟩⟩,⟨⟨Z290,Z1422,Z2770,Z3936⟩,⟨(R (R Z519 u15 15) u27 27),(R Z1842 u52 52),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4018 u29 29)⟩,⟨Z797,(R u121 Z2106 121),Z3512,Z4122⟩,⟨Z1017,(R (R Z2483 u108 108) u110 110),Z3809,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1022,(R u57 Z2490 57),Z3829⟩,⟨(R u71 Z320 71),Z1430,(R (R Z2802 u114 114) u120 120),(R Z3943 u27 27)⟩,⟨Z529,Z1856,(R Z3206 u122 122),Z4024⟩,⟨(R Z809 u96 96),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3528,Z4129⟩⟩,⟨⟨(R u1 Z43 1),Z1120,(R (R Z2567 u52 52) u58 58),Z3874⟩,⟨(R u7 Z344 7),Z1533,(R u57 Z2923 57),(R Z3963 u27 27)⟩,⟨Z580,(R u101 Z1899 101),Z3321,(R Z4045 u27 27)⟩,⟨Z876,Z2230,Z3619,Z876⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1199 32),Z2682,Z3898⟩,⟨Z443,(R u101 (R u65 Z1698 65) 101),(R u57 Z3013 57),(R Z3983 u29 29)⟩,⟨Z652,(R u37 (R u7 Z1962 7) 37),Z3390,Z4084⟩,⟨(R Z912 u114 114),Z2333,Z3691,(R Z912 u114 114)⟩⟩,⟨⟨Z182,(R (R Z1337 u89 89) u122 122),(R u56 Z2754 56),Z3923⟩,⟨Z480,Z1791,(R u57 Z3111 57),Z4004⟩,⟨(R u32 Z770 32),Z2048,Z3458,Z4107⟩,⟨Z969,Z2435,Z3776,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1051,(R u57 Z2503 57),Z3835⟩,⟨(R u71 Z330 71),Z1440,(R u63 Z2817 63),Z3948⟩,⟨Z541,(R Z1869 u108 108),(R u63 (R u31 Z3226 31) 63),Z4029⟩,⟨(R u65 Z843 65),Z2191,Z3563,Z4144⟩⟩,⟨⟨(R u65 Z64 65),Z1126,(R Z2618 u52 52),Z3878⟩,⟨(R u71 Z367 71),Z1543,(R u57 Z2927 57),Z3968⟩,⟨(R Z595 u108 108),(R u37 Z1906 37),Z3331,(R Z4052 u29 29)⟩,⟨Z881,Z2240,Z3639,Z881⟩⟩,⟨⟨Z141,Z1209,(R (R Z2695 u114 114) u120 120),Z3902⟩,⟨Z454,Z1724,(R (R (R Z3075 u28 28) u58 58) u64 64),Z3988⟩,⟨(R Z701 u110 110),(R u101 (R u71 Z1988 71) 101),Z3425,Z4090⟩,⟨Z917,Z2345,Z3722,Z917⟩⟩,⟨⟨Z188,Z1375,Z2760,(R Z3927 u114 114)⟩,⟨(R u106 Z484 106),Z1817,(R u121 Z3137 121),Z4009⟩,⟨(R u32 Z775 32),Z2064,Z3500,Z4112⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2458 u64 64),Z3784,(R (R Z992 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1067,(R Z2537 u114 114),Z3860⟩,⟨Z334,Z1493,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3953⟩,⟨(R Z567 u28 28),(R u37 Z1880 37),(R (R u63 Z3232 63) u64 64),(R Z4036 u27 27)⟩,⟨(R u65 Z856 65),Z2196,Z3569,Z4150⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1167 71),Z2630,Z3882⟩,⟨Z387,(R Z1547 u96 96),(R u121 Z2940 121),Z3973⟩,⟨Z599,(R u37 Z1911 37),Z3339,(R Z4057 u29 29)⟩,⟨Z887,(R u37 Z2278 37),Z3654,Z887⟩⟩,⟨⟨Z159,Z1288,(R u37 Z2710 37),(R Z3906 u27 27)⟩,⟨Z469,Z1751,Z3096,(R Z3993 u114 114)⟩,⟨(R u71 Z733 71),Z2011,Z3434,Z4094⟩,⟨Z947,Z2383,Z3758,Z947⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1391 u89 89) u123 123),(R u56 Z2766 56),Z3933⟩,⟨Z493,Z1829,(R Z3155 u127 127),Z4014⟩,⟨Z788,(R u121 (R u106 Z2096 106) 121),Z3508,Z4119⟩,⟨(R (R Z996 u28 28) u52 52),Z2469,Z3791,(R (R Z996 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1097 u30 30),(R (R Z2562 u52 52) u58 58),Z3864⟩,⟨(R u7 Z340 7),(R Z1498 u89 89),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3958⟩,⟨(R Z572 u28 28),(R u101 Z1892 101),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4040 u27 27)⟩,⟨Z868,(R (R Z2221 u108 108) u123 123),Z3615,(R Z4156 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1194,(R Z2644 u123 123),Z3886⟩,⟨(R u65 Z418 65),(R u37 (R u1 Z1672 1) 37),(R u57 Z3001 57),Z3978⟩,⟨Z635,(R u101 Z1937 101),Z3382,(R Z4062 u29 29)⟩,⟨Z901,(R u101 Z2316 101),Z3665,Z901⟩⟩,⟨⟨Z178,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2736 101),Z3914⟩,⟨(R u106 Z476 106),Z1765,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3999⟩,⟨(R u71 Z746 71),Z2029,Z3443,Z4100⟩,⟨Z958,Z2409,Z3762,Z958⟩⟩,⟨⟨Z293,Z1423,Z2771,Z3939⟩,⟨Z520,(R Z1843 u52 52),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4020⟩,⟨Z799,(R u121 Z2109 121),Z3514,Z4123⟩,⟨Z1018,(R (R Z2484 u108 108) u110 110),Z3823,Z1018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2236542 ok2236542)
