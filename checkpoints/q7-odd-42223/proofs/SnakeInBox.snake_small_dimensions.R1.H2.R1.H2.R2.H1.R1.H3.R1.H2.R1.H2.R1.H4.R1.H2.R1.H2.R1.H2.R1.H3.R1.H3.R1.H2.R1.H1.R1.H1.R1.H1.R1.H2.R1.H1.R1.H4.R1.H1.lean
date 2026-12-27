import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (lf 286725) (lf 16040452263) (lf 1585318751787155488) (lf 3440993)) (node (lf 15944596496403) (lf 1531963) (lf 7315742765) (lf 1523770)) (node (lf 14832378013) (lf 1459212463857246212) (lf 17114816747) (lf 14832378013)) (node (lf 95119098552453) (lf 990910679573217428) (lf 3375401) (lf 95119098552453))) (node (node (lf 10000343173) (lf 3288670225) (lf 59930162274341) (lf 3359083)) (node (lf 99516339626131) (lf 12953493661) (lf 140203773485287) (lf 99516339626131)) (node (lf 18144022470681) (lf 14564335815) (lf 1148555359906676926) (lf 18144022470681)) (node (lf 56628540203047) (lf 5973401625) (lf 3506485) (lf 56628540203047))) (node (node (lf 11342651529) (lf 3691405331) (lf 108203214755541699262988326) (lf 3277179)) (node (lf 47832447000599) (lf 69823216705591) (lf 974899) (lf 47832447000599)) (node (lf 864779649745649816) (lf 6241787981) (lf 3211529) (lf 864779649745649816)) (node (lf 10920940892388331929608) (lf 14832853203) (lf 3506497) (lf 10920940892388331929608))) (node (node (lf 1140957193) (lf 1387137825643986964) (lf 1908965) (lf 94569274638376)) (node (lf 10330573011789929414664) (lf 9371810785588751483038) (lf 7986798679) (lf 10330573011789929414664)) (node (lf 29140078338083) (lf 6107619411) (lf 3424537) (lf 29140078338083)) (node (lf 1053937981860438178) (lf 1826911) (lf 3391829) (lf 1053937981860438178)))) (node (node (node (lf 1335443) (lf 3288719405) (lf 7181475939) (lf 3375461)) (node (lf 15944596496389) (lf 11585104751532957909034) (lf 7315497005) (lf 1736788)) (node (lf 4228128799) (lf 15369674949) (lf 14093884496544902529118) (lf 4228128799)) (node (lf 99517413499013) (lf 103367511432038939215151174) (lf 3522857) (lf 99517413499013))) (node (node (lf 13221798021) (lf 97318390276241) (lf 13134568224772871192612) (lf 3408241)) (node (lf 117108525703317) (lf 1564735) (lf 7449944145) (lf 117108525703317)) (node (lf 35736342732825) (lf 972891882010476680) (lf 3187075) (lf 35736342732825)) (node (lf 100617059377319) (lf 119311441764505) (lf 3424567) (lf 100617059377319))) (node (node (lf 24740957888517) (lf 12550840499) (lf 1071984270166769830) (lf 3408255)) (node (lf 100615582834835) (lf 69823216672799) (lf 811091) (lf 100615582834835)) (node (lf 2617548835) (lf 14027432133) (lf 3244301) (lf 2617548835)) (node (lf 1044928033423917192) (lf 1810525) (lf 3195205) (lf 1044928033423917192))) (node (node (lf 5436088337) (lf 12148056213) (lf 1925227) (lf 126455112319016)) (node (lf 972865490711134344) (lf 175926223028256) (lf 17181769944) (lf 972865490711134344)) (node (lf 29139809902597) (lf 14295916691) (lf 3195163) (lf 29139809902597)) (node (lf 11068532859376786292748) (lf 6376054815) (lf 3539285) (lf 11068532859376786292748)))) (node (node (node (lf 1409359877) (lf 35737416605737) (lf 15772459235) (lf 3506533)) (node (lf 46730922074117) (lf 9224227823600260169882) (lf 130307833036972) (lf 139652339056726)) (node (lf 6375596055) (lf 1026937276964839556) (lf 14093884494345342271550) (lf 6375596055)) (node (lf 8412490009117514285188) (lf 999917878962176198) (lf 3375405) (lf 8412490009117514285188))) (node (node (lf 1188963496839159812) (lf 864788446912544912) (lf 1062977070778040484) (lf 3359091)) (node (lf 99516339626117) (lf 69823350956091) (lf 7047094321) (lf 99516339626117)) (node (lf 4362346521) (lf 876621) (lf 3285391) (lf 4362346521)) (node (lf 819750800968704162) (lf 1777877) (lf 3359035) (lf 819750800968704162))) (node (node (lf 112710479126669) (lf 12282388643) (lf 57731273498665) (lf 92369177608216)) (node (lf 118209782145171) (lf 140200686117051) (lf 2056371) (lf 118209782145171)) (node (lf 11208532131) (lf 1712209) (lf 3260687) (lf 11208532131)) (node (lf 32438747504683) (lf 6241820749) (lf 3293511) (lf 32438747504683))) (node (node (lf 1204243) (lf 11437512784544503578662) (lf 7449960491) (lf 126455917625396)) (node (lf 50031738724379) (lf 17248559295) (lf 17181769944) (lf 50031738724379)) (node (lf 55528894341157) (lf 12544200349672429731908) (lf 3375389) (lf 55528894341157)) (node (lf 7449485359) (lf 140202699579551) (lf 3473751) (lf 7449485359)))) (node (node (node (lf 4630618117) (lf 4362477613) (lf 1053968771944571042) (lf 3424615)) (node (lf 46732801187861) (lf 12550840493) (lf 8523735143) (lf 1884262)) (node (lf 12819095703) (lf 15503909063) (lf 141304358887615) (lf 12819095703)) (node (lf 56627600613411) (lf 999917328870719638) (lf 3375413) (lf 56627600613411))) (node (node (lf 11342520453) (lf 3557187619) (lf 1892455) (lf 3252619)) (node (lf 30238247673875) (lf 69823350956079) (lf 1657385142991847472) (lf 30238247673875)) (node (lf 88521223381137) (lf 1925339) (lf 3482023) (lf 88521223381137)) (node (lf 57727112241161) (lf 8255168603) (lf 3375425) (lf 57727112241161))) (node (node (lf 1302673) (lf 1482805) (lf 15638257893) (lf 126454038577176)) (node (lf 963870386419851410) (lf 105015911309487) (lf 137454121795762) (lf 963870386419851410)) (node (lf 1351717) (lf 1728595) (lf 3227927) (lf 1351717)) (node (lf 58827831877675) (lf 121510330736797) (lf 3244363) (lf 58827831877675))) (node (node (lf 10403111059) (lf 104465887019174) (lf 16040943843) (lf 117659958689846)) (node (lf 981871590655615122) (lf 1153027620231053472) (lf 8523833435) (lf 981871590655615122)) (node (lf 99517413499043) (lf 12544200349672429617172) (lf 3162407) (lf 99517413499043)) (node (lf 7449600047) (lf 6241787937) (lf 3277151) (lf 7449600047))))) (node (node (node (node (lf 286739) (lf 16040583343) (lf 1585317652275527712) (lf 3490145)) (node (lf 29138736029715) (lf 34638576115739) (lf 59930565189677) (lf 126456722931776)) (node (lf 8117288054694580748428) (lf 1459221259950268420) (lf 17114816731) (lf 8117288054694580748428)) (node (lf 99517145063557) (lf 972894631594852500) (lf 3408169) (lf 99517145063557))) (node (node (lf 11074084997) (lf 4362477585) (lf 13134568226422340206660) (lf 3285391)) (node (lf 117110136283283) (lf 12953428125) (lf 139654017663150) (lf 117110136283283)) (node (lf 2214846489) (lf 14564253833) (lf 17249067201) (lf 2214846489)) (node (lf 10847144907794660253730) (lf 5973385241) (lf 3522869) (lf 10847144907794660253730))) (node (node (lf 756688309946753156) (lf 3959840803) (lf 1071984270166999238) (lf 3416479)) (node (lf 47832447049751) (lf 69823216705583) (lf 1007715) (lf 47832447049751)) (node (lf 864779649745649808) (lf 6241755205) (lf 3227913) (lf 864779649745649808)) (node (lf 10920940892388331913224) (lf 16846135515) (lf 3522881) (lf 10920940892388331913224))) (node (node (lf 2214731785) (lf 1387137825643986964) (lf 15638241449) (lf 100066832859176)) (node (lf 10330573015638421454856) (lf 1581121) (lf 7986798647) (lf 10330573015638421454856)) (node (lf 55528894275619) (lf 5839151123) (lf 3473689) (lf 55528894275619)) (node (lf 1417261) (lf 6376087639) (lf 3424597) (lf 1417261)))) (node (node (node (lf 10872832132) (lf 35737416622121) (lf 6778806307) (lf 3391845)) (node (lf 29139004497941) (lf 11585104751532957909018) (lf 59930162339885) (lf 139652204838996)) (node (lf 2080595991) (lf 14295801989) (lf 14093884496544902529086) (lf 2080595991)) (node (lf 125906229502117) (lf 103367511432038939215151126) (lf 3162411) (lf 125906229502117))) (node (node (lf 1122313) (lf 106114751733905) (lf 13134568226422339960868) (lf 3441009)) (node (lf 99516071190661) (lf 35738356244535) (lf 7449944113) (lf 99516071190661)) (node (lf 2214830105) (lf 1044949476048404616) (lf 3195139) (lf 2214830105)) (node (lf 127005875314855) (lf 1777879) (lf 3473719) (lf 127005875314855))) (node (node (lf 42334217674757) (lf 12148170915) (lf 1071983720075411622) (lf 3441023)) (node (lf 100615985504407) (lf 96111964126363120197550110) (lf 811059) (lf 100615985504407)) (node (lf 2885984291) (lf 15906513101) (lf 3162383) (lf 2885984291)) (node (lf 1044931881915957384) (lf 6241869909) (lf 3227973) (lf 1044931881915957384))) (node (node (lf 14026940553) (lf 99517749035156) (lf 7315742763) (lf 1376296)) (node (lf 972865490711117960) (lf 1441187619047604256) (lf 2097384) (lf 972865490711117960)) (node (lf 55528894308389) (lf 14698602707) (lf 3244315) (lf 55528894308389)) (node (lf 11068532859376786243596) (lf 8523603999) (lf 3359063) (lf 11068532859376786243596)))) (node (node (node (lf 2483101701) (lf 26941055115281) (lf 15369789603) (lf 3539301)) (node (lf 46732801155093) (lf 12953542837) (lf 1957999) (lf 126459138850916)) (node (lf 12819112095) (lf 1630279) (lf 141304358985967) (lf 12819112095)) (node (lf 8412526040113556504708) (lf 999917878962176150) (lf 3391789) (lf 8412526040113556504708))) (node (node (lf 1188972292932182020) (lf 1466419) (lf 1044961022799544484) (lf 3391859)) (node (lf 117110136283269) (lf 35738356211759) (lf 1657385143260479568) (lf 117110136283269)) (node (lf 4362346513) (lf 181426532859980) (lf 3326211) (lf 4362346513)) (node (lf 1035923583082487970) (lf 14564368537) (lf 3391803) (lf 1035923583082487970))) (node (node (lf 112710479093893) (lf 12282388627) (lf 7047274537) (lf 100065759117336)) (node (lf 118209782210711) (lf 106115691372719) (lf 1859795) (lf 118209782210711)) (node (lf 12013838499) (lf 663629) (lf 3293455) (lf 12013838499)) (node (lf 58827026571307) (lf 6241820701) (lf 3342663) (lf 58827026571307))) (node (node (lf 1812127763) (lf 11437512784544503578646) (lf 109412288176133265261609002) (lf 1474612)) (node (lf 50031738740763) (lf 141300197744817) (lf 17181769944) (lf 50031738740763)) (node (lf 55528894275589) (lf 12544200349672429731860) (lf 3391773) (lf 55528894275589)) (node (lf 7449468971) (lf 122610177982622) (lf 3490135) (lf 7449468971)))) (node (node (node (lf 2483200005) (lf 3288702993) (lf 1876069) (lf 3457383)) (node (lf 46732801122309) (lf 12550840477) (lf 7449927727) (lf 139653412798566)) (node (lf 14966579351) (lf 15436792007) (lf 141304358756543) (lf 14966579351)) (node (lf 30239724216359) (lf 1777753) (lf 3391797) (lf 30239724216359))) (node (node (lf 92919001391241) (lf 3557187603) (lf 108203214782563847118798918) (lf 3449251)) (node (lf 47830433718291) (lf 69823350956063) (lf 1657384043480219696) (lf 47830433718291)) (node (lf 106113677893785) (lf 15705260236) (lf 3514795) (lf 106113677893785)) (node (lf 10920688686960707141640) (lf 6376087579) (lf 3408193) (lf 10920688686960707141640))) (node (node (lf 1433745) (lf 1387137825643986964) (lf 1908967) (lf 1245208)) (node (lf 1253401) (lf 140200551866551) (lf 8523800679) (lf 1253401)) (node (lf 24741763391523) (lf 5839167571) (lf 3277079) (lf 24741763391523)) (node (lf 10994520702001000833058) (lf 121510666338460) (lf 3260747) (lf 10994520702001000833058))) (node (node (lf 12013723795) (lf 104465887019158) (lf 16846282987) (lf 126456051843126)) (node (lf 1286173) (lf 1613893) (lf 8523833403) (lf 1286173)) (node (lf 125905692565667) (lf 117112149942421) (lf 3211559) (lf 125905692565667)) (node (lf 11879702695) (lf 5973352481) (lf 3318163) (lf 11879702695))))) (node (node (node (node (lf 141839281831940) (lf 1450033) (lf 1859683) (lf 3514795)) (node (lf 46730922074131) (lf 34638576050203) (lf 7315693645) (lf 1572928)) (node (lf 1302559) (lf 14295867589) (lf 17114816699) (lf 1302559)) (node (lf 125906229469349) (lf 990910679573102740) (lf 3424553) (lf 125906229469349))) (node (node (lf 13221568645) (lf 106114751783081) (lf 13134568226422340206628) (lf 3342703)) (node (lf 86321931657349) (lf 12148121757) (lf 7449976913) (lf 86321931657349)) (node (lf 4362346527) (lf 15637995657) (lf 17249059008) (lf 4362346527)) (node (lf 10847144912193109418018) (lf 14564384981) (lf 3359031) (lf 10847144912193109418018))) (node (node (lf 1155085) (lf 3959840787) (lf 1071984270166999206) (lf 3359103)) (node (lf 10256777031044749778962) (lf 69823216705567) (lf 1007699) (lf 10256777031044749778962)) (node (lf 864779649611399312) (lf 7315497029) (lf 3178765) (lf 864779649611399312)) (node (lf 792726454291169416) (lf 14967070875) (lf 3547567) (lf 792726454291169416))) (node (node (lf 3288473609) (lf 169328347742228) (lf 15638241449) (lf 116559507521576)) (node (lf 10330573015638421438472) (lf 1441187619047604256) (lf 7986667575) (lf 10330573015638421438472)) (node (lf 29140078370853) (lf 14430150867) (lf 3490073) (lf 29140078370853)) (node (lf 11068262641749675245580) (lf 8523604059) (lf 3473749) (lf 11068262641749675245580)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 6913024035) (lf 3424613)) (node (lf 46731190542357) (lf 11585104749883086422042) (lf 130307900350637) (lf 126458199326806)) (node (lf 4228112411) (lf 15369543813) (lf 14093884496544902398014) (lf 4228112411)) (node (lf 125905692565637) (lf 103367511405016791359471638) (lf 3195179) (lf 125905692565637))) (node (node (lf 22541666164741) (lf 864788446912544936) (lf 128108474179749) (lf 3457393)) (node (lf 117108257235077) (lf 35738356244527) (lf 7449747505) (lf 117108257235077)) (node (lf 4362346525) (lf 1044953874094915720) (lf 3227907) (lf 4362346525)) (node (lf 127005875298467) (lf 14564384921) (lf 3506487) (lf 127005875298467))) (node (node (lf 9887797112474236461060) (lf 12148170899) (lf 1908841) (lf 3473791)) (node (lf 118209782161559) (lf 96114251522628260181950494) (lf 679987) (lf 118209782161559)) (node (lf 2886000675) (lf 14832738501) (lf 3211535) (lf 2886000675)) (node (lf 1044931881915941000) (lf 6241869853) (lf 3211591) (lf 1044931881915941000))) (node (node (lf 14027071633) (lf 1499191) (lf 7449960547) (lf 139649252048936)) (node (lf 32437673631771) (lf 1441187619047604256) (lf 2097368) (lf 32437673631771)) (node (lf 55528088969221) (lf 1744981) (lf 3277083) (lf 55528088969221)) (node (lf 3288719399) (lf 12913288357382577635358) (lf 3408215) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 3288703017) (lf 15772475619) (lf 3359079)) (node (lf 29139004465157) (lf 12953542829) (lf 7449960551) (lf 1867876)) (node (lf 10671579287) (lf 21878194247) (lf 141304358985919) (lf 10671579287)) (node (lf 1368103) (lf 972895731106496662) (lf 3440941) (lf 1368103))) (node (node (lf 92918464454789) (lf 3691421747) (lf 1062975421309026468) (lf 3424627)) (node (lf 7822230220957885309074) (lf 35738356211743) (lf 1657385143260479536) (lf 7822230220957885309074)) (node (lf 106113677910173) (lf 1794253) (lf 3350935) (lf 106113677910173)) (node (lf 1384489) (lf 14564368537) (lf 3277119) (lf 1384489))) (node (node (lf 253969) (lf 12550824099) (lf 7047258153) (lf 116558433779736)) (node (lf 819742003801809042) (lf 106115691372703) (lf 1859763) (lf 819742003801809042)) (node (lf 12013854883) (lf 663569) (lf 3326223) (lf 12013854883)) (node (lf 32438613270563) (lf 6241755165) (lf 3162443) (lf 32438613270563))) (node (node (lf 10134659219) (lf 11437512780695877238806) (lf 16040960235) (lf 102266795671606)) (node (lf 10404368998033204142098) (lf 17248559281) (lf 2056315) (lf 10404368998033204142098)) (node (lf 99517145063587) (lf 12544182333624451366932) (lf 3440925) (lf 99517145063587)) (node (lf 4228243495) (lf 139652943790238) (lf 3539287) (lf 4228243495)))) (node (node (node (lf 4630683653) (lf 35737416572945) (lf 57731139264581) (lf 3506535)) (node (lf 99516071190675) (lf 12550774941) (lf 8523735087) (lf 2080894)) (node (lf 14966841503) (lf 14564253893) (lf 1153061709118554302) (lf 14966841503)) (node (lf 56628003282983) (lf 5973401685) (lf 3424565) (lf 56628003282983))) (node (node (lf 10268844169) (lf 3959873587) (lf 108203214782563847118798886) (lf 3187075)) (node (lf 30238650343447) (lf 34638576148527) (lf 1007735) (lf 30238650343447)) (node (lf 106113677893777) (lf 1679437) (lf 3547567) (lf 106113677893777)) (node (lf 10920940892388331929636) (lf 104576584825608357357961242) (lf 3440961) (lf 10920940892388331929636))) (node (node (lf 11678236816) (lf 169328347856932) (lf 15638257833) (lf 139648178307096)) (node (lf 13745439023113) (lf 140200551833775) (lf 8523800663) (lf 13745439023113)) (node (lf 29139809902627) (lf 6107603027) (lf 3375385) (lf 29139809902627)) (node (lf 10994736874783114616866) (lf 121510666272924) (lf 3342667) (lf 10994736874783114616866))) (node (node (lf 14161207443) (lf 100617260679318) (lf 1941613) (lf 1490998)) (node (lf 10478164982626875818004) (lf 55531042086981) (lf 8255135803) (lf 10478164982626875818004)) (node (lf 125906229436579) (lf 121510599237781) (lf 3227943) (lf 125906229436579)) (node (lf 12819243183) (lf 1585318752055656528) (lf 3375457) (lf 12819243183))))) (node (node (node (node (lf 1204357) (lf 35737416622125) (lf 6913040483) (lf 3539297)) (node (lf 46732801122323) (lf 67624193450011) (lf 7315693613) (lf 139650862661696)) (node (lf 2214846487) (lf 15369609413) (lf 2089087) (lf 2214846487)) (node (lf 125905424130181) (lf 1761367) (lf 3457321) (lf 125905424130181))) (node (node (lf 13221666949) (lf 106114751766697) (lf 13134550210374361710628) (lf 3375473)) (node (lf 99516339658901) (lf 105565599924380) (lf 7449976881) (lf 99516339658901)) (node (lf 18143888220177) (lf 1044953874766020804) (lf 3162371) (lf 18143888220177)) (node (lf 100616656707747) (lf 14564384981) (lf 3408183) (lf 100616656707747))) (node (node (lf 24740957921293) (lf 12282405043) (lf 1044962122311188646) (lf 3383707)) (node (lf 10256777044239291965458) (lf 69823216672815) (lf 1007667) (lf 10256777044239291965458)) (node (lf 1335331) (lf 5167947789) (lf 3195149) (lf 1335331)) (node (lf 1044931881915957412) (lf 9224371956933029675162) (lf 3178821) (lf 1044931881915957412))) (node (node (lf 5435957257) (lf 12148170917) (lf 1908905) (lf 125355600674856)) (node (lf 972861642219094152) (lf 175926223028272) (lf 17248887001) (lf 972861642219094152)) (node (lf 55528357437477) (lf 14698586323) (lf 3522841) (lf 55528357437477)) (node (lf 11068532859376786292772) (lf 8523604055) (lf 3490133) (lf 11068532859376786292772)))) (node (node (node (lf 872488965) (lf 4362477615) (lf 15504023779) (lf 3457381)) (node (lf 29138736029701) (lf 94905178124557991190806554) (lf 130307497500845) (lf 1753174)) (node (lf 4228112407) (lf 125908377182341) (lf 14093884496544365527102) (lf 4228112407)) (node (lf 125906229436549) (lf 119311441649815) (lf 3309867) (lf 125906229436549))) (node (node (lf 22541666230281) (lf 797232803100295312) (lf 1062977070778040516) (lf 3482023)) (node (lf 117110136316053) (lf 35738356244511) (lf 7315529777) (lf 117110136316053)) (node (lf 2214797329) (lf 1044953874766020744) (lf 3252619) (lf 2214797329)) (node (lf 127005875364007) (lf 14564384921) (lf 3522871) (lf 127005875364007))) (node (node (lf 9887797121270329483268) (lf 12550856883) (lf 7047274597) (lf 3539327)) (node (lf 100615985488019) (lf 106115691405495) (lf 13651140118577370775602) (lf 100615985488019)) (node (lf 6644129827) (lf 15906611405) (lf 3244303) (lf 6644129827)) (node (lf 1400875) (lf 51133398294557) (lf 3227975) (lf 1400875))) (node (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 8255299691) (lf 1409068)) (node (lf 32437539397651) (lf 175926222913568) (lf 1900760) (lf 32437539397651)) (node (lf 29140078338053) (lf 51132995624981) (lf 3326235) (lf 29140078338053)) (node (lf 4228259887) (lf 140202699612375) (lf 3424599) (lf 4228259887)))) (node (node (node (lf 2483134469) (lf 35737416605713) (lf 15772442787) (lf 3408231)) (node (lf 46731190509573) (lf 12953542813) (lf 8523735147) (lf 139653278580836)) (node (lf 14966579355) (lf 21878325319) (lf 141304358887647) (lf 14966579355)) (node (lf 30239321546787) (lf 999917878962077846) (lf 3457325) (lf 30239321546787))) (node (node (lf 10268778629) (lf 3959857203) (lf 1062977070777794724) (lf 3539315)) (node (lf 1237015) (lf 69823350956087) (lf 1657385143260282928) (lf 1237015)) (node (lf 106113677910169) (lf 1925325) (lf 3449251) (lf 106113677910169)) (node (lf 22542605918217) (lf 1777817) (lf 3350935) (lf 22542605918217))) (node (node (lf 148437157003280) (lf 12550824083) (lf 15638257893) (lf 117657945423896)) (node (lf 963857191877664914) (lf 140200686117047) (lf 1728691) (lf 963857191877664914)) (node (lf 15235080355) (lf 14027423888) (lf 3211543) (lf 15235080355)) (node (lf 58826892337187) (lf 51132995575837) (lf 3195211) (lf 58826892337187))) (node (node (lf 12013707411) (lf 11437512784544503480342) (lf 15906726115) (lf 116560447045686)) (node (lf 10404369013426501148690) (lf 17248559265) (lf 8523833451) (lf 10404369013426501148690)) (node (lf 125905424130211) (lf 12544200348022960848916) (lf 3522845) (lf 125905424130211)) (node (lf 7449468967) (lf 6376103969) (lf 3539291) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 4362477609) (lf 57731139018789) (lf 3539303)) (node (lf 117108257235091) (lf 12953493677) (lf 13503584176538450182190) (lf 117108257235091)) (node (lf 1318945) (lf 15637995717) (lf 1153061709118423230) (lf 1318945)) (node (lf 56628540153895) (lf 48934106603545) (lf 3473717) (lf 56628540153895))) (node (node (lf 11342585993) (lf 3691405347) (lf 108202919607636519910162470) (lf 3219847)) (node (lf 47830836387863) (lf 34638576148511) (lf 974931) (lf 47830836387863)) (node (lf 106113677861009) (lf 5436448837) (lf 3178761) (lf 106113677861009)) (node (lf 10920940888539839889416) (lf 14967087323) (lf 3473729) (lf 10920940888539839889416))) (node (node (lf 1187857) (lf 169328347856916) (lf 15638257833) (lf 1277980)) (node (lf 10330573015638421454868) (lf 140200551833759) (lf 8523800631) (lf 10330573015638421454868)) (node (lf 55528088969251) (lf 5704933395) (lf 3408153) (lf 55528088969251)) (node (lf 10994736881380318601250) (lf 121510263619740) (lf 3375445) (lf 10994736881380318601250))) (node (node (lf 1220629) (lf 104465886920854) (lf 7315742821) (lf 139650191573046)) (node (lf 10478164982626875768844) (lf 55531042021381) (lf 13946306040904549089338) (lf 10478164982626875768844)) (node (lf 99517413531813) (lf 990910679573217476) (lf 3309863) (lf 99517413531813)) (node (lf 12819226791) (lf 1585318752055656480) (lf 3408225) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffa34fc21905cd 0x100a350c3cd07c6 0x9ca1eac35307aa 0xfa415a838b099a) (w 0x126c21e46a38186 0x132c13841a18342 0x166a352c19f087a 0x14dc2ce46a78c86)) (q (w 0x14b431c85d88b3b 0x1782354c0050666 0x1ab62dd86ab8c86 0x97a2e1c53d0b85) (w 0x18bc30746af846a 0x1ac6212859f0c1f 0x14296c52f0a59 0x13c07785490a5f))) (q (q (w 0x1ad607f80fd0d67 0x15c295863f0a99 0x3bc07686b7800a 0x12607f80fd0092) (w 0x64235cc63b0b79 0x169235dc0070012 0x1afe2dc86bd8c8e 0x13b2360c6470c29)) (q (w 0x190c2dd46c3876a 0x1b1e11b825e8d8b 0x97229dc53b0bcd 0x1ab41b945e782d6) (w 0x1b260b8825c8d5b 0x1552365c16504b9 0x174c29ac0570a6a 0x152c31e853e8aab)))) (q (q (q (w 0x133a29fc0570066 0xda41c046cd8c62 0x14ec2d0409f813e 0x166c321855e8d9f) (w 0x1b461b283908b37 0x16e22d1c53d0b45 0xd9c26c46d38c8e 0x1b5e31d85ee8dab)) (q (w 0x1b6e1c586d98c96 0x112420a82030945 0x91c0d58279088e 0x16a631d85a88dbb) (w 0x4a417746df8c96 0x1b8e1f383fe8dc3 0x45608a807901a9 0x1912372c24704f5))) (q (q (w 0x14f42d746e78c8e 0x186631d86188b5f 0x189a369c6d30c89 0x190c2ff46e98dce) (w 0x1bb61da84ee8dd7 0x10b6273842d0705 0x1704301c6050c05 0x1bc622b84ea8ddf)) (q (w 0x35a379c5c305dd 0x1bd613c827d0232 0xccc2a6863f0bad 0x126c24a86f780ae) (w 0x1694323855c8df3 0x143237dc0df0b4b 0x191c31346fd8582 0x2dc37d82748dff))))) (q (q (q (q (w 0x1c0622b84e88df7 0x13ca381c3b709e5 0x18ec30644f388c2 0x1c161ad84ce8c1b) (w 0x1632362c6c50ae5 0x1a9c2dd458d8c7e 0x1c2623084ee8e0f 0x164a2f0c6eb0bc1)) (q (w 0x18fc2b445938c86 0x1bae18c84468ad3 0xdd2385c3b70e11 0xedc277470d86b6) (w 0x14de29b86008e1f 0xcbc19683490621 0x1c4623384ee8623 0x190c3054713876e))) (q (q (w 0x17238ac6290c17 0x18bc2cb4717844a 0x15de29e85768b2f 0x17238cc5390b3d) (w 0xb4c13f41138226 0xc24219471b8352 0xbd617a84ea8e3b 0x119c38fc3b109dd)) (q (w 0x1c8e18c83948e43 0x992392c2df04f5 0x15ca393c2ef0e0e 0x103c21745738c86) (w 0x1cae38382ee8e53 0xdd2396c6cf04c5 0xb3c13d472f8d9e 0x185637f86148e63)))) (q (q (q (w 0x7940f5846b03bd 0x1c0e23387028dff 0x1432399c2db04f5 0x141434e473587ce) (w 0x175e2eb83328e6f 0xe6239cc4130861 0x126425943998632 0x137c16082728967)) (q (w 0x178e31d85e28e77 0x1cf626084c70a19 0x143a39fc4fb0511 0xe2a287c511097a) (w 0x1640a2451186b6 0x134c22341418282 0x14aa0a2c3190e46 0x8dc12e47418c7e))) (q (q (w 0x12641f3850e8e87 0x14a42ea83328e8b 0x11ee23d84d88a53 0x191632286470b31) (w 0x103c18484590865 0x154431185b48e8f 0xb3602b82cd0b6b 0x9922f5c6470bd5)) (q (w 0x18f42a247498126 0xd54199804d0baa 0x67c0de45d586a6 0x67c138474b88a2) (w 0x116c0a2474d89c6 0xc6422c8446828b 0x33413e474f881e 0x1d4e11b86ca8ea3)))))) (q (q (q (q (q (w 0xb943aac6b90ac1 0x2dc154875781be 0x15923acc27d04f2 0x14c42ed45658c0a) (w 0x69c13c45318666 0x1d6e04983748bb7 0xbba3aec0cd04f5 0x118c275475f825a)) (q (w 0x1d8e10f82ee8ec3 0x13b23b2c3b709d9 0x13241ba47678756 0x121c2124769884e) (w 0xebc277476b880e 0xe8c09880de8edb 0x1dc61fb80de8edf 0x18c23b9c0cd0729))) (q (q (w 0xdd438285df0c8e 0x18c6203835b09c2 0xba2382c60b0b05 0x176419947758252) (w 0x1ae635c85848bb3 0x1612377c6ef0805 0x1ae40e145858c76 0x1de60d582788eef)) (q (w 0x87c1e986ad05dd 0x14e629c85868d5b 0x1d323bdc45b09d1 0x10ea3bec5bd0b52) (w 0x166c072477f880e 0x96e11b816b04b6 0x15a3c0c3b106fd 0x14f42b3454d8a9a)))) (q (q (q (w 0x158631d85608a7b 0x159e06084e504e5 0x161a0d3c1a70de9 0x13341b945878e32) (w 0x9823c1c2610e33 0x1e1e0b58785846a 0x1e2605e80b90d6d 0xdca3c5c23504b9)) (q (w 0x1254354478d898a 0x119c020832c8f1f 0x19425d4791876e 0x135c1c1479386aa) (w 0x7fc089479584d6 0x9d2089c27d04f6 0x166c12f4797846a 0x1c14212459b81ca))) (q (q (w 0x1c1620384510e96 0x1e66071875505dd 0x1e6e0b584550385 0x166a3cec52509d9) (w 0xba22cdc3a30126 0xcca3cfc5670d7e 0x1b3c1b943338bba 0x139433f45dd84be)) (q (w 0x138c33f46cf8d22 0xdac1fa467f8d36 0x17ba1fac395072e 0x4ac1c583ff0a6e) (w 0x18e42a145378182 0x17be02081ca8a87 0x122e5c6390b95 0xe22293c63d0a4e))))) (q (q (q (q (w 0x98a3d0c36107c6 0xfc0e547a3846e 0x2dc1f083928f4b 0xf7c19a83da8f4f) (w 0xf7e1ad838c87b7 0x3a23d4c4bf06e5 0xb7c02e47ab819a 0x135c13e42df85ba)) (q (w 0x1c5e11587168f5b 0x1723d7c2350d95 0xe42169c2d505a6 0xdca1dfc3c1077e) (w 0x161c0de43c186b6 0x8d43a647b184c2 0x154631185508f67 0xe5a2dac5b500ad))) (q (q (w 0x1c6412f46238632 0x34e069827a8e33 0x1ed607a800303b9 0x3d4002852d0ad5) (w 0x15ae32386cc8a5b 0x1092366c22900b9 0x191c2d847b78996 0x14ae29580048b63)) (q (w 0x155a165c5b50595 0x15a2abc0050e82 0x3041c545518aa2 0xc6422145b586b6) (w 0x1ee6203843c8e83 0x8f439d47bb8932 0x5161d581448e77 0x16d20d0c4e30341)))) (q (q (q (w 0x139435145b5873e 0x1629980048d47 0x15a299c54f00ad 0x154c02b454b8a96) (w 0xef62fb83bc80af 0x133a239c62108e5 0x18d4267454f8c66 0x133e31b84ce8aa7)) (q (w 0x11ca27fc64109fd 0x18bc30d44738c8e 0x186e317862c8bef 0x16ca2f9c6050be5) (w 0x190c2a745b38c86 0x154e31d85528a9f 0x15e22c4c5c50b11 0x18f42c545798c7a))) (q (q (w 0x152e31e854a8b17 0x17222a3c63f0a8d 0x18fc29545c58c7e 0x172631f85d68a57) (w 0x15622e7c6390b9d 0x18e42be45598c72 0x17462fd85d08afb 0x15ba02bc5fb00ad)) (q (w 0x16dc002456f8b6e 0x16d627285b4800b 0x1ba2dbc23504e1 0x8ec29745d7806a) (w 0x1a9c2d345fb8472 0x128625084428c0b 0x74413884bd0511 0x9c2310c23d0336))))))) (q (q (q (q (q (q (w 0x6540a2462d89be 0x1d540724145816e 0x9c425f86ac8c5f 0x79a319c129011a) (w 0x17640b381d30906 0xdd41eb83cf0606 0x171c31984cd06e6 0x1e2429785270336)) (q (w 0x74e05c8211011a 0x74c11f81970c65 0x1aac2c985b90d7a 0x394017802d0b76) (w 0xbbc2de856101be 0x74e04681290422 0x74e0e982ab0d01 0xe321e7c1670ed5))) (q (q (w 0x1e221c6c5ad0be6 0x11c02443d7832e 0x1884024c0ff032e 0x1af42d8857304e2) (w 0x120e11e855d0abe 0x14340ea83bb0a59 0x137c27d873f0516 0x12413a4621847a)) (q (w 0x120c35e8573057a 0x30406f855d0abe 0x1a3c1e9812b09ca 0xe6c32f808d0756) (w 0xf5a024c681047a 0xf4c1e043d78336 0xf5c3d482708907 0x37c016802f07a6)))) (q (q (q (w 0xdd2319c08d01ca 0xcb439182fb06b2 0x39406f802b016e 0x18de1d186358632) (w 0x9c231cc3ab0d1d 0x137c11e873b07ae 0x844173463b8582 0x18fe26983908c7b)) (q (w 0x110a320c3530ded 0xeac31b464389a6 0x1d34347869908b6 0x1af435585610ace) (w 0x1dd42dc85bb0b7a 0xa9432f8129011a 0x1a24155823d0cb6 0x13a61d584e88c6f))) (q (q (w 0x1ab634c864788b6 0x1c8e2b3874d0d1e 0x15631080550c75 0xe5c1ca85170c85) (w 0xac3a783108c43 0x2dc13780e3032a 0x24402a869d0c42 0x116c18c8635010a)) (q (w 0x1d3434c868f0d12 0x4c41d1823d0ace 0x1aac37385b10d12 0x1af42de85610b76) (w 0x18d6155863d0b72 0x15639d80b900a9 0xac0298357065d 0x354071810300b2))))) (q (q (q (q (w 0xc6431080b7022a 0x1a7409883a308b6 0x1c00680b100aa 0x1a24136877b0c6a) (w 0x16f42b086e70b62 0x159c3a686990d1e 0x8f431e85b90d7a 0xeac07d865b0556)) (q (w 0x16e435e85670d1e 0x196c155823d0c7a 0x197c1d181d280a7 0x19cc31b866f00a6) (w 0x14e344865b0d02 0x16ec02ac21f05cd 0x4c417440b98d4e 0x97c35385bb03a7))) (q (q (w 0x18de11a80930c6b 0x1c9a321c09304bd 0x1dae10881650262 0x24c15580b90d8d) (w 0x14c344865b0d02 0x9c436f850a80a7 0x2e626f819b093a 0x142c1dd84710f69)) (q (w 0x192c145873f0a1a 0x13ec2d385a90b66 0x1ea61af83728eeb 0x18ce1d1812b0c65) (w 0x11e109804703d5 0x39406f802f0f11 0xfac1aa86f68427 0xf94325850b092e)))) (q (q (q (w 0xf541ff84030b52 0x15742ef85fd0c66 0x4ac05c83a309be 0x4bc072463387a6) (w 0xfac37b47b5805e 0x3d414747bd87ca 0x15442c7856d03ba 0x1814130428f80ae)) (q (w 0x163c2b687748f7f 0x14341f580570aa2 0x1594319864b0f6a 0x137c2d686bd0b52) (w 0xb0427d80b90746 0x51434c456d847a 0x1d3439d82710d1e 0x8f42b681458ace))) (q (q (w 0x148c34e82c109be 0xeac277456d8d0a 0xd4c25d844d0eeb 0x125c34787bd0912) (w 0x1ed4286850b07ce 0x16a430d85650c96 0x51410a85ab0b5a 0x2e41d184df0ada)) (q (w 0x148c34e82c109f6 0x1ea22b6c685047a 0x125c109828f07ee 0x5740b483eb07ca) (w 0x9843da850d0a16 0x1aac2b286330c96 0x1af42d486a70b66 0xe8c26f85a70b5a)))))) (q (q (q (q (q (w 0x8f416084fb0172 0x8f40a240b98126 0x1d4a0a2c2c109be 0x5142d380b90d4e) (w 0x23432f40b98d3a 0x2e433982a10ada 0x197a05cc6850a46 0x5a604681458542)) (q (w 0xa7c15080490cdd 0x126342867309da 0xdca147c3ab09e5 0x3041fbc5b50ee2) (w 0x1a54147868f06b6 0x15942f9826102d6 0x169c2d686a70d56 0x1c8c2b6c3a30126))) (q (q (w 0x67c20384408b57 0x1154323869909c6 0xc541d584f30d2a 0x15943da85330b9e) (w 0x9842cc85a10d82 0x13ce1c383a30126 0x13cc0b5828f0d29 0x159429d83f6851f)) (q (w 0xe8c2cc85a10bd6 0x111a1fbc0c106b6 0x115c2078433063a 0x5640b586950e02) (w 0x67c34c83f704c2 0x13940608275032a 0xafc15e828f0d1e 0x24c11e856d0b56)))) (q (q (q (w 0xa3e340865b0d12 0xaf629985cf062d 0x1a0405c828f0091 0x12602986890cb6) (w 0x14e26d84990a15 0xeac05cc45b09dd 0x13ce26e8734851f 0xac417386d300a5)) (q (w 0xf44199456d89f6 0x118427545ab8796 0x101417d84268b67 0x191e23087748c67) (w 0x13ca369c4fb00a5 0x115c218470189f6 0x7fc0d94723881e 0x2341e983728e6b))) (q (q (w 0x1c5425a47718746 0x7fc0a881b28eeb 0x17ac2ae47a984fa 0x1f0e30183fe8f83) (w 0x9f408c807501ad 0x2dc07047c584f2 0x654135827d00fe 0x91c0e181c102b2)) (q (w 0x1f2609882ee8f8f 0xac427947cb843e 0x114421247cd89f6 0x16ec3e447cf880e) (w 0x167a363c6c70d4e 0x98421d87d18bee 0x173e2e785fb062a 0x1f4e18984930885))))) (q (q (q (q (w 0x101c24c84db0b9d 0x15262e585488b9f 0x1340ec85290a89 0x1d6a294c1eb03ce) (w 0x168c29d8261099a 0x1f5621386130c22 0x12d23ebc70704b9 0x65422246e98dd2)) (q (w 0x1f6621281bd080a 0x1f6e0f5804500dd 0xdca3eec2c50a19 0x10923efc35d0796) (w 0x1422204c47f0812 0x6923f0c49909b6 0x101c205849d0afa 0x109425a82fd0bb2))) (q (q (w 0x186c3ef87690812 0x16842cf853b0c1e 0x5ac22a82610f62 0xf4423686f68afb) (w 0x133c28482c50586 0x137438083e706e6 0xb163ef84fb06b6 0xb14267c6470d1d)) (q (w 0x159429d87b50fc7 0x16642d085a30dce 0x1f961d182370126 0x11f42be86950c86) (w 0x1a0433982370126 0x1f9e344865b0746 0x1fa61d580b90d31 0x1764347802d0b9e)))) (q (q (q (w 0x1ed43ef82c50f36 0x1b9c2b2853b0a72 0x16642d0859f0b46 0x15f4130848508fe) (w 0x8dc049816b08aa 0xf9c267457d8746 0x10141ad854e899f 0x118432384310d1e)) (q (w 0x133c28444058c92 0x1a6424c84db080a 0x1f9413081590e46 0x24c3f3857d0d2a) (w 0x19cc11b865b0d12 0xfd2202c68109f6 0x48c18c80df016e 0x173c29a8699020a))) (q (q (w 0xbfc2ec83330756 0x1da4204868f05fa 0x14ec30782c50fbe 0x167c2d186e70aca) (w 0x115413085990b42 0x141c11b809302d6 0x14ec3f141058746 0x16642d085a30dce)) (q (w 0x190c1d182370126 0x83411081050d2a 0x8dc32d8689080a 0x1b1a202c6810ce6) (w 0x148c218c685043e 0x24c34084050d3a 0x101632d86890ce6 0x1ec4347819d0d59)))))))) (q (q (q (q (q (q (q (w 0x5ac22a8105058a 0x159429d86950f6a 0x16842d187e50dce 0xe8c11b80930b32) (w 0xb1611b8642833b 0xb12267c5b30d29 0x41434a419d833a 0xaa436986990de2)) (q (w 0x814106822105f2 0xb142cc86e7033a 0xeac08d80d6820b 0x1ec26884ed0a3e) (w 0x1ec40ca827f04f2 0x814267816b08aa 0x41434e82d705f2 0x10c411b865b0126))) (q (q (w 0x1a243398093080a 0x1ee33e86810cb6 0x1a64082c28f0d1d 0x67627d86d309e6) (w 0x59c202c29f0cdd 0x91c17882788863 0x2dc15486e4899f 0x17ac3738511033a)) (q (w 0x1ef2268c3e709ba 0x142424283550586 0x102421284b9033a 0x17dc30586270c9a) (w 0x65421e86170d82 0x126426d8407099e 0xeac277845b0d32 0x1dc40a2419d89f6)))) (q (q (q (w 0x1a3c1ad84d10bbe 0x10c432d83a3033a 0x17f41ff419d88aa 0x191c34783e709a2) (w 0xa8432f812b07a6 0x196c1d1819d0d2a 0x1a120cec5070a4a 0x147e33784b9853e)) (q (w 0x6760ce8215043e 0x3f41ea86b301fd 0x19bc152865f07a6 0x6540de816702be) (w 0x16ec2b982470eb2 0xbc01685c10c06 0xe8c2b084550f8e 0x4c417785bd0b0a))) (q (q (w 0x8b4037457d843e 0xb7416f8351008a 0x121c13c84bb03d6 0xa940de866f032a) (w 0x234135865f02b2 0x1f1c015857d00fe 0x164c1d1824708aa 0x16f42c285610b76)) (q (w 0x4c417785bf0c36 0x1f6a037c685043e 0x62c23e866f045a 0xc8418e8433085e) (w 0x114c34c840f0886 0x8b6342821f037a 0x2c421984130015 0xdd432f82fb0142))))) (q (q (q (q (w 0x56413583a30ee2 0xb7428c82df045a 0x65405b802b0dca 0x91c3ac876f01ca) (w 0x148c3428131043e 0xd6c23084ef0746 0xc7634a86470d1e 0xf1c02884110675)) (q (w 0x1e403e810309b2 0x9f428a851b05be 0x144c116405184f2 0x33c03e805d09b2) (w 0x103c0dd802b048e 0x87c0de84530d32 0x8b416f40798d0a 0x6bc03c86e50a32))) (q (q (w 0x6f401584530d32 0x2c02881950376 0x197c0ac818f02fa 0xc7403f808d04d6) (w 0x1bc34a846109de 0x164c35585610b0a 0x4c417785bb0b7a 0x1a742918685043e)) (q (w 0x146123865b033a 0xbfc12182450d51 0x1f7c204854f05fa 0x177c304864906ea) (w 0xd6c1f384d10a12 0x1a3c24c84db080e 0x113422d83ab0d32 0x1e621884fb0736)))) (q (q (q (w 0x1e4081c4610d29 0x1e60b484ed09d6 0xeac0d9800901ad 0xa7c117805908b6) (w 0x1b9417c827903f6 0x196c03c869d05ae 0x14427584ed048e 0x116c34c40798d12)) (q (w 0x67610f856d02d3 0x1a74230806f0d29 0x13ac03c8685033a 0x196c344807b00a2) (w 0x126024867d0d02 0x192a028c4850bb1 0x124335406f8aa6 0x10ac17e85c88093))) (q (q (w 0xbfc29540798812 0x1274285407b86ea 0x1f720cec4fb0586 0x31a0d7c4fb07d6) (w 0xab417341fb8aae 0xd0c1ba420b8416 0xf441fe422d86e6 0xcfc1bc422f86a6)) (q (w 0xf2c1ff42458682 0x6f400981c0853f 0xbe609682e885af 0x153218ec15f0849) (w 0x9ea190c2c9058e 0x12042e4433f816e 0xbc09380e48683 0xd7c0428374824f)))))) (q (q (q (q (q (w 0x11fc2108333000a 0x12142e44005890a 0x9ca03cc40900f2 0x5b40e142bf857e) (w 0xf5c1394343805a 0xdac26c427384e2 0xc76205831c87af 0xa2a205c24d0015)) (q (w 0x8f43a6410b8216 0xbfc0b687688823 0xafa218c60b0d56 0x79215fc23d017a) (w 0x4441ff415b82b6 0x148c2754107820e 0x1c0436f85668223 0x1be2268c2c1047a))) (q (q (w 0x12ec25a835506a6 0x3b409080fc8977 0x4861cf83c081db 0x9aa289c21f0dc1) (w 0xe7c3864515848e 0x2c6058800a8a9f 0xcca2a9c5f30b59 0xa2c23580f50ade)) (q (w 0x3d614580730512 0x110c0d8c2010361 0x5640dd4333888e 0x1fc13e8515032a) (w 0x91c07180e5016e 0xe243e985088377 0x110e26e85eb0dce 0x11ae26e83e70a11)))) (q (q (q (w 0xe0a2abc5610c01 0x15b6184843309a6 0x59c10a84870e09 0x2fc05d86b68adf) (w 0x15f6123827c8177 0x226016808901c9 0x19aa2d9c1210c71 0x30431c45cf88ce)) (q (w 0x91c33e862781be 0x3ec03f8077016a 0x17a429e865b0256 0x14f40958626816b) (w 0x16ca313c3a30bd2 0x2ea31cc5ff0d56 0x10f40d9849b028e 0x9ec13e819503fe))) (q (q (w 0x14f406f8089016e 0x177c2f480b50d82 0x1a3c20385b309c2 0x11841d586990d2a) (w 0x1134201835508b6 0x19ac31c83a306da 0x1fc09583d308ce 0x1a842ec40b58cb6)) (q (w 0x5ac13084090bf6 0x1ea437246a186a6 0x1a8433982470a2a 0x183c06f8089016e) (w 0x17a42f285a30a7a 0xeac34a868f0b66 0x18e4201845b08c2 0x36c233866b016a))))) (q (q (q (q (w 0x4ac1d1808d089a 0x189c2d940b587a6 0x2d433e83d3011a 0x2f42aa8314816b) (w 0x110406f81270182 0x17a4360853d0342 0x49e0cf84e30bbe 0xf8422087c30c39)) (q (w 0x101c1ca83930626 0x1a3c37d819f09c6 0x1dc40908359099a 0x101c271819f024e) (w 0x119c335845b0d32 0xf4c05a83a3089a 0x40e081808d0256 0x180c06f87a707fd))) (q (q (w 0x2d427641278aca 0x10ec0cc878e8aab 0x57c03c443b8882 0x10ec18a85cd0a56) (w 0x10ee20382ff05fa 0x16ce242847f0d51 0x109c211816d02be 0x49c30e86110876)) (q (w 0xd741af835b0d1e 0x101c1d18359097e 0x6dc252843c8877 0x129620384270846) (w 0x11041c981950f59 0xbec19483130636 0xd440158407094a 0x135c39980488653)))) (q (q (q (w 0x1a3c29183930282 0xca426d84e10d3a 0x3ec1ed80db0aaa 0x177c36081b506da) (w 0x100c07285e50c1e 0x17a429e80df016e 0x178c30083ff07c2 0xf4c046843b0ee2)) (q (w 0x116c34c812b0746 0x40c33e84610d2a 0x2d62e7844d016a 0x1532081c16b0fa9) (w 0x3fc086804f0a8e 0x1cbc130404f81fa 0x40c26584c9021b 0x93c398410382d6))) (q (q (w 0x159c2a985b48653 0x4c00a810c8877 0x5ce0b98260821b 0x1aac130801f0eb5) (w 0x434072855f0d4e 0x4c31744a5811e 0x23e047872705de 0xb122a9c3a70da1)) (q (w 0x166a2aac2e90e0e 0x47c075459b8262 0x179609282e88b9f 0xc3c0054627856a) (w 0x18be1848382861f 0xbba31cc3b10705 0x92c18746a18eee 0xc3e1358795049a))))))) (q (q (q (q (q (q (w 0x13b20e0c6b90381 0x1ba423546ad8762 0x1d3435f82ec8d67 0x1b1e18487808d73) (w 0x69a368c12b01bd 0x6843c446d38496 0xe2c3e080de8343 0x40e04981028dbf)) (q (w 0x1e1a370c5f30b41 0x382378c09307ee 0x11aa2d2c2750b4a 0x8d42f346f9898a) (w 0x1bee24384b48bcf 0x264177870704bd 0x11742754701825a 0x24c1fb86428e0b))) (q (q (w 0x119c275470d846a 0xcce0a883328e5f 0x1cc61c584c509e5 0xe2a3b4c16b0f9d) (w 0x3041d08567099a 0x19061aa86408eef 0x14223c0c30b06fd 0x94073478f89f2)) (q (w 0x1bda012c0ad0706 0xd941bf44f989f2 0x14623f80508f2b 0xbba23fc4f709f1) (w 0x151402644f98446 0xeac18d45458a96 0x2dc36d850e8f37 0x1b6e13c827d0552)))) (q (q (q (w 0x34a2f0c5e107fd 0xe541fa84d7023a 0x192c39843f5872e 0x16a62d685a90be6) (w 0xe4408d807501a9 0x148c27640d5872a 0x94c128800a8237 0x1cc622787ba872b)) (q (w 0x113c26d84990efd 0x135c28d827a8eff 0xe5e0668773072e 0xb823b9c3ab0e21) (w 0x1122170c5190406 0x113c21247a788ba 0x1eb61d883808f53 0x1eee24e84970ded))) (q (q (w 0x1ef622a816b0379 0x97a3dbc7b704b9 0x14cc29585fb0106 0x148c36140838a9a) (w 0x87409982ee8f87 0x115e22b84ee843b 0x189c15981330ded 0x13ba3e3c2e705de)) (q (w 0x1264374446388c6 0x24429546e980a6 0x6dc07047cf810a 0x66c0cb86b68fa7) (w 0x19c03184008d6f 0x1d3c0d887408fab 0x5ac21541b1881e 0x97426584268fb7))))) (q (q (q (q (w 0x7c40f6843c8fbb 0x1f8e06580e883e3 0x149e29385c70601 0x1743f2c0cb04fd) (w 0x1f9e115822505a6 0xdd23f5c4990879 0x16210800506ba 0x9d2210c4c90845)) (q (w 0x140c1eb44238fa6 0x1f4e22e84ee87af 0xa9a3f6c5250e09 0x14540bf87ed05b6) (w 0x1c14267827900ea 0x133e0d5824704fa 0x91c22e870f0de9 0x146436e47ed8356))) (q (q (w 0x133c3f6838f0f4e 0x6ac123827d04f2 0xe3e22e84ef0e0a 0x105413c85190945) (w 0x16411844cf89aa 0xbcc00582e10302 0x128a118c251049e 0x9f403e84cf08f6)) (q (w 0x94c13c82030a32 0x1b32170c1ab0e0a 0x7240e5819303fa 0x1e9c2228323081e) (w 0x9f413c811905c2 0x6ac003800904a6 0x1e1c7845d09de 0x111426a83b70de9)))) (q (q (q (w 0x133a08cc1ab08ba 0x1bd20c9c7050356 0xedc0e481cb0462 0x80c0c984470646) (w 0x13bc08c87050356 0x22c32a411988ba 0x120c34741938132 0x98c2d0853b0d12)) (q (w 0x56432f86730326 0xc8c1db87210392 0x9e426a8233088e 0xe3c14780070232) (w 0x6ac22e84ef0736 0x9440d6827c800f 0x190425684728233 0x119c02081cc8327))) (q (q (w 0x7f6067827a8393 0x80e203844f0879 0x17cc32586f90715 0x1264101861d0c32) (w 0xf4c29b423187ce 0xb4c0fe805c84c7 0x136c39841fd84a6 0xc8e20387a885c3)) (q (w 0x15341c7c3eb0a19 0x1442190c4df0642 0x28c005443d8bd6 0x94c00543818702) (w 0x9ec1548744888b 0x8c430c80b70c96 0x8c624c84dd0406 0x8c424c81950db5)))))) (q (q (q (q (q (w 0x1a12118c4e107ce 0x8c2239c66f0432 0xd6c131423186b6 0xd2e1a5835684c7) (w 0x11ee01c81870399 0x120e22784990d65 0x9e40e5803f05a5 0xd44015832a895b)) (q (w 0x58429744cf85f6 0x14de0d5827c8a33 0xcae01c830d0655 0x176a2f9c6150969) (w 0x6040e645db84a2 0x69a01ac229006a 0x8c0e5418184a2 0xb7413c41a7838e))) (q (q (w 0x28413541c78352 0x94c06b41cd849a 0x606004818081af 0x8a60b884870645) (w 0x185613c84d70721 0x93c0d482d904f1 0xb4c069805c85b3 0x8a438a84b28c33)) (q (w 0x135430c44b3890e 0x160b180048c33 0x13540d5845f0959 0x58e0d5845f0dd6) (w 0x111c11582250c31 0x117c0d5831902c6 0xb3c127827882c7 0x10ee1f3843a895b)))) (q (q (q (w 0x3a20c9c4af0325 0x16602c803b01b2 0x36606083a10da1 0x12be177802b0b9d) (w 0x97203ac07501d1 0x161e0de84d58b0e 0x8d404987bf04e9 0x114c10f81bc8b9f)) (q (w 0x105620a84a08c33 0xcaa23dc46508f5 0x11640d8432b88ca 0x12860da80488363) (w 0x43230ec0090da5 0x138c352410d8136 0x195627287768c83 0x98e27283a304c5))) (q (q (w 0x10ba118c39d0461 0x1f44220442f89a6 0x101c271819f0f0e 0x624005444188a2) (w 0x156c06346a582f2 0x1aac3c140c78aa2 0x4bc01780e28ab7 0x102e125840a8d67)) (q (w 0x692366c4990ee9 0x1413041a58af6 0x18b2002c09302e6 0x87c16b41738582) (w 0x179a16bc54d0a56 0x1c9a295c2e70e0e 0x19a22bdc08b0252 0x1a4a316c667089e))))) (q (q (q (q (w 0x18b6316845508a6 0x159a333c48f0675 0x123433346d3846a 0x1b6e0d682788ccf) (w 0x9be13b84c104dd 0x9de349816b0ce1 0x67c11a84d50c31 0x19c6366832289ab)) (q (w 0x1a3a349c10f01bd 0x113c3ba46cd8ee6 0x153236ec4870452 0x81e2e48207042e) (w 0x5ca10bc16b037d 0x67c1374173847a 0xc42a185328dd7 0x1be615582f88063))) (q (q (w 0x2a38ac45b09d5 0x5f40c7873186d2 0xed4387830f085a 0xdc075430f815e) (w 0x13143f0442d814a 0x1dde1f385108eeb 0x13e23c1c3b10ad9 0xf9c2d444f98266)) (q (w 0x1bb622e86ec8b53 0x1e9e1d883090709 0x1ea626087d705dd 0x1ea23dfc45b0e3d) (w 0x115421247d1843e 0x41626e81048faf 0x1a623f6c4db0d32 0x1cac32147bf8f7e)))) (q (q (q (w 0x1a3a3f7c2190e57 0x24c3b747f189ba 0x19f4272868e8fe7 0x1ac6358825c8feb) (w 0x1fde184842f0d8d 0x1ea610f816b0f51 0x87c39547f98d2a 0x19ac26081310d12)) (q (w 0x95e12b800a8e57 0x1a623fdc4e10d1d 0x138433c47fd89c2 0x1ff63fe868e8fff) (w 0x200633d84e50d19 0x1ffe40084e30ffd 0xbbc08781ef0a7d 0x1dbc25282e909f2))) (q (q (w 0x12fc09883a30b36 0x16f42d085650126 0x129626086430b3a 0x12fe34c84e30cf9) (w 0x1a72400c2190f91 0x4c43fc47ed8fda 0x1fb429186850cd6 0x1fe6344871f08c2)) (q (w 0x1fb4291872b0d09 0x1a42395c7f906da 0x1c84395469189c2 0x1a140da84a48ff3) (w 0x1a2439587ed0a46 0x1a4434d44a58ff2 0x1a6e25287148d23 0x129427683ab0ff9))))))))) (q (q (q (q (q (q (q (q (w 0xc2c1c244a58d36 0x6b60d686f48617 0xe5234dc24f0e65 0xc020d3c1ab034e) (w 0xa3c32b45498a92 0x1cae252865d09ba 0x1cce32e84db0cb1 0x1a4426d84dd0d19)) (q (w 0x1caa348c6470d1b 0x115e3488457076e 0x1cac05cc3b70171 0x1a0c13b87d08d23) (w 0x1a5a13bc2590cd2 0x136c343866d0f52 0xc94074811f04ee 0xebc06684ef07ea))) (q (q (w 0x115c34887330d1a 0x137432b4277894a 0xedc3e944578cba 0x115e34684570cd3) (w 0xeac25287d30e65 0x1c42336c4a508ae 0x129422b866d075e 0x137c329427784ee)) (q (w 0x137433c44578cba 0x115c3b686cf09be 0x19ea22bc45b094a 0x19b633f84db09be) (w 0x196a13bc27708ae 0x19e63878457894a 0x17233dc3f30a41 0x116c33c403d807a)))) (q (q (q (w 0x195c27086588cf3 0xfc402d81428cb3 0xe541c981b3014a 0x9ec13f84d704a2) (w 0x16742de82e90552 0x3a403f811f04be 0x13b41cb832501ce 0x3341d784c109de)) (q (w 0x19e434287fd08ae 0x19a422b40e784ee 0x1294389865887e3 0xb7c06943f187e2) (w 0x1dcc1f844d780ba 0xc1c19d40e781ce 0x5540a883d70866 0xc6420a840f0362))) (q (q (w 0xebc278415588b6 0x11542c341b188b6 0x19ac260816b043e 0x1fd40aa8695032a) (w 0xe420aac27701ce 0x11240d884d30a2e 0xc6422d83af088e 0x6c40aa86848363)) (q (w 0x9dc07384570fea 0x195a0aac0e7097e 0x1294387865309ca 0xb9a0d8c28f08ba) (w 0x552107c2b3041e 0x1ffa0d8c0e70362 0x39c0aa81b10ee6 0x13e00c804e81cf))))) (q (q (q (q (w 0xa3c29187f10d39 0x136c34c415581ce 0xc9417b80e88363 0x3a606683f509de) (w 0x1a3433683af0a46 0x129429181550e66 0x1d9c32c40e781ce 0x39c3b284a50e2a)) (q (w 0x4fc09b805c81cf 0x6ac3f381ca826f 0x32e065872482ab 0x72e05180b30015) (w 0x3d20d6c0090359 0x2dc21e40f58216 0x1a3c3e686808217 0xb9e2e8857e84ef))) (q (q (w 0xbde1e980990781 0x1a22192c3e70d1d 0x1c621c8c68f0eee 0x15f21e0c6a70d56) (w 0xf9414f43d78e6a 0xd161a28526853f 0x1e721f8c2990cdd 0x130c35843f5876e)) (q (w 0x11941964433898e 0x1dd41c5443d8612 0xadc15886748893 0x109e17f842688af) (w 0x100a199c333088d 0x5b4213406780ce 0xc44014832c82db 0x11760cf87b8884f)))) (q (q (q (w 0x312252c35f0bb9 0x10da25fc35b06be 0x90435b430d861a 0x136e24c86dc886f) (w 0x68a252c0870949 0x27413544f18292 0x67c30c424d849a 0x189c10387c68a2f)) (q (w 0x15f62e28302840f 0x156a252c23b0949 0xfac3dd455b8d4e 0xf441a984028aff) (w 0x171617e83788b0f 0x1dbc1f5801f03f5 0x13cc286875b0e92 0x1b9c35386ab0ac2))) (q (q (w 0x133411a82390476 0x16e42dd85bd098e 0xe8c04982e90c6a 0x168c3c241fb8262) (w 0xcfc06f44cd8bd2 0x7ee0fd865a867f 0xfd432d44f387ea 0x80c2fb85628ba3)) (q (w 0x2dc0ca84990fe6 0x15843da80828ac7 0x16ec2de815d0d4e 0x87c3e48727011e) (w 0x158c34c40838262 0x1c1434a827b04f2 0x93c041866b0ec2 0x24c29283a30cfa)))))) (q (q (q (q (q (w 0xadc15d82b90ba2 0x7ea041c4f30552 0xfd404186810562 0x5761af856a8107) (w 0x1a220fdc02d01c9 0x1f5407140838106 0x142c2bf850c81c7 0xaee2b4854c8573)) (q (w 0x1bdc16584cd0fbd 0x20e04186848597 0xd7e30385c303a5 0x133617786c501f9) (w 0xae2007c00f0a89 0x1aac1d1878d048a 0xa7c2dc85bb0dce 0xbb2122c3a30806))) (q (q (w 0x88e11183550dde 0x1584301806701c9 0x912033c5bd0b82 0x19c2e086030262) (w 0x91609883a305f2 0x91214fc3d3011a 0x9161e9808d0562 0xae61ef87c101c1)) (q (w 0x1cf20fdc09103f5 0x10ec2da82ed8db2 0xeac3ce42f987ce 0xf9c286c68f09e7) (w 0x141c171852587fe 0x1dbc2ab83a30262 0xa6c32f808d07a6 0x19f4124827b016e)))) (q (q (q (w 0xaa415882b70d02 0xe8c09885248aaf 0x141c17183f50cb6 0xfd432d855706be) (w 0xb8c1b680830ce6 0xa6c32f435f8a0e 0x19cc1af83d30a4b 0x141c171836d0106)) (q (w 0x1b9c279827686bf 0xb8c31e82778b72 0x19ba279c5570a0e 0x197c2798557854a) (w 0x196c1af8681048a 0xfd41b680830ce6 0x2a122c50705c6 0x8141a8805d0bae))) (q (q (w 0x100c06980d1008a 0x18041c880ff05de 0x15842f585730b7a 0x2343b7855d0abe) (w 0x2dc14d81410cbe 0x19f416c827b0bb6 0xe8c09882a9056e 0x20c33983f50cb6)) (q (w 0xb8c1b682450cd6 0x197c14f83d30a0e 0x20c339865b0536 0x141c171836d07ea) (w 0xac413b81d2808b 0xfd432d80450d02 0x1432022c50705c6 0x91c22b867d05f2))))) (q (q (q (q (w 0x20c33980450492 0xb8c1b683f50cb6 0x2c432f40458a0e 0x2341e984cc8107) (w 0x5f439c40d38262 0x74e352866082fb 0x5d60ba81830015 0x121c33841d383a6)) (q (w 0x86437d420582ce 0xee01d80ea848b 0x81213bc42106ed 0x124c3ec420588a6) (w 0x87c0b38245090e 0x16f42c285bb0c16 0x91622a85bf0c36 0x20e32f80a10105))) (q (q (w 0x190a050c47d0e51 0xdbc357429f846a 0xade32282c48563 0xb66094808d0ead) (w 0x37a0afc15f0f9d 0x97a17cc129011a 0xdda043c0870476 0x39c2db425f8992)) (q (w 0xd7e12886da86a3 0x173a1b7c4610fed 0x9440d6439181ce 0x1086228845c835b) (w 0x3a22bc44f0965 0x4bc033400f80c2 0xbde1ce82f680cf 0x88a210c4e30841)))) (q (q (q (w 0x85410242238266 0xbf42428276840b 0x6c60d8804484ef 0x1160d881050089) (w 0x41634780cd0cb5 0x1e720d8c2e307e9 0x117628382e30762 0xc2a014c0290015)) (q (w 0x1e041c040ad815a 0x12ce0b587428703 0x16a42b382ed0ca9 0x1174022868885db) (w 0x1176230871e808b 0x10c01180210ad9 0xc24196832700d6 0x10e182833a8043))) (q (q (w 0x1184010406b86fe 0xf9c17640218762 0x1b8a176c0c10742 0x91c3ae43058742) (w 0x26c0b7826486ff 0x90c0ea873e899b 0x138e2de87628487 0x7a40f380170099)) (q (w 0x2c40c18514802f 0x19ea058c5db0016 0x61420c833908f2 0x1f406781cd09b2) (w 0x91c3bc85db0162 0x2dc34d407d8dca 0x4260848692819f 0x3da0c1c5050d01))))))) (q (q (q (q (q (q (w 0xffc03983bb0576 0x1584301876f00ce 0x170404683d301a6 0x200410c865f0b7a) (w 0xad409883f10536 0x64a033c67d0566 0x541ba84c50992 0x3941f684010a7e)) (q (w 0x1ce2a885f90fbe 0x158406f80b70dc9 0x200432f85bd011a 0xaa409883f10536) (w 0x4019406780ce 0x150c072807303b6 0x1ce02b858f0a66 0xe8c33980670d01))) (q (q (w 0xa9c05a803480cf 0x2c400584d70cbe 0x1b9406885db038e 0x1dba01ac67d048e) (w 0x16142a681bd02be 0xbc34a862d0ac2 0x1e6414786470b7a 0xd4335821f0f92)) (q (w 0x4c413c80b7032a 0xa0415482e30dca 0x91c34782af055a 0x19cc03382ab0cfa) (w 0x5041ed8048806b 0x11540b381bc8093 0xd61d1803480cf 0x2c6155829b0d01)))) (q (q (q (w 0x200427c83d5009d 0x16f430080ff06f2 0x157c2b085730d56 0x197c04682f907a6) (w 0x30409880b101a3 0x2c61cf867d0566 0x19bc17c87551001 0x34e14d82990cbe)) (q (w 0x1f3c00781d502b5 0x180c2a6876f0b0e 0x170401785930ac2 0x20043cc85bb0b7a) (w 0x1f433784730cd6 0x4c417180fb054a 0x34c34082af055a 0x34415486e5016e))) (q (q (w 0x4c40698681055a 0x1f615486e5016e 0x1aa41e583e30779 0x7940ec828503aa) (w 0x214048851502b2 0x1584007876f00fe 0x16f42e187990b26 0x19bc40082190b76)) (q (w 0xe7c1ad80fb054a 0xab415486e5016e 0x13a068c131055e 0x3fc1bc880109f2) (w 0x15842b986ab0b7a 0x23417c83d30abe 0xcf409880d10cbe 0x14040c1833b055a))))) (q (q (q (q (w 0x2dc03e84f50a06 0xe1c15480b10dca 0xd63398035073e 0x18740c2808304d5) (w 0x19f2027c2470cd6 0x14fc072407d8556 0x3461aa84028163 0x1943f7821f00e5)) (q (w 0x24c098859b05de 0xad415982ab008a 0x14ec2b28599046a 0x16742de85a10c06) (w 0xd43868035053e 0xaa419f40738746 0x19ba069c67d0126 0x16f440080f7853a))) (q (q (w 0x3fe09880d30ac2 0xb142d08565067d 0xf020a0c0930552 0x34c32f855f07a6) (w 0x24c0a0868101fe 0x1cc33e83a3006a 0x87c05840d38262 0x16742de87c909f2)) (q (w 0x190c2d085650212 0xd404983a30466 0x341278681055a 0x19f412882530016) (w 0x3609880d300e6 0x1a7201ac0cf0fe5 0x360068073808a 0x14b2058c2370bb9)))) (q (q (q (w 0x1ea067c42905fe 0x159c366407b8f9e 0x8f417485b90d7a 0x34335829b0d02) (w 0x34e32f81310cfa 0xb5a07fc1c105c9 0x8fc05e849b005e 0x1bac32080ff0482)) (q (w 0x340cf84530e9a 0x1acc21b4141843e 0x3042b386a304de 0xcb4319869482b7) (w 0x6dc015874f088e 0x9bc3cc81950372 0x13a418c8621016e 0x116c0ad868f0756))) (q (q (w 0x16140fd81410d32 0x17ac360860b0ac2 0x16e42dd85bd0d7a 0xe8c069821f05d2) (w 0xae006867d0262 0x1e64048805f0065 0x150405b875905be 0x1ec29b81ab0ef2)) (q (w 0x79c038869903aa 0x14540ac81750646 0xd6c34a8083090e 0x1dcc347804f0c3a) (w 0x16ec2c986ab0c16 0x86409883a31002 0xa6c34080db0cd6 0xac12382a50cde)))))) (q (q (q (q (q (w 0x114c1e7404f8cbe 0x6cc23e817c80bf 0x9f43ef82dd0976 0x2dc05f80dd0dca) (w 0x1aa203dc3a3048e 0x56424086190332 0xf8c1f485150976 0x1d5c288807f010a)) (q (w 0xe8c0988211001a 0x1a3c3fe807b08a6 0x17c34a864708c2 0x17ac0da869908a6) (w 0x16ec30586ab0b72 0x6ec0fd85bf0c36 0x161c2de85850ac2 0xb942e086030746))) (q (q (w 0x1ee00682110262 0x1f7c17d80a10a51 0xd04294408586ea 0x144418b83e30b9a) (w 0x3cc2a6409187be 0x7540e887cf0d52 0x12f4144828b03b2 0xe8c06e80910982)) (q (w 0x63c0058071010a 0x5641ad84390746 0x1c4122869480e3 0x1a3c0d680830a2a) (w 0x161c03d845b051e 0x180c0fd81bb005e 0x164c35585610b0a 0x16f42e085b10bd6)))) (q (q (q (w 0xe8c17285b90b76 0x19bc02782110262 0xac14d82a50d02 0xae00680db0cbe) (w 0xd2027c00d0c6d 0x15542de86810ac2 0x4c4027867d05d2 0xae006802b0ce6)) (q (w 0x68201ac3d10b89 0xb4265823f0d82 0xb6407f86b90b72 0x67c1e982230f92) (w 0x19ac33e8453043e 0x1dcc015800d0252 0xba2027c6990746 0x19f434780d90eaa))) (q (q (w 0x23402780718252 0x13e147800d0056 0x1ee05b821f05b1 0xac046800d00e1) (w 0x34174404f809e 0xd6409340718252 0x16ec2e086ab0ee2 0xe8c046812900e2)) (q (w 0x1c601583ab07a6 0x100a041c3c90161 0x180c1bc80e5099e 0x16f42e086ab0ac2) (w 0xe8c05a82e90b76 0xf4c0068129011a 0x1c6038802b0636 0x124335807b0d35))))) (q (q (q (q (w 0xb8c06d8071000e 0xe8c02780fb06da 0x36039800d0056 0xae1b583ef0725) (w 0x19aa024c6670869 0x34344804f8e42 0x1ce0b8878a80e3 0x1a2203dc00d0d11)) (q (w 0xd3c24840858e42 0x2860bf85148123 0xfd2058c16b0385 0x11434240bf826e) (w 0xb6c167869d01a7 0x5440a9827881bb 0x49e28183c681ff 0x11fa094c2ab0821))) (q (q (w 0x506284850f03de 0xc4c15483e10c29 0x1dfc02987e1032a 0x14e36086e705c2) (w 0xaf2033c21500cd 0x30e1c583890186 0x142a0a8c3a70f29 0x54e161828903e6)) (q (w 0x114345800d0cb9 0x57e11b86c882b7 0xc120bac30f0d85 0x22c06c417d8c02) (w 0x5fe0b281bc81b3 0x11220c1c0cd0d35 0x61626e85eb0dce 0x8a20c7c1b709e1)))) (q (q (q (w 0x57e0af859f0c1e 0x122c0f583470855 0x134c20b806a8327 0x9c408780c48343) (w 0x18c29f40c584ea 0x4240fa84230026 0x9d413080e101be 0x1af42d1853d0da6)) (q (w 0x8d407385df0bd2 0xc32070c0c10126 0x134c02441ad88ca 0x6ce23087828093) (w 0x2406483d704f5 0xdec0244009848e 0x178c0be404986ce 0x5f627d86fc8193))) (q (q (w 0x1eaa0dbc2370519 0x50425a41b9875a 0x87c3af41bb8f76 0x6e438d81368383) (w 0x38a0e3c041019a 0xb9c0d140e3825e 0xedc08d41a3862e 0x73621c831a8237)) (q (w 0x10620eac40f0d31 0x111c34c41d98872 0x7a6225869883b7 0x1a620f9c4590d31) (w 0x6ac34c41fb88be 0x88e18c86988357 0x1a6211fc7470d31 0x1c8c34c4245882a)))))))) (q (q (q (q (q (q (q (w 0x94e221869884a3 0x1a62137c7290d31 0x10e43cd42718e82 0x1e0038698850b) (w 0x1a62144c3990d31 0x10e4316416382c6 0xa3e3118698851b 0x1a6214dc6ed0d31)) (q (w 0x55434c429d86be 0x69e0d3869882ab 0x1a6208cc1190d31 0x1de434c429f8666) (w 0xaee3bd8698855b 0x2205cc0b90d31 0xaac35c40098872 0x22c36842bd847a))) (q (q (w 0xebc1cb84ec8587 0x85c017853485af 0x1b0429c85d303e2 0x2f42cc859f062a) (w 0x1e1422087b10182 0x8d407380930722 0xc205ec19f080e 0x1d2c10b81ef00ca)) (q (w 0x39c13a87b3021e 0x2f2018c19f046a 0xedc15d406588aa 0xbcc3f28716817b) (w 0x5fe10a817e821f 0x13aa0f8c15704f1 0x1040aa421782d2 0x4fc01d415583f6)))) (q (q (q (w 0x7a624981e88077 0x118a06ac22301a9 0x4241c742bb8736 0xb7e11183be85b3) (w 0x1a5434084b30cd5 0x2f629180bc85c7 0x2b20edc22303b5 0x16c05f40ad8766)) (q (w 0x5f626f817c817f 0x54a172c4e505d9 0x1394061415389f6 0x91402183828187) (w 0x1762122c22306ca 0x1bda173c3010b96 0x3cc14542e98246 0x3c03082af0a52))) (q (q (w 0x1f6c0c9801503a2 0x183c05881e703d6 0x167c2d885390b2e 0x10cc25982370b32) (w 0x1df402a400f82d6 0x179200ac23d0556 0x3c43544061855e 0x7e416640b181de)) (q (w 0x32e12380ca81e7 0xaac09486bf0c79 0xcbc1a4832c83a3 0x7c00e8264855f) (w 0x33405f8112803b 0x8f43cf401f8372 0x119438e40bf8556 0x8f607387968373))))) (q (q (q (q (w 0x25c17f825f02d9 0x5b60d584ac812f 0x1a61ff806907f9 0x1a6034835b0185) (w 0xa3c0ca80b70479 0x712061c63f03b6 0x1c5a087c10f0082 0x4dc02081c90fc6)) (q (w 0x1c0c1db810f0352 0xedc0e68426821f 0x71c23387210e16 0x43e08781550082) (w 0x3aa065c0cb0361 0x2643964027804e 0x1c5c3d2413785ee 0xf20aac2d505a6))) (q (q (w 0x1d4400f81ff023a 0x941c983950eba 0x7e06683a906ca 0xd6c1ce83e704a5) (w 0x3360f9826e804b 0x8e411d801d0689 0x7612e87dd0f6e 0x47620981770371)) (q (w 0x5560d581fb02a9 0x6fa0aec24102b9 0x342008c0110036 0xc24066401b8266) (w 0xf1408b83f2819b 0x1ae1d8806a81a3 0x1a0208bc3e50f1d 0x17cc2104133852a)))) (q (q (q (w 0xcb4036802682ef 0x19ba013c32f0622 0x6643f5406d852a 0x2fc3474199881a) (w 0x7643df40bf8262 0xda419c83c309b2 0xd3431c41b98016 0x2c1b481b907ba)) (q (w 0x624152826904ce 0x19f20c5c18b02f2 0x1efa05fc65b017e 0x4b428a867d057a) (w 0x1a0432d865f015e 0x62c25c8299043e 0x9120dcc2a5009e 0xd940b480d505be))) (q (q (w 0xec433e80bf057a 0x51c2d984ba81ab 0x3f400580f101de 0x1fc05980a301da) (w 0xd0c06a85150f7e 0x87c06d869508aa 0x16f42c285bb0ae6 0x197c28985bf0c36)) (q (w 0xec438481310792 0x1a0402782a50372 0x28e25c818b0532 0x186c325841f0375) (w 0x8b400287df025e 0x17c436b826106ea 0x3841fb82c90dbe 0xb9406085b5046a)))))) (q (q (q (q (q (w 0xf9c1ad84dd0746 0x93c11840058126 0x149433940b382da 0x2cc33e8263000a) (w 0x1bc3f0400587ce 0x7ec17a406f880e 0x69c0aa82ac8167 0xb12059c1fb0166)) (q (w 0x1c7c32786890b46 0x126427d83e70a12 0x196c27585230d3a 0x138414b8681021e) (w 0x119c15086730166 0x2dc17886e481ab 0x1a241ad808d0dbe 0x1a7409583e70e3e))) (q (q (w 0x13ac27781110736 0x197c087865b0ce6 0x1e06a800709c2 0xf4c077c5e105ed) (w 0x1a741f3871f0d12 0x13ac29183a10256 0x197c087865b000e 0x1a02003c46701aa)) (q (w 0x19f432d800509a2 0xabc1ab4005800e 0xedc0208027065e 0x1a543908689000a) (w 0x1d401d400588ce 0xcbc1ab813f00b2 0xedc3c88041060e 0x11fc235402788ce)))) (q (q (q (w 0x17f4325822f01c6 0x16d40c286d70aba 0x3041f38499073a 0xee17282c70592) (w 0x14013865b010a 0x1c33e85230d3a 0x5da002c387039a 0x28c337400788aa)) (q (w 0x24c1cf82b8804f 0x5ec33740418182 0x159c1cf838c80b3 0x77203ac35b0182) (w 0x16740db82650296 0x3f42b885750b62 0x163c1e680f109fa 0x10c202bc0570dee))) (q (q (w 0x85437d40858136 0x3e243800e8147 0x5cc285819503d1 0xc206ac6bd0dce) (w 0x16bc2c487870022 0x10840b5861f0b46 0x7e41a84011833e 0xf9c077403183ee)) (q (w 0xa8c33740e387a6 0x3c60c6866e81df 0x19ba087c1890cdd 0x78c153411182f2) (w 0x52e247866e827f 0x6420b9c1e303c1 0x89c337417783c6 0x5ee246866e82f3))))) (q (q (q (q (w 0x1aea050c0a10cdd 0x78c048418983c6 0x126024866e8123 0x19ba099c1330cdd) (w 0x624126418b8d4a 0x63608880288313 0xe0439881cb0615 0x2bc13541918762)) (q (w 0x6de26987ac834f 0xfc405fc0bf0d01 0x72c0ab80af0f8a 0x49a0abc027036e) (w 0x6841f7802b022a 0x154a015c3a709a6 0x7c4277851b063e 0x55c1d381510056))) (q (q (w 0x9c0db80af0396 0x4a433e402b8d5a 0x1b5208ac5b90d7a 0x140402141278a06) (w 0x10e1b2815109b2 0xfc401380bf024e 0x140403540bf8056 0xac093802709b2)) (q (w 0x43c08887308253 0x22424d80ba821f 0x158410180df0f6a 0x1f2c2dc85bd0d82) (w 0x1a54335868f0ff6 0x65432d81310cbe 0x72c0a3804900fe 0xda408785150dea)))) (q (q (q (w 0x1263df80bf0252 0x12432d83a10d1d 0x9c01581270086 0xe12015c5570e42) (w 0xed40d3809f031a 0xae013802b015e 0xac12580270321 0x9e28f80450d3a)) (q (w 0xae00680b90cb5 0x197c01581150df1 0x9b41f885570d02 0x126389866a8087) (w 0x1a1400680430cb6 0x240e985148113 0x22438986630172 0x194c0508650813f))) (q (q (w 0x224342800d013e 0x286006865a813f 0x14540c580090055 0x27c050867d036a) (w 0x1a02004c6850112 0x9c344402b87e2 0x1ec32d40098012 0x1a14044c02700f7)) (q (w 0x5600a8676813f 0x147a004c4050011 0x2860138689001a 0x12205dc70b0d29) (w 0x10e20286850086 0x1c4c05c80150cc9 0x1a14013826d0086 0xac050865b080a))))))) (q (q (q (q (q (q (w 0x9dc24a80b0802b 0x182c21f80fd012e 0x16ec36085730d56 0x65418982eb0b72) (w 0x9f416b84070552 0x414347811904f6 0x115410f814701b6 0xbfc14386308057)) (q (w 0xaa414186b5053a 0xbac07e85870036 0x178c2e185770c02 0xe741ad83730bd2) (w 0xf4c0a3807f0056 0x6c405d821f025a 0x10141f886850d02 0x19f4005865f0cd6))) (q (q (w 0x27405380270d12 0x5400480ab0816 0x148c04f40098e26 0x56c28f40158012) (w 0x260048027002a 0x22200ac0c90241 0x2634280090eca 0x22013c12b0029)) (q (w 0x5ac0324009880a 0x4622880108057 0x16ec353860b0039 0x115400687cb003b) (w 0xa14277404382d6 0x7b40f783508093 0x1a02018c031096a 0x3b40ef40658966)))) (q (q (q (w 0x162c2a58081079a 0x11c42e3852705ce 0x11c18081f7029a 0x10ac03380a303ce) (w 0x115424383430326 0x164c2b9800d02ce 0x16f42c285bb0c16 0x8543af85bf0c36)) (q (w 0x4bc3c980e4808f 0x206077865e80cf 0x1b32044c0a90cbd 0x19ac361829b000a) (w 0x1a2434e80450d0a 0x25e24c8010800b 0x66404a84850d51 0x17dc3d187690812))) (q (q (w 0xd841b185a30c16 0x1bc32786490c9a 0x13ec11b865f08d6 0xf9c036868101de) (w 0x19f400f868f040a 0x5ac07386890d3a 0x106c00281b5051a 0x36c00280970d0a)) (q (w 0x1a7424c869d008a 0x7e05d86890f7e 0x1a3c154837f0cf9 0x126424186e9000e) (w 0x13ec24384550f7e 0x2410a82930d02 0x1a52003c0450d0a 0x7c339800702ea))))) (q (q (q (q (w 0x1634e80050d12 0x1c4c05c82050cd5 0x1a3a00fc009000f 0xf9c037409581d2) (w 0x4433e809506b6 0x13ec11b81690932 0x7c33980e701b6 0x139c33580450d0a)) (q (w 0x1a7400280bb0eca 0x1140368684800b 0x1c3c34e80050d02 0x1a7405d80070e26) (w 0x1e1ce8510800b 0x46264841d06e9 0x18ba00fc11b0009 0x19aa037c365074a))) (q (q (w 0xbbc2dd86a70d96 0x167427140958432 0x19cc1198094813b 0x1a14124811f01ee) (w 0x10b204ac7130276 0x95a04ac095076e 0x1e1204ac09504aa 0x24c0b285b50dc2)) (q (w 0x19ac347865b0cfa 0x1ec342409f8d12 0x134c27d80d480f7 0x1dc1e186d48143) (w 0x2c19d86c70c72 0x3c40a5817b0e62 0x75411f80cd00b2 0x115400740598612)))) (q (q (q (w 0x3dc32f400f843e 0x14c41e8801a80ef 0x6e1dc84ff0aa2 0x16542b5859d0561) (w 0x11bc23680170b22 0xfe424084b708e2 0x8d407383d10b56 0x21c28c825c8153)) (q (w 0x12242a24087899a 0xc0a055c1e703ca 0x148403484930406 0x3441b8801b045e) (w 0x12fc1c3839d0ad6 0x53c148823d018a 0x2ac0e7814d03ae 0x34000800302c2))) (q (q (w 0x17fc2f6861701ce 0x1c04154869d0a0a 0x15642e582350432 0x615982b50a66) (w 0x2ac2a2833103bd 0xe2a6858d0dfe 0x120400b8471096d 0xddc1fd835d040e)) (q (w 0x26c025801906f2 0x2a42c686ff0006 0xbbc29a854d0a8e 0x168429d82190e02) (w 0x14cc043859f0b2e 0x8d415982b509f2 0x1a5415d84a48007 0x5940b8852f0cd6)))))) (q (q (w 0x254000800302de 0x1a04022800d0cb6 0x15342a380a90cbe 0x166431487010a6a) (w 0x167c2cb85a10a76 0xad427c8533010e 0x19cc17782b3046a 0x14ca000c2190d12)) (q (w 0x4353808709f2 0x1a7c15582b3056a 0x63448673046a 0x1a2400680bb0cb5) (w 0x42dd86a700e6 0x18ce6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11437936187781333573677),(2,2080921),(3,12618104422856248696854),(4,1482796),(6,5704785945),(7,30527775287740486996271132),(8,102762568938416952952135700),(10,38386789365533937827520532),(14,11843278125213753450532),(15,1581209),(16,1031441425945133208),(18,1022608598485762101105258061909),(19,38386789365533937626193940),(20,108312969625746),(21,31133566480215799031472153),(24,111232612872317522047049775),(26,12544240882069076025364),(29,4685936913318305783833),(30,95668116070537),(32,292180146544188137805409624072),(33,454899300049428505),(34,1040449),(35,3726535061606871834649),(36,15570886759),(39,1744936),(40,217710617993306),(41,1022603762376907477296203227237),(42,175926223028265),(43,144292352437231267373146608218574164230160),(44,125908376404012),(47,1603338098971090985),(48,175926223003679),(50,1387210946589925417),(51,911208497706378049030684049425),(53,1053963273715228882),(54,12953542700),(55,125908511531156),(56,4362403865),(58,292180146544188141653834743833),(59,12549718044),(60,118790096327347690239860772),(61,14228652184),(62,100059920719931),(64,12952371228),(65,66796398543516287046688788),(66,1032473428561955796013751279621),(68,117108257234972),(71,26598766346968594762637317),(72,130307833176109),(75,38387195256937462955843608),(78,169878908903456),(79,529902416597953864139952005165),(80,8377157636851232390965923869581367),(81,13577299091390623752233),(86,120960574496901),(89,106115154387046),(90,128098809126937),(92,1253478),(94,140200685805670),(97,6288121448413599198305741196156981),(99,25993897577256564964868112),(101,824258248282677313),(103,3969679664104452110390192862827902379374108690),(105,1572991),(107,7896030720696392024215),(108,10330568524685056909337),(110,12819325111),(112,103064173140964010541621273),(113,38386641791581349560451101),(115,974901),(121,38085258778803848509374480),(122,52174673558427725714604732584797896727),(127,104465886912675),(129,257522056795314166893839196185),(130,100615448084504),(131,1585317652275126295),(132,10330573032681254363156),(133,124827162323397161555517525),(134,26599504347338682325344261),(137,824256599149428880),(139,1720444884563640411),(142,125908376952995),(144,12544200349122673451028),(153,12952485932),(155,3210116303934202347549),(159,105565599793197),(160,7748194941032286974245600827260944),(162,12953493532),(165,130307497500716),(169,115464000900497403604779055),(170,869299743725264998),(174,124826092412243085223190547),(175,463926290916220973),(177,968380035039043686),(180,1908838),(182,869297544702009446),(185,1053937981793255469),(187,8412471993069535789101),(188,106114751733804),(189,130307900350508),(190,1720444882952609847),(191,10920940895137379459110),(192,963870936913961112),(193,1148536115030319257),(194,124826276812127629086482454),(196,8412530541513355190317),(199,10847144907794593128457),(201,881503981245039526144649830436),(206,1720444884563222575),(209,3763455571901743947810),(210,14462706750640181534754),(213,100616656707686),(214,1062975417483559045),(215,1720444884563222559),(217,125908376912020),(224,175926222856221),(228,96768365985945),(230,14362927207),(232,3800322045599231090729),(234,15369789542),(237,1044959372793659494),(254,869295345074593936),(258,572013784303247401),(261,1441187618846269481),(263,175926222970927),(265,46524764840704485379734106967715774468),(267,2097254),(270,175926222856209),(273,14430036070),(276,1603338098971156525),(278,12544182333624451440660),(286,1396146124611698710),(289,11585127269531094720547),(296,129757741351014),(301,2048741265249344318599826751258632),(312,1071984269831364710),(313,6287839149721668752245907385352196),(324,999917328870326374),(335,70126036357782601903415398),(347,1724925390486937625),(351,11437512782895235981337),(353,10330573027183562006550),(354,1387155418434150425),(357,9683429695814600897826886476726135743574370844688),(364,7748573753404834224693391550259220),(368,1612358492500041766),(369,1387234042039304245),(372,32039854976019803511398416),(398,13134568226422339739683),(400,118488824206730199795351568),(401,1603340847884836900),(402,14362337375),(404,106115422937238),(405,1031438677166071941),(421,15906513040),(439,129757741809877),(490,1585315452513681437),(495,103367511405016791560798230),(507,11400479697453019504660),(516,1603340298196131876),(528,13208364209366676987945),(529,421996660355358394052522362193109764456468),(535,1062977070777917636),(541,38386604889073358637252633),(542,8449581680389763965064),(546,100617327755396),(555,4685936921014551617581),(558,1876181),(565,1720444884832075863),(573,125905893924997),(592,8117522257818525302825),(594,414379549934395411),(599,96722035251742287713402889),(618,3800322043400073584676),(621,4685936921012739637293),(636,21475368977),(647,1720444884026638398),(648,103367511432038939215175702),(650,100617461989524),(651,10920936398135492943908),(658,12550840348),(661,30527775301252385926938665),(666,224853215133712),(668,3481897),(669,3514709),(670,3547417),(676,1211514484351868932),(678,215507366297616),(679,12544177830023884120084),(685,126033911292098154030465044),(690,3514649),(695,463926290647719977),(700,3186983),(701,2398315446753187569689),(702,1769969634238832644),(706,3449129),(713,3416365),(718,3449141),(721,3547445),(722,2393542227302386202213211216969736),(727,3547447),(728,3383611),(737,3547457),(740,216061149134924),(746,3911115112124988366852),(755,1387164214258737193),(757,3383639),(759,1044931881915957401),(765,218256615301124),(769,3514721),(770,2548021),(773,3416421),(774,3449189),(775,3481957),(781,3481969),(787,175926222970911),(796,117112082825364),(797,767561209928672056132652630020),(803,1876183),(848,31434469602905265302405128),(851,3416373),(853,3416405),(854,2097365),(862,3383607),(864,3383655),(867,125908847075538),(870,1384534),(879,2393557092557860895820887300947988),(883,3383679),(888,30528587061574420576673817),(889,238048629882912),(891,3911115109377417396240),(896,3136239255646816829469),(899,2629941),(900,1876184),(901,1876121),(905,1384601),(910,1044961022799683748),(912,1745065),(919,2097321),(920,117112149655684),(923,16845856894),(925,1396185707433091094),(930,1720444883556819006),(937,1387141124380270633),(941,102761941677051505598177305),(943,175926222913565),(946,2097305),(949,2398315445104255639572),(953,1761449),(959,1612358492500041798),(962,1387138925356941332),(963,11363649243207575085076),(964,16624427273292065200537604),(976,12618104421207048380486),(977,1387141124380196884),(979,125908847075476),(983,1387138925357015081),(984,257507548283359593711190442004),(986,10330573020586223763473),(987,107605761626497342771732516),(989,4685972943763988004880),(990,10920927384338698674214),(991,1744998),(993,140202028310681),(997,175926222856217),(1003,13134568224772870971428),(1007,1531273906991308820),(1008,1720444884832018526),(1012,1761382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xcea001c1730521 0x1a2200bc14b02f6 0x5a00cc00d0f4e 0x1a241b3836f0ed6) (w 0x1c400c807f001a 0x5e00686890d8e 0x34344837d0e11 0x17542014019802e)) (q (w 0x164c30187a103d6 0x170404784690bd6 0x11f404885b90b76 0x1f2c2bd83a100b2) (w 0x1a3c0e6842f0262 0x118431c831302b2 0x39c01081b300de 0x6d4006868901b6))) (q (q (w 0x5c1e48071043e 0x3434483090032 0x5c0218694802f 0x18143d7401780e2) (w 0x5c32d40018002 0x433e40198e16 0x1f0c002400184b2 0x10e0c381ac8037)) (q (w 0x12025c1830009 0x11540514005817a 0x1a61cf80e080b3 0x1d2020c0e70081) (w 0xe74071406f89ca 0x1ce291869c80e3 0x1a7203ac2db0d39 0xb7434e407f85a2)))) (q (q (q (w 0x23e28e869c810f 0x197a048c5070945 0x29c32f409587b2 0x28e14b865e8137) (w 0x197a053c1390cbd 0x29432f40a9827a 0x2ae080865e814b 0x3e2058c1350cbd)) (q (w 0x3ec1ee40bb81f6 0x2fe07d8142817b 0x172062c0fb027d 0x29407540c9810e) (w 0x6142ae4037806e 0xc9c01f8356814b 0x2dc144403f865a 0x18343db40cd87c2))) (q (q (w 0x5b433e40d18b3a 0x35611b82350d02 0x171c0fa8579031d 0x16bc181878504ea) (w 0x1042fa810d0b46 0xd6c060806f07be 0x8b42be40418126 0x1a242a0835b0eb6)) (q (w 0x4c031871d0066 0x16943c280df02b2 0x1aac35382350d2a 0x8f42d685650b4e) (w 0x5c33940138182 0x1f434040178012 0x18e0e880b88067 0x5dc01e808701fd))))) (q (q (q (q (w 0xda01ec03701d6 0xde1d980ad0156 0x172037c07504f5 0x1a4090405d8152) (w 0x1fc04740758126 0x11dc23a827080fb 0x21e03986ac80ff 0x9fa047c0730ec9)) (q (w 0x19f2055c27901ae 0x1da056c21f0a56 0x19f411a80010e02 0x2b4019866b043e) (w 0x1a5434486850ce6 0x15bc05c40018cd6 0x19ac004807b0cfa 0x6000869501af))) (q (q (w 0x1edc2fd83e300a1 0x182c042851104ba 0x16042c185eb0d4e 0x2dc0ca839d0f7a) (w 0x12c03782790d1e 0x5ac07380dd049e 0xf8c003404b88aa 0x9fc03c80b7020a)) (q (w 0x1840ca82a90a9a 0x6f402a84f90416 0x17ac29c860f0b7a 0xb8c2cc859f0b3a) (w 0x115410f804b0d02 0x1a54073816b00f6 0x1e00086850d12 0x1d7c04d803d0a29)))) (q (q (q (w 0x2e402f86130b86 0x84403d80cb076e 0x1a5400386730012 0x633580010d0a) (w 0x35c339809d0bcd 0x47c34a86850cfa 0x1c1c17140078002 0x19cc10f804b05de)) (q (w 0x1bcc309404b8d2a 0x2410880b900be 0x1a2434a807b0096 0x1c3428001023e) (w 0xecc01e40018cd6 0x127c02c8076800f 0x83c29a80330c4a 0x11540e084d50812))) (q (q (w 0x5ac313821d015a 0x16f42cf861b0c1e 0x19cc33e85e70b3a 0x16f425781c28067) (w 0xb8c2cf859d0a72 0xed40b5808900ee 0xf610f869508aa 0x11540b5801d0ebd)) (q (w 0x494079401d843e 0x87402a82ef00b2 0x3c06885bd0c56 0x87c00e803d090e) (w 0x5ac32d836d08aa 0x1a54019826d0ce6 0x19f40318680801f 0x161428b87be803b)))))) (q (q (q (q (q (w 0x74292875f0b7a 0x760b382110cfa 0x5dc05380c901fd 0x2bc28a8037000e) (w 0x1e34a801d0196 0x2ec19b805b0005 0x3ac1b380bd017e 0xa40118383070a)) (q (w 0x1cdc06e80ff02ee 0x32c28a8007018a 0xed40c4801d048e 0x3c05786950012) (w 0x19ac32d80010d0a 0xe00b86848003 0x10ac0c985490099 0xb42c9860b03d6))) (q (q (w 0x1f2c35085bb005e 0x4c40068455090e 0x1a5400181670422 0x2003c0010d0a) (w 0x1a1400380470006 0x633580010d2a 0x3400087130cb5 0x439086850d12)) (q (w 0x1cba001c08f0003 0x1e335800100e6 0x1cdc03e849300b1 0x1834315815f0d02) (w 0x19cc00380730452 0x40a280010d2a 0x2d41d88688800f 0x1c32d84eb09da)))) (q (q (q (w 0xe00080730006 0x40018073042d 0x1e058805c8007 0xe00080030101) (w 0x2d4006c07309d5 0x23c344865b0002 0x1f5a001c0010006 0x1b043078421094e)) (q (w 0x1e1c3d885990b3e 0x101c11a845502d6 0x21c000400f833e 0x108c20440018006) (w 0xd43ef86f70f12 0xafc06740038f6a 0xa2c07a815d0486 0x1a0427d82c10e76))) (q (q (w 0x1a540b880e70002 0x16c435e8673046a 0x1cec05080cc802f 0x1b9c35e82c102fa) (w 0x1140028684803b 0xfac3f040238002 0x174c2e4853509ee 0x28c34040298b9a)) (q (w 0xa418a846b09f6 0x1b04373877f022e 0xd541a986090412 0x126419184db0053) (w 0x114342848708ae 0x19cc0b880e70002 0x1a14002802d8d2a 0xce32d8001008a))))) (q (q (q (q (w 0x12ac20081230281 0xba201bc21b0962 0x100424e8497025e 0xf61d187df096e) (w 0x13dc16382c90595 0x12a41aa85090a1e 0xe8c0738037007a 0xf61d18688806f)) (q (w 0x1a3c11183ab0185 0x5c140803707c2 0x186c01a80110fbe 0x1b9c29d86030c1e) (w 0x16842cf83f70d7a 0x5c424387850b32 0x1a54227803d089a 0xcc0498001008a))) (q (q (w 0x58c33540118ce6 0x42c13f40178cfa 0x9840d581550b32 0x39c06a867d0d1e) (w 0x5e00b866b064a 0x5c434280930022 0x1a54227803d08aa 0x402286730066)) (q (w 0x130c19040118d12 0x1094033803100f2 0x48c10940318fbe 0x159429d860f0006) (w 0x167c0cd81970d7a 0x1e1c3d885990b42 0x40c17f80e7046a 0x7dc0d240038746)))) (q (q (q (w 0x5fc18e805900f2 0x14e4307861b0fbe 0x121c2d0859f0a76 0x186c018403582e2) (w 0x1b9c2b2853b0c1e 0x16642d0859f0d7a 0x5c400084870f0a 0xc604983a30d2a)) (q (w 0x114342802d002d 0x24c1d1869502e2 0xcc00080110062 0x1eec02c40178ce6) (w 0x18ac16c87b50fbe 0x1834373853d0a76 0x1f5c30486130c22 0xd413084c70996))) (q (q (w 0x5c102810305fa 0x121c1d180930062 0x1a54339817101ce 0x1a2400880010066) (w 0x40228685028a 0x136c01482288023 0x1a543df84570932 0x114342867301ce)) (q (w 0x1a140a280110002 0x242008c001008a 0x9c403f81db0402 0xf4c0468026802f) (w 0x1a24013c65b0d1e 0x1a1400f866b0ee6 0x7e0008011008a 0x234014c0150d1d))))))) (q (q (q (q (q (q (w 0xf4c32d87e90256 0x1a5410280050022 0x40228685003e 0x7e02780118d12) (w 0xb600082050d29 0x7c01687bf0021 0x7e34280810023 0x187c2d187a30265)) (q (w 0x1a542f7819505c2 0x440bc80090ce6 0x119c00080450d0a 0x7c04c81c902b2) (w 0x440bc80090ce6 0x8c00080450d0a 0x1b32011c66b0d12 0x196c00f812b00e2))) (q (q (w 0x402280230d12 0x19ac00880090ce6 0x8e398806a803f 0xb2a016c0110011) (w 0x7413984090212 0x88c35e85650c1e 0x762cc85a10b3e 0x19f432d80970009)) (q (w 0x402286850d2a 0x24339836d003e 0x20434240318022 0xce0088001008a) (w 0x1a3c10682210039 0xac11a80030f0e 0x39c022867d0de2 0xbf4049800102d6)))) (q (q (q (w 0x24339810305fe 0xdb400f84550022 0x1b2001c6950746 0x402286850022) (w 0xedc0298004803b 0x1b434084fb0d2a 0x166434780010022 0x1a0411b87a3026e)) (q (w 0x114342865b00da 0xdb400f816b0002 0x19cc01980990d2a 0xae01880110012) (w 0x67431d84a5018d 0xca4001403181ce 0x2dc08380310d02 0x17fc32487b50586))) (q (q (w 0xbfc00a85a70abe 0xe8c081812b0ab6 0xcc1e980990056 0x4022868508aa) (w 0x44004867302d6 0xe34a836d003e 0x56344801b0cb5 0xf9c06c80c10149)) (q (w 0x7e00080330742 0x5400f86cd0cd5 0x7e00080d30006 0x1a5432d808b001d) (w 0x34c00d801f0066 0x1efc01686730002 0x3e00186890cfa 0x6bc1ea840900ad))))) (q (q (q (q (w 0x180c307802f02a6 0x8dc12d85b10dce 0x1a042cc85a10b3e 0x4ac0b580e700ca) (w 0x2433980330116 0x1a5422a80010022 0x14c2cc401b809e 0x74340806509f6)) (q (w 0x6a00ec0010d2a 0x7434783a100da 0x13c00880090ce6 0x3c00080d30f7e) (w 0x34c00180148013 0xec400440018002 0x600186890002 0x118400040038836))) (q (q (w 0x3e18480008013 0x2008c6470001 0xcac000401588f6 0x7621e80008037) (w 0x200fc0210001 0x94400040218086 0xb60ea80008057 0x2017c70b0001)) (q (w 0x474000403188ba 0x600c80008067 0x4a00cc0030081 0x433940038006) (w 0xa7c01540018d0a 0x4e01681690446 0x4c0168169002d 0x5e04080008027)))) (q (q (q (w 0x62015c7bf0d11 0xf4413081490346 0xfdc001854f058e 0x35421d807500d2) (w 0xb4049867d0d1e 0xe6c0da867301ce 0x196c0b4800109de 0x27a001c02b0022)) (q (w 0x5c0018013064a 0x5a400686730f7e 0xe00080050002 0xc002c14500f5) (w 0x1662001c0b90f7e 0x1a0427d8753004a 0xac335868f0146 0x19cc0168011002e))) (q (q (w 0x5a427580730166 0x12000c0010006 0x600087bf0172 0x2e400880270055) (w 0x5a427580730002 0x405c807a8003 0x25401140018f7e 0xcc01c8335066e)) (q (w 0xec400f801d007e 0x6a001c009001e 0x7f400580210696 0x1662002c2250456) (w 0x9ec16280b7030a 0x2e00080a30d02 0xb3c3a282b70d01 0x3e00086730552)))))) (q (q (q (w 0x1400a84450015 0x19f41f383a10302 0x12400186890076 0x44347865b0012) (w 0x20c25040058002 0x19ac05186730d02 0xd6c04983a1000a 0x1a2401d867d001e)) (q (w 0x1a3c00480490006 0x432d86730022 0x85422987b0800b 0x44c335823302ca) (w 0x2ac05b81950352 0x2a405880070dbe 0x19f40078005023e 0x1a24049803b06b6))) (q (q (w 0x1a3c00183a107ce 0x20432d80110092 0x433980e70012 0xbc0a28009001a) (w 0x44014800c8003 0x2341e9812b0012 0x432d80310d12 0xc403d4001805e)) (w 0x2f0002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h56 h58 h62 h64 h92 h94 h100 h122 h123 h124 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1174 71),(R (R u48 Z2460 48) u64 64),Z3760⟩,⟨Z441,Z1447,(R u56 Z2757 56),(R (R Z4063 u62 62) u126 126)⟩,⟨(R u94 Z694 94),(R (R Z1734 u33 33) u36 36),(R u121 Z3142 121),(R u94 Z694 94)⟩,⟨Z902,(R Z2166 u122 122),Z3508,Z902⟩⟩,⟨⟨(R u65 Z63 65),(R u56 Z1201 56),Z2560,Z3801⟩,⟨Z472,(R u94 Z1538 94),Z2843,Z472⟩,⟨Z759,(R u100 Z1849 100),(R Z3263 u123 123),Z759⟩,⟨Z935,(R u48 Z2230 48),Z3569,Z935⟩⟩,⟨⟨(R u100 Z187 100),(R u57 Z1251 57),Z2618,Z3870⟩,⟨Z503,Z1566,(R u57 Z2922 57),Z503⟩,⟨(R Z807 u112 112),(R u37 Z1907 37),Z3352,(R Z807 u112 112)⟩,⟨(R Z995 u28 28),(R u101 Z2307 101),Z3618,(R Z995 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1312 u28 28) u58 58),(R u124 (R u100 Z2687 100) 124),Z3980⟩,⟨(R Z570 u28 28),Z1603,(R u57 Z3013 57),(R Z570 u28 28)⟩,⟨Z869,(R u57 Z2076 57),Z3434,Z869⟩,⟨(R Z1072 u69 69),Z2382,Z3708,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1186 56),(R u57 Z2493 57),Z3775⟩,⟨Z451,(R Z1469 u30 30),(R u56 Z2769 56),(R (R Z4138 u62 62) u126 126)⟩,⟨(R u7 Z713 7),(R u100 Z1752 100),(R Z3232 u64 64),(R u7 Z713 7)⟩,⟨Z907,Z2191,Z3515,Z907⟩⟩,⟨⟨(R u65 Z71 65),Z1220,(R Z2566 u58 58),Z3827⟩,⟨Z479,Z1553,(R u56 Z2865 56),Z479⟩,⟨Z770,(R u100 Z1866 100),Z3318,Z770⟩,⟨Z948,Z2253,Z3575,Z948⟩⟩,⟨⟨Z264,(R u121 Z1268 121),(R Z2645 u123 123),Z3882⟩,⟨Z522,Z1572,(R u57 Z2926 57),Z522⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),Z3375,(R u1 Z814 1)⟩,⟨(R Z1020 u92 92),Z2329,Z3633,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1331 94),Z2700,Z3994⟩,⟨(R Z597 u92 92),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z597 u92 92)⟩,⟨Z878,(R u121 Z2100 121),Z3443,Z878⟩,⟨(R Z1100 u30 30),(R u48 Z2389 48),Z3715,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1193,(R u121 Z2519 121),Z3782⟩,⟨Z455,Z1499,(R (R Z2803 u120 120) u126 126),Z4146⟩,⟨(R u7 Z723 7),(R Z1763 u97 97),(R Z3236 u64 64),(R u7 Z723 7)⟩,⟨Z913,(R Z2217 u123 123),Z3527,Z913⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R Z1232 u120 120),(R Z2589 u122 122),Z3833⟩,⟨Z483,Z1557,(R u56 Z2878 56),Z483⟩,⟨(R u48 Z777 48),(R u37 Z1876 37),Z3324,(R u48 Z777 48)⟩,⟨(R Z964 u67 67),(R u124 (R u100 Z2263 100) 124),Z3589,(R Z964 u67 67)⟩⟩,⟨⟨Z288,(R u121 Z1276 121),Z2651,Z3940⟩,⟨Z535,Z1583,(R u121 Z2941 121),Z535⟩,⟨(R u65 Z840 65),Z2011,Z3386,(R u65 Z840 65)⟩,⟨Z1025,(R u48 Z2340 48),Z3649,Z1025⟩⟩,⟨⟨Z387,(R Z1363 u28 28),(R u37 Z2716 37),Z4029⟩,⟨Z609,(R u94 Z1636 94),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z609⟩,⟨Z882,(R Z2138 u58 58),Z3451,Z882⟩,⟨(R u7 Z1139 7),Z2427,Z3721,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z1197 56),(R Z2537 u97 97),Z3787⟩,⟨Z459,(R u94 Z1531 94),(R u56 Z2811 56),(R (R Z4160 u62 62) u126 126)⟩,⟨(R u71 Z748 71),(R u100 Z1799 100),Z3246,(R u71 Z748 71)⟩,⟨Z921,(R Z2222 u123 123),Z3563,Z921⟩⟩,⟨⟨(R u100 Z183 100),(R u57 Z1244 57),Z2594,Z3854⟩,⟨Z496,Z1562,(R (R u56 Z2884 56) u64 64),Z496⟩,⟨Z795,(R u101 Z1901 101),Z3335,Z795⟩,⟨Z980,(R u37 Z2290 37),Z3614,Z980⟩⟩,⟨⟨(R u71 Z320 71),Z1288,(R u100 Z2676 100),Z3955⟩,⟨(R Z545 u67 67),Z1590,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z545 u67 67)⟩,⟨Z864,Z2064,Z3425,Z864⟩,⟨Z1032,Z2373,Z3665,Z1032⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1389 u92 92) u123 123),(R u101 Z2738 101),Z4042⟩,⟨(R Z647 u69 69),(R Z1657 u92 92),(R u57 Z3117 57),(R Z647 u69 69)⟩,⟨Z895,(R Z2143 u58 58),Z3498,Z895⟩,⟨(R u7 Z1149 7),(R u48 Z2450 48),Z3754,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1175 71),(R (R u48 Z2461 48) u64 64),Z3762⟩,⟨Z443,Z1459,Z2760,Z4074⟩,⟨Z700,(R (R Z1735 u33 33) u36 36),(R u121 Z3143 121),Z700⟩,⟨Z904,(R Z2167 u122 122),Z3509,Z904⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1202 56),(R Z2562 u58 58),Z3823⟩,⟨Z476,(R u94 Z1540 94),(R (R Z2856 u103 103) u120 120),Z476⟩,⟨(R u48 Z765 48),(R u100 Z1853 100),(R u124 Z3297 124),(R u48 Z765 48)⟩,⟨(R Z940 u3 3),(R u48 Z2236 48),Z3570,(R Z940 u3 3)⟩⟩,⟨⟨(R Z188 u67 67),(R u57 Z1253 57),(R Z2641 u123 123),Z3875⟩,⟨Z512,Z1568,(R u57 Z2923 57),Z512⟩,⟨(R Z808 u112 112),(R u37 Z1910 37),Z3353,(R Z808 u112 112)⟩,⟨(R Z996 u28 28),(R u101 Z2310 101),Z3619,(R Z996 u28 28)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1313 u30 30) u58 58),(R u124 Z2688 124),Z3982⟩,⟨(R Z571 u28 28),Z1606,(R u57 Z3014 57),(R Z571 u28 28)⟩,⟨Z873,(R u57 Z2080 57),Z3436,Z873⟩,⟨Z1076,(R u48 Z2383 48),Z3710,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1187,(R u57 Z2497 57),Z3776⟩,⟨Z452,(R Z1470 u30 30),Z2772,Z4139⟩,⟨(R u7 Z716 7),(R u100 Z1753 100),(R Z3233 u64 64),(R u7 Z716 7)⟩,⟨Z908,Z2193,Z3517,Z908⟩⟩,⟨⟨Z141,Z1225,(R Z2567 u58 58),Z3828⟩,⟨Z480,Z1554,(R u56 Z2866 56),Z480⟩,⟨(R u48 Z771 48),(R u100 Z1867 100),Z3319,(R u48 Z771 48)⟩,⟨Z952,(R u124 (R u100 Z2257 100) 124),Z3577,Z952⟩⟩,⟨⟨Z266,(R u121 Z1270 121),(R Z2646 u123 123),Z3883⟩,⟨Z525,Z1574,(R u57 Z2927 57),Z525⟩,⟨(R u1 Z817 1),(R u101 Z1934 101),Z3382,(R u1 Z817 1)⟩,⟨(R Z1021 u92 92),(R u48 Z2330 48),Z3635,(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1338 u92 92) u122 122),(R u37 Z2710 37),(R (R Z3997 u62 62) u126 126)⟩,⟨(R Z598 u92 92),(R (R Z1630 u30 30) u64 64),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R Z598 u92 92)⟩,⟨Z879,(R u121 Z2102 121),Z3445,Z879⟩,⟨(R Z1102 u30 30),(R u48 Z2392 48),Z3716,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1194,(R u121 Z2523 121),Z3783⟩,⟨Z456,(R u94 Z1527 94),Z2806,Z4153⟩,⟨(R u71 Z739 71),Z1765,Z3239,(R u71 Z739 71)⟩,⟨Z915,(R Z2219 u123 123),Z3528,Z915⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1235,(R Z2591 u122 122),Z3835⟩,⟨Z486,Z1558,(R (R u56 Z2880 56) u64 64),Z486⟩,⟨(R u48 Z778 48),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3327,(R u48 Z778 48)⟩,⟨(R Z966 u67 67),(R u100 Z2264 100),Z3591,(R Z966 u67 67)⟩⟩,⟨⟨Z291,(R u121 Z1277 121),(R u56 Z2654 56),Z3943⟩,⟨Z538,Z1584,(R u121 Z2942 121),Z538⟩,⟨(R u65 Z845 65),(R u56 (R u48 Z2025 48) 56),Z3388,(R u65 Z845 65)⟩,⟨Z1027,(R u48 Z2342 48),Z3651,Z1027⟩⟩,⟨⟨(R u1 Z398 1),(R Z1364 u28 28),Z2722,(R (R Z4032 u62 62) u126 126)⟩,⟨Z615,Z1641,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z615⟩,⟨Z884,(R Z2140 u58 58),Z3452,Z884⟩,⟨(R u7 Z1145 7),(R (R Z2430 u103 103) u112 112),Z3722,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1198 56),Z2541,Z3789⟩,⟨Z460,(R u94 Z1532 94),(R u56 Z2813 56),Z4161⟩,⟨(R u71 Z749 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3247,(R u71 Z749 71)⟩,⟨Z922,Z2223,Z3564,Z922⟩⟩,⟨⟨Z184,(R u57 Z1245 57),Z2615,Z3861⟩,⟨Z497,Z1563,(R (R u56 Z2885 56) u64 64),Z497⟩,⟨Z796,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3337,Z796⟩,⟨(R Z991 u28 28),(R u37 Z2291 37),Z3615,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1309 u28 28) u30 30),(R u124 (R u100 Z2681 100) 124),(R (R Z3958 u62 62) u126 126)⟩,⟨Z546,Z1592,(R u57 Z3010 57),Z546⟩,⟨Z865,(R u57 Z2067 57),Z3427,Z865⟩,⟨(R Z1044 u5 5),(R (R Z2378 u112 112) u126 126),Z3666,(R Z1044 u5 5)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z1390 u92 92) u123 123),(R u101 Z2740 101),Z4045⟩,⟨Z652,Z1712,(R u57 Z3118 57),Z652⟩,⟨Z897,Z2152,Z3500,Z897⟩,⟨(R u71 Z1161 71),(R u48 Z2453 48),Z3756,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1182,Z2488,Z3763⟩,⟨Z444,Z1461,(R u56 Z2765 56),(R (R Z4077 u62 62) u126 126)⟩,⟨Z705,(R u100 Z1749 100),(R u121 Z3144 121),Z705⟩,⟨Z905,(R Z2169 u122 122),Z3510,Z905⟩⟩,⟨⟨(R u65 Z65 65),Z1213,(R Z2563 u58 58),Z3825⟩,⟨Z477,(R u94 Z1543 94),(R u56 Z2862 56),Z477⟩,⟨(R u48 Z768 48),(R u100 Z1854 100),(R (R (R Z3314 u112 112) u120 120) u126 126),(R u48 Z768 48)⟩,⟨(R Z943 u3 3),(R u100 Z2251 100),Z3572,(R Z943 u3 3)⟩⟩,⟨⟨Z247,(R u57 Z1254 57),(R Z2642 u123 123),Z3880⟩,⟨(R Z515 u3 3),Z1569,(R u57 Z2924 57),(R Z515 u3 3)⟩,⟨(R Z810 u112 112),(R u37 Z1911 37),Z3372,(R Z810 u112 112)⟩,⟨(R Z1017 u92 92),(R u101 Z2317 101),Z3620,(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u100 Z2689 100),Z3990⟩,⟨(R Z572 u28 28),(R (R Z1627 u28 28) u30 30),(R u57 Z3015 57),(R Z572 u28 28)⟩,⟨Z875,(R u121 Z2093 121),Z3437,Z875⟩,⟨(R Z1097 u30 30),(R u48 Z2385 48),Z3712,(R Z1097 u30 30)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1189 56),(R u57 Z2503 57),Z3778⟩,⟨Z453,(R Z1472 u30 30),Z2786,Z4142⟩,⟨(R u7 Z719 7),(R u100 Z1754 100),(R Z3234 u64 64),(R u7 Z719 7)⟩,⟨Z909,Z2194,Z3519,Z909⟩⟩,⟨⟨Z155,(R Z1230 u120 120),Z2583,Z3829⟩,⟨Z481,Z1555,(R u56 Z2869 56),Z481⟩,⟨(R u48 Z774 48),(R u100 Z1868 100),Z3321,(R u48 Z774 48)⟩,⟨Z958,(R u100 Z2258 100),Z3578,Z958⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1271 121),Z2647,Z3884⟩,⟨Z529,Z1579,(R u57 Z2928 57),Z529⟩,⟨(R u1 Z823 1),(R u101 Z1936 101),Z3384,(R u1 Z823 1)⟩,⟨(R Z1022 u92 92),(R u48 Z2333 48),Z3644,(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z369 71),Z1341,(R u37 Z2712 37),Z3998⟩,⟨Z602,(R (R Z1631 u28 28) u64 64),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z602⟩,⟨Z880,Z2117,Z3446,Z880⟩,⟨(R u7 Z1135 7),(R Z2408 u39 39),Z3718,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1195 56),(R u121 Z2525 121),Z3784⟩,⟨Z457,(R u94 Z1528 94),(R u56 Z2807 56),(R (R Z4156 u62 62) u126 126)⟩,⟨(R u71 Z742 71),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3241,(R u71 Z742 71)⟩,⟨Z917,(R Z2220 u123 123),Z3530,Z917⟩⟩,⟨⟨Z179,(R u57 Z1239 57),(R Z2592 u122 122),Z3837⟩,⟨Z489,Z1559,(R (R u56 Z2881 56) u64 64),Z489⟩,⟨Z787,(R u101 Z1891 101),Z3328,Z787⟩,⟨Z970,(R u124 Z2265 124),Z3610,Z970⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1279 121),(R u56 Z2660 56),Z3951⟩,⟨(R Z540 u67 67),Z1585,(R u121 Z2943 121),(R Z540 u67 67)⟩,⟨(R u65 Z851 65),(R u56 (R u48 Z2031 48) 56),Z3390,(R u65 Z851 65)⟩,⟨Z1028,(R u48 Z2344 48),Z3661,Z1028⟩⟩,⟨⟨(R u65 Z415 65),(R Z1365 u28 28),(R u101 Z2729 101),Z4034⟩,⟨(R Z621 u5 5),(R u94 Z1647 94),Z3105,(R Z621 u5 5)⟩,⟨Z892,(R Z2141 u58 58),Z3454,Z892⟩,⟨(R u7 Z1146 7),(R (R Z2432 u103 103) u112 112),Z3724,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1199,Z2544,Z3791⟩,⟨Z469,(R u94 Z1534 94),(R u56 Z2815 56),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u71 Z751 71),(R u100 Z1846 100),(R Z3259 u123 123),(R u71 Z751 71)⟩,⟨Z924,(R u48 Z2224 48),Z3566,Z924⟩⟩,⟨⟨(R u100 Z185 100),(R u57 Z1248 57),Z2616,Z3866⟩,⟨Z499,Z1564,(R u57 Z2919 57),Z499⟩,⟨Z798,Z1905,Z3339,Z798⟩,⟨(R Z992 u28 28),Z2299,Z3616,(R Z992 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u124 Z2682 124),Z3959⟩,⟨Z548,Z1597,(R u57 Z3011 57),Z548⟩,⟨Z866,(R u57 Z2070 57),Z3432,Z866⟩,⟨(R Z1046 u5 5),(R (R Z2379 u112 112) u126 126),Z3670,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z1391 u92 92) u123 123),Z2753,(R (R Z4048 u62 62) u126 126)⟩,⟨(R Z675 u30 30),Z1729,(R u57 Z3124 57),(R Z675 u30 30)⟩,⟨Z899,Z2156,Z3501,Z899⟩,⟨(R u71 Z1163 71),(R (R u48 Z2456 48) u64 64),Z3758,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1184,(R u57 Z2490 57),Z3764⟩,⟨Z450,Z1463,(R u56 Z2766 56),Z4078⟩,⟨(R u7 Z710 7),(R u100 Z1750 100),Z3211,(R u7 Z710 7)⟩,⟨Z906,Z2170,Z3512,Z906⟩⟩,⟨⟨(R u65 Z70 65),Z1219,(R Z2565 u58 58),Z3826⟩,⟨Z478,(R (R u94 Z1550 94) u126 126),(R u56 Z2863 56),Z478⟩,⟨Z769,(R u100 Z1865 100),Z3317,Z769⟩,⟨Z945,(R u124 Z2252 124),Z3574,Z945⟩⟩,⟨⟨Z261,(R u121 Z1265 121),(R Z2644 u123 123),Z3881⟩,⟨(R Z519 u3 3),Z1571,(R u57 Z2925 57),(R Z519 u3 3)⟩,⟨Z811,(R u37 Z1912 37),Z3373,Z811⟩,⟨(R Z1018 u92 92),Z2325,Z3632,(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1319 94),(R u124 (R u100 Z2693 100) 124),Z3993⟩,⟨(R Z596 u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u124 Z3095 124),(R Z596 u92 92)⟩,⟨Z877,(R u121 Z2096 121),Z3439,Z877⟩,⟨(R Z1098 u30 30),(R u48 Z2388 48),Z3713,(R Z1098 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z1191 56),(R u121 Z2516 121),Z3780⟩,⟨Z454,Z1473,Z2798,(R (R Z4145 u62 62) u126 126)⟩,⟨(R u7 Z722 7),Z1758,(R Z3235 u64 64),(R u7 Z722 7)⟩,⟨Z910,Z2205,Z3524,Z910⟩⟩,⟨⟨Z158,(R Z1231 u120 120),(R Z2588 u122 122),Z3830⟩,⟨Z482,Z1556,(R u56 Z2875 56),Z482⟩,⟨(R u48 Z776 48),(R u100 Z1869 100),Z3322,(R u48 Z776 48)⟩,⟨Z961,(R u124 Z2259 124),Z3579,Z961⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1274 121),(R u56 Z2648 56),Z3886⟩,⟨Z531,Z1580,(R (R u57 Z2929 57) u58 58),Z531⟩,⟨(R u1 Z830 1),(R u101 Z1939 101),Z3385,(R u1 Z830 1)⟩,⟨Z1023,Z2336,Z3645,Z1023⟩⟩,⟨⟨Z386,(R Z1362 u28 28),(R u37 Z2714 37),(R (R Z4015 u62 62) u126 126)⟩,⟨Z605,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z605⟩,⟨Z881,Z2124,Z3449,Z881⟩,⟨(R u7 Z1137 7),Z2420,Z3719,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1196,(R u121 Z2532 121),Z3786⟩,⟨Z458,(R u94 Z1529 94),(R u56 Z2808 56),Z4157⟩,⟨(R u71 Z746 71),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z3245,(R u71 Z746 71)⟩,⟨Z919,(R Z2221 u123 123),Z3531,Z919⟩⟩,⟨⟨(R u100 Z182 100),(R u57 Z1242 57),(R Z2593 u122 122),Z3841⟩,⟨Z493,Z1560,(R (R u56 Z2883 56) u64 64),Z493⟩,⟨Z790,(R u101 Z1892 101),Z3333,Z790⟩,⟨Z973,(R u124 (R u100 Z2269 100) 124),Z3613,Z973⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1280 121),(R u124 Z2675 124),Z3952⟩,⟨(R Z541 u67 67),Z1586,(R u121 Z2944 121),(R Z541 u67 67)⟩,⟨(R u65 Z853 65),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3424,(R u65 Z853 65)⟩,⟨Z1030,Z2347,Z3663,Z1030⟩⟩,⟨⟨(R u65 Z421 65),(R Z1366 u28 28),(R u101 Z2732 101),Z4041⟩,⟨(R Z625 u5 5),(R u94 Z1648 94),(R u57 Z3116 57),(R Z625 u5 5)⟩,⟨Z894,(R Z2142 u58 58),Z3458,Z894⟩,⟨(R u7 Z1148 7),(R u48 Z2439 48),Z3741,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1200 56),Z2557,Z3792⟩,⟨Z470,(R u94 Z1537 94),(R Z2832 u39 39),Z470⟩,⟨Z758,(R u100 Z1847 100),(R Z3260 u123 123),Z758⟩,⟨Z926,Z2227,Z3568,Z926⟩⟩,⟨⟨(R u100 Z186 100),(R u57 Z1250 57),Z2617,Z3868⟩,⟨Z500,Z1565,(R u57 Z2921 57),Z500⟩,⟨Z801,(R u37 Z1906 37),Z3351,Z801⟩,⟨(R Z994 u28 28),(R u101 Z2304 101),Z3617,(R Z994 u28 28)⟩⟩,⟨⟨Z334,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u100 Z2683 100),(R (R Z3978 u62 62) u126 126)⟩,⟨(R Z569 u28 28),Z1598,(R u57 Z3012 57),(R Z569 u28 28)⟩,⟨Z868,(R u57 Z2074 57),Z3433,Z868⟩,⟨(R Z1049 u5 5),(R (R Z2381 u112 112) u126 126),Z3707,(R Z1049 u5 5)⟩⟩,⟨⟨Z440,(R (R Z1392 u92 92) u123 123),(R u56 Z2754 56),Z4049⟩,⟨(R Z678 u30 30),Z1732,(R Z3129 u62 62),(R Z678 u30 30)⟩,⟨Z901,(R Z2164 u122 122),Z3505,Z901⟩,⟨(R u71 Z1172 71),(R (R u48 Z2458 48) u64 64),Z3759,(R u71 Z1172 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
