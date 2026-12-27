import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1184660 : Store4 := (node (node (node (node (node (lf 286725) (lf 131956429430988) (lf 3309873) (lf 286725)) (node (lf 14832279693) (lf 139103322218715) (lf 109962706092076) (lf 14832279693)) (node (lf 1062946280693858444) (lf 7449976939) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 4362592287) (lf 2089087) (lf 4362592287) (lf 4362592287))) (node (node (lf 2214731785) (lf 52232641372183) (lf 3342667) (lf 2214731785)) (node (lf 53330676293657) (lf 69825498701911) (lf 117660227125306) (lf 53330676293657)) (node (lf 62126769446929) (lf 16980484301) (lf 62126769446929) (lf 62126769446929)) (node (lf 140750441922720) (lf 141304358969569) (lf 140750441922720) (lf 140750441922720))) (node (node (lf 46732801122309) (lf 123709622509721) (lf 1245208) (lf 46732801122309)) (node (lf 29139809902597) (lf 53332488618016) (lf 131955757547606) (lf 29139809902597)) (node (lf 1482900) (lf 508967238281003088) (lf 1482900) (lf 1482900)) (node (lf 44535120453641) (lf 9482770504547611443392) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 18143619768329) (lf 9150562459341049888920) (lf 105563317338136) (lf 18143619768329)) (node (lf 468400752277372964) (lf 8121032745) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 4362559541) (lf 8523849851) (lf 4362559541) (lf 4362559541)) (node (lf 7315497029) (lf 3260687) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 4630585349) (lf 6107619411) (lf 3244351) (lf 4630585349)) (node (lf 2214846487) (lf 16980353243) (lf 131952938975276) (lf 2214846487)) (node (lf 4228243495) (lf 68727060930667) (lf 4228243495) (lf 4228243495)) (node (lf 4228341791) (lf 69827176415294) (lf 4228341791) (lf 4228341791))) (node (node (lf 5436088337) (lf 51682885550102) (lf 3178845) (lf 5436088337)) (node (lf 10625756967207516225552) (lf 12913288357382577635358) (lf 116561118134336) (lf 10625756967207516225552)) (node (lf 132504104607913) (lf 1957999) (lf 132504104607913) (lf 132504104607913)) (node (lf 46734412161093) (lf 141304224751857) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 117110136316053) (lf 123709622493385) (lf 1523770) (lf 117110136316053)) (node (lf 11611218085) (lf 15906414757) (lf 138553498501216) (lf 11611218085)) (node (lf 4228177943) (lf 8892402629997261095088) (lf 4228177943) (lf 4228177943)) (node (lf 118761216090308) (lf 3227907) (lf 118761216090308) (lf 118761216090308))) (node (node (lf 17593863946248) (lf 4501428942933745877018) (lf 94569274638376) (lf 17593863946248)) (node (lf 11812544676) (lf 62129453998121) (lf 11812544676) (lf 11812544676)) (node (lf 8389091373) (lf 8523833451) (lf 8389091373) (lf 8389091373)) (node (lf 15906480325) (lf 3277077) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 22541666230281) (lf 50583239802900) (lf 3227973) (lf 22541666230281)) (node (lf 6375596055) (lf 16980386013) (lf 105565196386356) (lf 6375596055)) (node (lf 35737416622125) (lf 68726792233005) (lf 35737416622125) (lf 35737416622125)) (node (lf 96114251527134608856825886) (lf 140754602934462) (lf 96114251527134608856825886) (lf 96114251527134608856825886))) (node (node (lf 3025491222364862709779) (lf 1769687) (lf 3277151) (lf 3025491222364862709779)) (node (lf 123708011454617) (lf 139653010940122) (lf 116561655005256) (lf 123708011454617)) (node (lf 483379) (lf 8523735147) (lf 483379) (lf 483379)) (node (lf 13758963909) (lf 141304224686273) (lf 13758963909) (lf 13758963909))) (node (node (lf 1677910035) (lf 119311307448473) (lf 1753174) (lf 1677910035)) (node (lf 2751782947) (lf 7382827078) (lf 2751782947) (lf 2751782947)) (node (lf 4161060886) (lf 8187953202) (lf 4161060886) (lf 4161060886)) (node (lf 181426532859980) (lf 3326211) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 118757994471572) (lf 122060556427418) (lf 109962437656616) (lf 118757994471572)) (node (lf 15570698409) (lf 16175145129) (lf 15570698409) (lf 15570698409)) (node (lf 8389042221) (lf 2072701) (lf 8389042221) (lf 8389042221)) (node (lf 53331750395977) (lf 3277083) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 13758734477) (lf 120960776315076) (lf 3162443) (lf 13758734477)) (node (lf 53328528793625) (lf 16980353229) (lf 123157382692916) (lf 53328528793625)) (node (lf 62125695672361) (lf 16175177901) (lf 62125695672361) (lf 62125695672361)) (node (lf 1581121) (lf 141304359002353) (lf 1581121) (lf 1581121))) (node (node (lf 46732801122323) (lf 136903762043093) (lf 3285391) (lf 46732801122323)) (node (lf 1351717) (lf 53332690051105) (lf 117661971955796) (lf 1351717)) (node (lf 3557187621) (lf 1974385) (lf 3557187621) (lf 3557187621)) (node (lf 5839069255) (lf 141303956119745) (lf 5839069255) (lf 5839069255))) (node (node (lf 5838725143) (lf 136904298930329) (lf 2064508) (lf 5838725143)) (node (lf 319523) (lf 8121098345) (lf 319523) (lf 319523)) (node (lf 12752216234) (lf 17181909208) (lf 12752216234) (lf 12752216234)) (node (lf 5436448837) (lf 3227913) (lf 5436448837) (lf 5436448837))) (node (node (lf 1270064574955216914) (lf 53332555767885) (lf 138549740404776) (lf 1270064574955216914)) (node (lf 1417261) (lf 136905372803273) (lf 1417261) (lf 1417261)) (node (lf 1564735) (lf 17181941996) (lf 1564735) (lf 1564735)) (node (lf 62128917192721) (lf 3326241) (lf 62128917192721) (lf 62128917192721))))) (node (node (node (node (lf 141839281831940) (lf 5839167571) (lf 3244349) (lf 141839281831940)) (node (lf 120957017735316) (lf 15101305051) (lf 116559775957036) (lf 120957017735316)) (node (lf 3288719399) (lf 7449960491) (lf 3288719399) (lf 3288719399)) (node (lf 8523358271) (lf 69826438225983) (lf 8523358271) (lf 8523358271))) (node (node (lf 3288473609) (lf 51682885648454) (lf 3178833) (lf 3288473609)) (node (lf 53330676293649) (lf 53332690001951) (lf 123157785346106) (lf 53330676293649)) (node (lf 91882494582086001678942224) (lf 16980484269) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1153027620231053472) (lf 141304358969537) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 10182981059645083369476) (lf 136903762043081) (lf 1376296) (lf 10182981059645083369476)) (node (lf 10773096719422698307588) (lf 9445746397716005191888) (lf 136353804124246) (lf 10773096719422698307588)) (node (lf 12148048020) (lf 508967238281003056) (lf 12148048020) (lf 12148048020)) (node (lf 468418346611146760) (lf 3162371) (lf 468418346611146760) (lf 468418346611146760))) (node (node (lf 18143619751945) (lf 9150593986187843141784) (lf 116558433779736) (lf 18143619751945)) (node (lf 468396903785332744) (lf 7047028777) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 4362559533) (lf 8389615723) (lf 4362559533) (lf 4362559533)) (node (lf 14832771277) (lf 3293455) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 4630814725) (lf 5839151123) (lf 3277119) (lf 4630814725)) (node (lf 4228128799) (lf 15101305045) (lf 136350985551916) (lf 4228128799)) (node (lf 7449468967) (lf 68726792478765) (lf 7449468967) (lf 7449468967)) (node (lf 8523341883) (lf 69826371108926) (lf 8523341883) (lf 8523341883))) (node (node (lf 5436219409) (lf 14899937495) (lf 3277149) (lf 5436219409)) (node (lf 12953329817) (lf 140202833862871) (lf 117660629778496) (lf 12953329817)) (node (lf 131953275011240) (lf 69826572574827) (lf 131953275011240) (lf 131953275011240)) (node (lf 46734143692805) (lf 141304224751841) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 14295670933) (lf 136904298930389) (lf 1572928) (lf 14295670933)) (node (lf 12148088997) (lf 129757942939812) (lf 136355548954736) (lf 12148088997)) (node (lf 4161159206) (lf 1007699) (lf 4161159206) (lf 4161159206)) (node (lf 127557309112516) (lf 3252619) (lf 127557309112516) (lf 127557309112516))) (node (node (lf 17593863929864) (lf 14967087323) (lf 98967321215016) (lf 17593863929864)) (node (lf 127555161366692) (lf 66527500509225) (lf 127555161366692) (lf 127555161366692)) (node (lf 4362510381) (lf 8523833435) (lf 4362510381) (lf 4362510381)) (node (lf 15906611405) (lf 3211543) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 40133852274697) (lf 46734747664404) (lf 3342661) (lf 40133852274697)) (node (lf 6375858207) (lf 139103053717709) (lf 109963242962996) (lf 6375858207)) (node (lf 35737416622121) (lf 13429788191944845393964) (lf 35737416622121) (lf 35737416622121)) (node (lf 140200686117051) (lf 1153061708313116862) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1220629) (lf 1818839) (lf 3318163) (lf 1220629)) (node (lf 2617548835) (lf 139652943790294) (lf 123158724870216) (lf 2617548835)) (node (lf 417827) (lf 69826438324271) (lf 417827) (lf 417827)) (node (lf 14295834821) (lf 141304224555201) (lf 14295834821) (lf 14295834821))) (node (node (lf 2080579607) (lf 136903762026649) (lf 1835104) (lf 2080579607)) (node (lf 3154452519) (lf 7382827046) (lf 3154452519) (lf 3154452519)) (node (lf 1531963) (lf 2039929) (lf 1531963) (lf 1531963)) (node (lf 1794253) (lf 3350935) (lf 1794253) (lf 1794253))) (node (node (lf 14496768148) (lf 1810525) (lf 116559507521576) (lf 14496768148)) (node (lf 58827831861283) (lf 16712016073) (lf 58827831861283) (lf 58827831861283)) (node (lf 1423172670513905708) (lf 8389501021) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 62128917192781) (lf 3178785) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 13691617421) (lf 120960776315028) (lf 3195211) (lf 13691617421)) (node (lf 53330676293663) (lf 1826911) (lf 131953475846196) (lf 53330676293663)) (node (lf 62126769446957) (lf 139104396091597) (lf 62126769446957) (lf 62126769446957)) (node (lf 4362592289) (lf 141304359002337) (lf 4362592289) (lf 4362592289))) (node (node (lf 29138736029701) (lf 119311441764505) (lf 3252619) (lf 29138736029701)) (node (lf 29139809902627) (lf 53332622934096) (lf 123159530176596) (lf 29139809902627)) (node (lf 3557072917) (lf 62129856946257) (lf 3557072917) (lf 3557072917)) (node (lf 179226167279687) (lf 141303419248833) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 10256777031044749778962) (lf 136903761928345) (lf 2080894) (lf 10256777031044749778962)) (node (lf 385063) (lf 7584161865) (lf 385063) (lf 385063)) (node (lf 12752216218) (lf 16712007896) (lf 12752216218) (lf 12752216218)) (node (lf 6241787981) (lf 3162383) (lf 6241787981) (lf 6241787981))) (node (node (lf 14698373275) (lf 68725987057749) (lf 139649252048936) (lf 14698373275)) (node (lf 3288703019) (lf 136905372803241) (lf 3288703019) (lf 3288703019)) (node (lf 4362592315) (lf 17181941980) (lf 4362592315) (lf 4362592315)) (node (lf 12396644407632368042000) (lf 3178789) (lf 12396644407632368042000) (lf 12396644407632368042000))))) (node (node (node (node (lf 1409359877) (lf 6107603027) (lf 3277117) (lf 1409359877)) (node (lf 120956615032972) (lf 139103053766869) (lf 117659287601196) (lf 120956615032972)) (node (lf 4228259887) (lf 549499634927362090) (lf 4228259887) (lf 4228259887)) (node (lf 69823350956079) (lf 69827176546398) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 5435957257) (lf 51682885648406) (lf 3211601) (lf 5435957257)) (node (lf 10625612834976808763408) (lf 69825498701855) (lf 131953878499386) (lf 10625612834976808763408)) (node (lf 106114751766697) (lf 15906480301) (lf 106114751766697) (lf 106114751766697)) (node (lf 140750441808032) (lf 141304358904001) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 12147957909) (lf 119311441666201) (lf 1409068) (lf 12147957909)) (node (lf 10773132750418740527108) (lf 9445746397716005191840) (lf 138552827412566) (lf 10773132750418740527108)) (node (lf 4228276263) (lf 508967238012370992) (lf 4228276263) (lf 4228276263)) (node (lf 119311039013061) (lf 3187075) (lf 119311039013061) (lf 119311039013061))) (node (node (lf 17593863946260) (lf 9150593986187708924056) (lf 131951596797976) (lf 17593863946260)) (node (lf 468400752277372936) (lf 66528037642313) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 3959857197) (lf 8389615707) (lf 3959857197) (lf 3959857197)) (node (lf 15906513101) (lf 3326223) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 22541666164741) (lf 1744981) (lf 3350935) (lf 22541666164741)) (node (lf 6375612447) (lf 139103322218701) (lf 138550008840236) (lf 6375612447)) (node (lf 7449600047) (lf 68727060930637) (lf 7449600047) (lf 7449600047)) (node (lf 8523341871) (lf 140754603065566) (lf 8523341871) (lf 8523341871))) (node (node (lf 3422724115) (lf 14899937495) (lf 3211615) (lf 3422724115)) (node (lf 15100813465) (lf 140202699612375) (lf 131954281152576) (lf 15100813465)) (node (lf 131954281685164) (lf 8523751535) (lf 131954281685164) (lf 131954281685164)) (node (lf 1459208065542299652) (lf 141304224751809) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 116560313385109) (lf 123709622493337) (lf 1638472) (lf 116560313385109)) (node (lf 12148121765) (lf 7047012391) (lf 138554572243056) (lf 12148121765)) (node (lf 4161159190) (lf 1007667) (lf 4161159190) (lf 4161159190)) (node (lf 127557845983428) (lf 3260675) (lf 127557845983428) (lf 127557845983428))) (node (node (lf 119307817394325) (lf 14832853147) (lf 102265856147496) (lf 119307817394325)) (node (lf 127555161366692) (lf 16712081641) (lf 127555161366692) (lf 127555161366692)) (node (lf 8389140533) (lf 8523833403) (lf 8389140533) (lf 8389140533)) (node (lf 15906480269) (lf 3277079) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 40134926082057) (lf 50583239688212) (lf 3227975) (lf 40134926082057)) (node (lf 1318945) (lf 14832804045) (lf 116560312827956) (lf 1318945)) (node (lf 62126769446959) (lf 16980517101) (lf 62126769446959) (lf 62126769446959)) (node (lf 12886466746) (lf 140203706269886) (lf 12886466746) (lf 12886466746))) (node (node (lf 29138736029715) (lf 123709622509781) (lf 3342687) (lf 29138736029715)) (node (lf 2886000675) (lf 1843297) (lf 131954818023496) (lf 2886000675)) (node (lf 417811) (lf 8523735087) (lf 417811) (lf 417811)) (node (lf 14295867589) (lf 141303956250849) (lf 14295867589) (lf 14295867589))) (node (node (lf 5838675991) (lf 136904298930377) (lf 1966192) (lf 5838675991)) (node (lf 3154452519) (lf 6979895334) (lf 3154452519) (lf 3154452519)) (node (lf 4228341787) (lf 140754200363224) (lf 4228341787) (lf 4228341787)) (node (lf 1786060) (lf 3178761) (lf 1786060) (lf 1786060))) (node (node (lf 14496825497) (lf 53332555817045) (lf 117659019165736) (lf 14496825497)) (node (lf 10994520702001000833058) (lf 16712016041) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1423205656265441332) (lf 68727664902236) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 62128917192777) (lf 3244321) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 385041) (lf 120960574849172) (lf 3244363) (lf 385041)) (node (lf 35736342700049) (lf 53332690034775) (lf 136351522422836) (lf 35736342700049)) (node (lf 35737416572945) (lf 139104396091565) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738289045536) (lf 141304359002305) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 46730922074117) (lf 123709622509769) (lf 3187075) (lf 46730922074117)) (node (lf 29140078338083) (lf 53332622934048) (lf 131955623329876) (lf 29140078338083)) (node (lf 29140413874196) (lf 62129856716849) (lf 29140413874196) (lf 29140413874196)) (node (lf 1646665) (lf 9482770506747171700928) (lf 1646665) (lf 1646665))) (node (node (lf 1253401) (lf 9150593986187843240136) (lf 94568200896536) (lf 1253401)) (node (lf 1384489) (lf 7584161833) (lf 1384489) (lf 1384489)) (node (lf 104466155389082) (lf 140754200363224) (lf 104466155389082) (lf 104466155389082)) (node (lf 7315529805) (lf 3211535) (lf 7315529805) (lf 7315529805))) (node (node (lf 14832328853) (lf 68725718556749) (lf 98967589650476) (lf 14832328853)) (node (lf 7315234853) (lf 132506789159081) (lf 7315234853) (lf 7315234853)) (node (lf 69823350956091) (lf 140754468831452) (lf 69823350956091) (lf 69823350956091)) (node (lf 12396716465226405969936) (lf 3309867) (lf 12396716465226405969936) (lf 12396716465226405969936))))) (node (node (node (node (lf 2483101701) (lf 5704933395) (lf 3326269) (lf 2483101701)) (node (lf 120957017686156) (lf 14832853205) (lf 123156845821996) (lf 120957017686156)) (node (lf 7449485359) (lf 1941613) (lf 7449485359) (lf 7449485359)) (node (lf 69823350956063) (lf 69827176546366) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 3288604689) (lf 47834259308566) (lf 3342673) (lf 3288604689)) (node (lf 10625756950164884619280) (lf 12913153249393756520478) (lf 109964048269376) (lf 10625756950164884619280)) (node (lf 132504104607917) (lf 139104127393965) (lf 132504104607917) (lf 132504104607917)) (node (lf 1613893) (lf 141304358772929) (lf 1613893) (lf 1613893))) (node (node (lf 14295441557) (lf 136903762043033) (lf 1474612) (lf 14295441557)) (node (lf 99517413531813) (lf 9445746397716005126304) (lf 131956428636256) (lf 99517413531813)) (node (lf 4228276247) (lf 508966138500743216) (lf 4228276247) (lf 4228276247)) (node (lf 128107668971721) (lf 3195139) (lf 128107668971721) (lf 128107668971721))) (node (node (lf 13745371906056) (lf 6376104027) (lf 138548666662936) (lf 13745371906056)) (node (lf 468400752277356552) (lf 66528037642281) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 8389091381) (lf 8389615675) (lf 8389091381) (lf 8389091381)) (node (lf 14832738501) (lf 3227925) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 40133852209157) (lf 50583239802948) (lf 3178821) (lf 40133852209157)) (node (lf 4228112407) (lf 15101305037) (lf 102266661453876) (lf 4228112407)) (node (lf 1450033) (lf 68727060930605) (lf 1450033) (lf 1450033)) (node (lf 8523341855) (lf 140754603065534) (lf 8523341855) (lf 8523341855))) (node (node (lf 5570207763) (lf 14899937495) (lf 3244383) (lf 5570207763)) (node (lf 15101075617) (lf 123160269373654) (lf 139650862661696) (lf 15101075617)) (node (lf 434227) (lf 69826572574767) (lf 434227) (lf 434227)) (node (lf 117111747322053) (lf 141304224686305) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 17044108140563) (lf 136903762026697) (lf 1736788) (lf 17044108140563)) (node (lf 2751782947) (lf 7449665575) (lf 138555109113976) (lf 2751782947)) (node (lf 3355754518) (lf 679987) (lf 3355754518) (lf 3355754518)) (node (lf 127557846040777) (lf 3285391) (lf 127557846040777) (lf 127557846040777))) (node (node (lf 10738671764) (lf 14967070875) (lf 105564391079976) (lf 10738671764)) (node (lf 15570641060) (lf 16175145161) (lf 15570641060) (lf 15570641060)) (node (lf 8389140525) (lf 8255266875) (lf 8389140525) (lf 8389140525)) (node (lf 1712209) (lf 3195163) (lf 1712209) (lf 1712209)))) (node (node (node (lf 9740205152083120300036) (lf 121510599237829) (lf 3342663) (lf 9740205152083120300036)) (node (lf 35736342749209) (lf 16980353237) (lf 117659824472116) (lf 35736342749209)) (node (lf 35737416605737) (lf 16175177933) (lf 35737416605737) (lf 35737416605737)) (node (lf 17047224511) (lf 141304359002361) (lf 17047224511) (lf 17047224511))) (node (node (lf 46730922074131) (lf 119311441764553) (lf 3178861) (lf 46730922074131)) (node (lf 225203073663139875) (lf 53332690051153) (lf 136352864600136) (lf 225203073663139875)) (node (lf 1482805) (lf 1966319) (lf 1482805) (lf 1482805)) (node (lf 116561924391109) (lf 141303956250817) (lf 116561924391109) (lf 116561924391109))) (node (node (lf 5838659603) (lf 123709622395033) (lf 2031736) (lf 5838659603)) (node (lf 335911) (lf 1908841) (lf 335911) (lf 335911)) (node (lf 4501284809600976371738) (lf 17181909224) (lf 4501284809600976371738) (lf 4501284809600976371738)) (node (lf 1679437) (lf 3211529) (lf 1679437) (lf 1679437))) (node (node (lf 1270046982769172498) (lf 68725718605909) (lf 131952670539816) (lf 1270046982769172498)) (node (lf 1409195) (lf 15638012073) (lf 1409195) (lf 1409195)) (node (lf 1423205655862738988) (lf 140754468831452) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 53331750363153) (lf 3277089) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 148437157003280) (lf 1761367) (lf 3260747) (lf 148437157003280)) (node (lf 53328528744465) (lf 69825498701915) (lf 138550545711156) (lf 53328528744465)) (node (lf 62126769446953) (lf 132507057627309) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115624206496) (lf 141304358969585) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 46732801155093) (lf 136904298930391) (lf 3219847) (lf 46732801155093)) (node (lf 29140078370853) (lf 53332622835744) (lf 138552693194836) (lf 29140078370853)) (node (lf 1482916) (lf 62129722499121) (lf 1482916) (lf 1482916)) (node (lf 57729259987013) (lf 9482770506746634698944) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 18143619768341) (lf 9150593986187843240088) (lf 98966247473176) (lf 18143619768341)) (node (lf 26940786647049) (lf 8121032777) (lf 26940786647049) (lf 26940786647049)) (node (lf 12550750362) (lf 140754200363224) (lf 12550750362) (lf 12550750362)) (node (lf 6241755205) (lf 3244303) (lf 6241755205) (lf 6241755205))) (node (node (lf 14832378005) (lf 12839492374438441861196) (lf 102266124582956) (lf 14832378005)) (node (lf 130303739125901) (lf 136904835670185) (lf 130303739125901) (lf 130303739125901)) (node (lf 4362592303) (lf 16980476124) (lf 4362592303) (lf 4362592303)) (node (lf 132506252353737) (lf 3178801) (lf 132506252353737) (lf 132506252353737))))))
set_option maxRecDepth 524288 in
private def p1184660 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x170e0ef84d88b83052c21c814c818b0fec06245bf83760b522afc0e7016603920c4c1890299013e01b804f00c907ee2af81fa83ff07fc16345bd82f20e3a2ddc18f031a0f722dcc08f00c9081e05d82068b6f0c541bf427f83be09fa2dac0e1000e03922d9c107070d16c613a82bc87370e6c1cc84c683b7076c0ec8214882310440d6411982320392215c1f304f20aea0efc21103be084a13fc3cf085609fa214c26707b60f842148431054e080c28a821103be09fa2d7c335070d16b613382a68b5700fc22345a9823a02740ce45a7812e02440324267840a099c1084269840a09d414f8268840f0f6c1ee840f078e081c108821303be06b22d2c08b011a0e222d1c0810151168610383508b3f0334165459d82f20e1a2cdc25506a9166619683848b2f081413a82108b2b06140c383cc82fb0cb41b6817d070d164e0fb81f10b19164612183548b1f0e741bd458d853e0a9427a458b865a0e1a2c4c2070421161e006803d00d516160f984f48b0702840ce4581817204fa2b9c16308f915ae244843f814210f608f819c887702e426d443981a6033c2b3443382320d1a20dc125033d105609383bb03451036097814c880f103420343f9881a0fe200fc433003d000e21c800287cf10ec1f343e3887610521efc43f08350f1e21f83c687b710f41ed401f87c6007a1edc3db003d0f361ef801e80070f34001453f826214fa2a2c3b50ad514961d382ab0589142e101857287c30f8400f43c7878e000a22ec0d701c51066097814a882708141a8439586c20dd209ec03f02790a0e0c9815880e30a0c038817108890c66194839481030c6400f407180e2112c0408125024e043c1398453089a11542bc8443025e07d415d834505360ca42a5832d02f20e5422d408180e208341a9808104ca114c220803f0ada080c2964081889602041f9c0ab00dd0c661ed843d07e5074618c80df81920b2a038c28302e2112c03881bd04e6104c06f848908ba00fc28d8211042a0d2c102800b06ea0c24186841903a10f4601f821081bf06f413985450a4a02540de82730882142c221803f0ae20f4406f813c8a4b09cc0de85250a8b043c09283d188a611542208443007e0b9c09e8211042a002c05d820707a21512292c19f04e605e42c0819308a61154220845b025e052c0a6803f0a4916060b384488a4b04f410a8361070e002c059837506760cbc292809f0acd104e209844a8a8f06442a3801e87c310e41f0457b84420b52209c0ab04e601d40378245020300cc2ae845080e309cc038810108ba00fc28d80b9042208541a581a706ea0c1c17782ca820301c41398412810309cc0198081027a084405c834b02020c1c1ba4413888200fc28d80b9042a0c64177857a80e311140558127082601c401980810a3602e418c81008aff04bc2a54413882602ac093824502ce15fc0cf426d84da056a2bfc57f032611222bfc57d08b6114c15084508afb05e42ba845a882711141dd8127015e06921e8c00303c20f440d6840d082515ee0d382ca84570aac115457988860bac226457783ea0d1a2bac36107110f0e21e83c30005104621d8410814b00fc052454584f60d1c0fa81d90a890f6621d83d88ae70154112450585f61412210c42103a10be61ad835905f20efa2b8c03f00d515be12d82ff039915b613d82108ad70be412a835c8ad30d2c108456780a601441e4413d827a0d3c1084565853608ca068c0d105a9158e02a814c87bb0f7400f4561809605022afc01f084610f41ed455d840608422adc3a9079515660fa82c0883b10740e84557857201922aac0a100c9154e123835886ab0bcc1aa4551802a01aa2a7c25906b1107e087819e879f07441e7841e8a9b0064080454b81ae052a2a4c2ed076e0d5a2a3c3e10872102a2a2c37506960d941b18211041e07440208419835a106421e840e878b0f1420c81d08a87008c010819c84df09bc1584541869a0e2229fc18b029914f606681428a7709cc10e4539865a0d0229bc30706fd14d61ce83788837106c0e845338196050a298c4c902de121a1c8c39b05560e42297c29107360dea24ec047093914b611884508a570a841c44529808a0502293c29106f511fe0b5816108fd149613d82c08a470eb41ab452182da119a246c16b02da123224ec29704350dde24e816d099d0a0614083768a3f0c541bb41b1839a073c0d882008a3b093c1ad451b825e04f2058c0b104b201d228cc1930721145e17f835a8a2b080c1094513863a0de21f7c43f07dd144609280c701d1143e19183788a1b0494285c0c905ee03b2284c12501d1141e191837e86bf096c1af450587520d7a281c0cb027d14061d9837a89ff02c403a44fd825203c2261c25b048a130a27dc2f709f3032c07744f783160e2227ac01f03a20f7421f841a89e70a2c10d44f1852e0dea277c2ed06ad13b6066813e89d701240a0427180f609c2274c2a10579139e14b837e89cb0c840ea4283851e0a0c0ea44e3803e005c1ed843d07a91386025814287cb105c1e9c01f07a60f9226fc03302811376129835887970bec1ab43c98006007c1e3843f07b90a3600183cb07910a06140828d03a9136e019814289b3000c0e883c9087610721ffc01f02460f6c21e83fe89af031c09f44d581ae0b4a269c055044d0606144829903a9016602c82a303021346112834f0299) (ReplayFast.packedGroup 6 0x1ec0ea4139827211d40c080a10bd205ac21f840d00a600fc2cb80a10bca06dc11141f384f207cc16041b784f20d620c0c049088104e60c0864d030204dc024846102da00fc26480a10aaa01ac11d8139000e060c0a584af0a8606da103c007007e004400a8206844700fc2cb80a107a2026c1a58222847700fc28d422f878e0f5c00b422389220e1a0dbc0b30206159a024c45b08a6112c0db84eb088e18f40db822f04460c741298505046208ec024833e863b124c0db4223836e088c129849c8477094c17f856f039e06bc1004223894e06dc11d816b04460c7424241b7889612a411781b7095612b626b8446895714a423e44a982da11640dbc4a7036e08bc0c0824704b612ac2ad84ac836f14a41178181036e17e2253c22f0bf206020dbc24704b606dc32a833e836f05ac123825b094e0bd419180c9036d129e32a865c81370a9404d4491833a0b0408381228147028c0ce802b05810cd60c18334845f114c225822f080314a422342d58a52127a117c63d045e0b5424e42238542060c309834d0696052c2da8222845f08bc22543598be6178c1c3422f845e110a01cc0390b110cd62c5834d0a9508be117833505aa0d6416a82ed06b508be117840088eb195422a422f8542114416a829b045d100619a84c30a521954200849a88df0c6c322440183060dde196838a866b0cd422541238056007c2f5840102450cd619a8475066a0ddc02281810a7a11bc15084c502de1212237c1830c410cd6221833508ad0dde1bb846f08eb165423a446f86ee060c26184d5092d0dde0c0857303020ddc19ac05d043e150216ac453066a094411d849108de12ac16a84a689230cd411d84a90af611d423c82a1092115ee2bf857b04a6115a2bdc1830af515fe11d845089530cd41298493852e194a19ac453066a096c123849308de060c23a852b08f2195423d4493866a096c2498247094e12ac32b84a88927096c12385290afe130c16a84928aff125c261c1830afd0cd6221844b030614a419a449186c2184a19ac3350afe124219ac335037a135426144b783b2083a19ac3350af20b8c25b433584ba087c02e833483030604329463580f618e2040c029010115ee06b82e10c4215ec31a4027804e196a330c5d50295165615084730306184c1a6814b0b2a16d6167838a89ab0a8431044c380ba135412284c308ea150617081830669135623884b7030615e419ac0d70a9618d426a81350a820cd4152805b07d60fb42ea83e1023a16d2024c04900e5197e0b5865c8c8306cc17b81cc877f19041bd4359877e0d6232ec48509020b6c244465b80560afa2d8c2730ca50ac614f85b084d709bc158826b0105196624d816b09110cfe19f849a8b1b0e1c2d783310b1919062ef86408caf0a8410181b9044519561d484ee8ca70dfc1bd8315078119460b584828c730a2404145e78302141a2cac2a10bcd13c61e685950226067218ec29709e20dfc18e83c0891b0ac4119447d891a127c0b7847c8ae718e4235447f88fe15cc247463b8c76111a04dc09b0579149631e84468a4312fc0b7848288c314842304327864e0a641bf428b846a02bc14585248c9f0c9c07b464d895205b425f464b87320dea324c39d09e1191e139858e836b06d419282ca85270aac119428585260a140ea46458c820dea321c08f00d1190614481d48c7f05b4225463d82da116231dc161089118e60b684788c6f0eac1ac441b8156106a29bc2910a6d04ae09581a48c6b035c0a8463385e2032c0754631851209c2317c3ab0a4d14ae1b0852a895f12bc0ce462d825e158a257c0a10a42117a256c4ad094e0b6c257447b88e211ec23a45df8bbe0de223dc47705b611ea01bc0370b1118ae1c4810d070918a604f801100d1189e03d815a8c4b0ee42ed4623818202ec14640818102029a310c5410a9509a61b582688097012c2274601808a1102070c2dd023e0382006c011001a180230fc3a90a25181606b8604867f124c16d8496860b0cfc182415f81ee057a0dbc1b70595185614c837c85b70b6c196861483ef07dc05182c08c3b0abc1c645af830a16ba30dc44b076e115230cc39706ad161629584ba860b161419e83048c2f00ec007806a8c2b06e4168461383060e22308c3230a69183e11984508c1b15a41ba431b85320c6c1bf40eb825203aa305c033042918260128021057d0d761dc835c8c0f034c06783c88c0b01540dc8227069e053a301c27b057918062ea83dc8bff08e411845fd83ee10e22fdc037007a0f1a1e5c39f079517e617a835a8bef09641d083588beb0bd41ab451d85fe14722f9c32f065613d22f8c2430a2d079e1d18358836f06dc19081e706fd17be0fa82be8bdb0cb416845eb867a16141b483868bd304840ce45e386d2178a2f3c203044517960c281150339178e1b584f48b0b07e42c245e180aa158c1a782248bbf07ac1bd45dd84e60dea2edc24b06b11766050855085ab06e416a42c9843a0b241bf422b847e08aa1f2c2d305a203541f281ba8baf0d341c345d5826604d41e342d585c6035c16a45d385420e122e8c3a10b35173e1d183568b9b0a6c2ba45cb8112024415e459d801a019a1e1c59d034106260988053031103161e180c48b9300f414645c78b4a014c03245c5824e067a199c333070d0c3604c805300d109f613e830d06e904fe09f80cd0889)) (q (ReplayFast.packedGroup 6 0x1ac15482bf0bde138c004821306960c1208bc08b0b71008e01185250046037e09f816f08b1008e011801d83b2007422a40d58296053406d80d90acd029e16781508103115c06f80810be2029a040c081014e093c28b80de810307ec04084b9030603540a18139030d03560fd8183097203541b0858501be06dc05340e78096050206fc0a701be038612780e681bf020407080df039a061c0fd81830b06047c08b81f7030907360708143814e095431b40e1814e0e040cc80e1049e0be4053854503e1039e17981b3039903860fd844e81bf07ec23940d583f612fa053c45701aa17fc07380d501c2029c17a835b0ab60cfc32f80df042e141a06ac0e701aa029a073c14103f6012a070c0e101ce07ec2ff847281cf03842ff80a701aa029c32a8081014e18bc0a1801503f612f425d811f05d2039a0fbc61f0905050e258801d096903860c180a7010203840fd847302860ea4142851e82870e0423d40e18caa18bc0a1865501c2181426041dd82c212620cdc1310ac5061e0fd84ba830b07ec25e4143896a10fc259413985421782073c5d90876039a070c381066a11ea06ac1fb0702066424a81390756143c32840c586220c2c21040a788ae02440fd84bf0ac21492048c16d0285020622b8441010206641c080490122025e02384f28103110404081fb03320e04024816d0c5e12fa040c081018a1252048c2590091020629480c50ac2118a00ec091003a060c2d5801d013a008c15a808106e20352048c023056a060c0a08033016e162a044c5d70ac5020619c8096803b07ec22b82d9004611040c182b5003a048408a8401081a0204048837681030f4c21a80e0803b060c01182b5033a0224040801d065e029c1c38343068a0fe41b4836b03ba1082040c3390306008c15a80970112020429b8346811302242d2834d0299038619680e10b1502de1b080b6808b011422340d381a607520bec4e506fd035605b83890b4e035208ec5d50299025e04b845881c30e2c2f6834d06d6053411082a6812f05b404b409d813a17a204bc0970226111a04bc09708b102de1b4836b016d03561c38389065e10a205bc34b016d025e0b68096818b07ec22b409780460ad40be80c508f2133424f82dd023e0cb41a2834303ba04741b4836b05a60f7c1e280d5012e10dc0ce8313030e03f4070411d865a0b7408f8343068a07742c585af030e07dc07080b903360472062c45508860cb41b08023056a0b7408f816f0b1606140c3827d068a0d0c0fb80e10abe066c1b98587006e03120bec17d05aa119a0bec38103f606641de817d093614a4232417d82fa11ac0b784ed08d105f6196836100460b7408f817d0b1616641a28179053607bc18d845f091e02b431382c7051e07520fdc0230c5e18f40fd41fd85ea13e20fdc1fb0a06111a0dbc2550a2d025e04b81b6822705bc08941fb83f618bc01141fb83e20bb401183b506ad038616e811f01c2039c06a81f7802200540fd41f183e211e419a84cc83e307c419a845483e3026c2b941db82da111a066c16f0199076618a83af050106ee0dd82d08197032c22140cd819a031c22241b7813a0f7207fc0ff02b9008e01183810332083418e40238b020e040cc820d036e008a04dc16f013506de1c08199041a04e40a1c447024705bc09f40238046116208ec4db00d503ee00a82eb01cd034e14c823a801b034c00640238046114a05bc27f0ad1008e05b82530046060c07d811d0ab6115208ec0a1023a045c0ce411d8caa11da011c1830045034608183fe8047094c18e80b7004609cc1bd83a908aa02840ce811f0137044c22140238142160c26f809b01a2008c03540d18b06137c068811389ae1112068c0a105620b0406884690c3e11dc08a812281a30284089811f03b6034403540cd819a11a2083c2df038502de0c180b681a30f4c21383ff002a07f205bc253027202dc1e080d10996143c24580fb8236160a068c3c10bba02840ce8371057a0a6c068811b02c6129431884e506f1034605082bd05420b0404d80a30562067407d8387067a124408384f107c6034400a82eb06b103461ee814303b206ec06840fb869612dc19940b7816e09cc2db40b784a604740db80dd0672028c050819d0582026c1588037028607640ed820f007a0d3c1a58387020e12441e680fb051a036405b41b784a6028408e8139058207c40f781f70136037419c8371033a043c1e881110bc60e1c194831505e20d2208ec253014204740db85b105dd0f4619985b307fd0bbe238819d021e0ac419c809b0582028c0f7814303b2083c1a5838706520c541778348836f094c050811d056204e42d88371057a0b0414d81f107a2058c2368631036d0f4604d8491070e0cce1b6836906d605dc20384208647058c224414383fa109421183df07b60da4199411d8272094c18e85b10142067408e8113022e0ce41b8809b057a0b041f083db03de1014211817706da0c8c0fe81d902850346170821501a217ea0a1c117021e0c540a182ef06920ca41c3414389020334305814286470db40f8832286b301ac03480e3007a10e2191c0a1033a04742c640df85ea0c8c06f431d8272111a18dc6010281094e12980490272180422f4253827201240a0845e827304e4225423b86420dfa111c60900d104e631e844f0272114a0dbc31b03a904e60c181388303) (q (ReplayFast.packedGroup 6 0xd9c2a3400d825e003200bc62d001b1584223400388a6110402a83530062087c131825f000a0894151820d002e158c3168151069a04cc09a800d0886036c04883c90006027c1f4802c802f110402a83530062087c131825f08a6016400284d3002e0894151829b037a06cc01d810901ae110c04884e3013e009429d82c0807705e422d831905a5005e16b82e105b20b3422184550366053c0e8812f088e18cc045804f089500162298059037a01541a7834b041608242b1814f00760a8c002809f00d2009416082730285001608483db07aa01e40328069000a181c00b407982120f8420583d308b6028415c844b0322192422c837502ce031422384450a22035c221403b869e158c02a814f0212082c22981bd01ae0364221807500f20f240488067007601fa048c005000e146c03fc533088d01e608b8079000a08ba03ac09f0445016602a82a1013608941a7834b032a053a018c05900fe00c429680330aba012a018c03300ea11042298447025e146c04883810462114402a808d0c5a053c0338065021202cc01080070142151c1e48155041600c2048c0750882114c22d819b0a590166296807f00ea110422980550312113c04980a100b213a40328069057a0b04002829d004a02440a8811d033a040c1ee409182f205ec0bf84490122056422c40938312113c03a844100aa01fc229844b0282111c097862d029e04240cd845b01b2192422c81670372082c0dd809301320af20ddc5470322027c204806500d2001414641b980aa04bc0a780d70886134c0dc86410899066e02a812f029e0a8404d82250696065616785d2831301d4220807f0aba00fc0a0844680ff114c03a84410462114403f803304e6086c227800104f6142c22584590542028e1bd839d08b501fe1398055011a01fc0338065089e008415c822509a20d3c105814f0212086c02584470146146a03fc50b00aa155a03ac07f00e905de22180bf030d01fe0398177088e01fc05580d1089605ac0c3c507088905f6055807482ef04dc022807282c70b6422a408b85ae0c5404582ca82c3143c222401d803a113a0afc3bb03fd056627381590c4e193c0ea415784da07520a9c56308a208d4145822d0b9a116a0a5c3970c39050e0d9821c805f10ac2f9802f068504fe1d68397009100d6186812f0c52019c0a7803b006a181a09cc30f086504861b684f6823f0a44280408d80a6019408b808d09a101f60a0807d02bd046e1798356822b08d42794111848e08c2047c14f0296023c02d40d18a4a112a066c11b068d02d601085a2813b0a84285409b854208a2021c1090a8d00be1c2838b020a178a016c06500d20014021802f005a0d42048c0a1057a024c1f08431079a0f9c1ec83dd05820004154816d00aa019403480050baa010c0a7820b09a6070406b801681170b8406540798116190a027c47d009e0334270404f80021482011c02308ae013c1cb850e809f110c31e84ad0045009e2b285ee804700040118457072e0dec14b844e804711f400080e6803f0e842ed40018002008c22d4001803e02440cc8001004e0284088819501a1009e00f80010046024404d81390332009c21e819d013a04440ca804f02c2126403c81310169013e09c819d022a027423f80f9009d044609c811102c2066c24b4111891e18b425040d183ba128a000c01f012214bc00080a10946058c2f384868003009c04d801f01a204e40ce809d004610f40a0803300f20c8c00040b5807a0352013c091003e04e405a819d028612940b181310312158c0a6814b00a2040c01383ff0b0e10e2000c121022a04e421e802300ca014c02a8000803f007c05080d188a614bc04840b587360efa00fc01f0272067405a809d0236045406840f3800e005a068c153012214bc027c139009e00fc20685710832146c0298051014702cc00383c8809f04e41b8849902ee100c20283e100a6013c0a680a30aa902d600f80b501f204e40ce80910286126c2068571083204fc029854301a102d600f80910286196200fc0910a5e04dc0a983710272007c07c811302ee10140a0803308a6115404e819d0aaa045402983e0803f04e405a81410066007c0ce40b5812214bc09b815306e204e40ce813902360454090848702ee100c20283e100a605342aa8135014704cc2e4401f80460244297813900d601942a1805300aa050c24484c1098e044400f859707c210c415482bd04e605f203cc1f30262052c0818189079a0f742b18597023e13d40798303030d009e0508139033a008c0518543004e09e413a806b055200f4217842d051a0fbc1ef80b500f20dbc0ab418787c6158c2fd818705b206ea09fc12f007e04fc060851a827f04e42d485c08247159430140cd81ba033422c409b827e026a089c3990a25026e22c81db08b2026c0918113088604e4229843f08a9026e09184570ba2026c089844308a205be302844c813705bc115809b039a114c29e80330bb211320e6c1390ad614c2091c45903b6048c26781b7873e13ba0c3c18700d506560ca8390830f004c00780d4830b07fc13082c4827f04fc22b4143873211ba09fc397077d04e60bd8449012205e409c40918122116209cc1590c4e03dc19381d481eb0814108401f855a18c2000c01f07fa0f8421883cd07b201ac2cb811f055203d42f78001002d047e1f084310b2e) (ReplayFast.packedGroup 6 0x10741f6840f0c46146c02084d9019e023c10f825d037a06b2006c00708b218fc22380df0895001e0018007001a0114225816b0bce1112006c00708960034222814102d6111a006c00d012a112c00b8025033a043c06480e8804b009422540178006003404a844b0092110c00b802582f205ec224832703aa0a2403d837f01fe021200bc43d02261152006c06f0005001e001800b000e11440018031048a113400580ab08a601bc019851b0172003407480ef0a12043c09482d7088a115407e8576801b000c00580330a36110c0bb80bf05121114308848c801702ac022806e800f179c002803106a6087c12e844f000e00cc2ae851b04e602e40258176800f111400180ab02ca112431a80d2800b0014001804707e5001600280d100060124225803104a21134229829706fe192c183845503ea0b940668186800b13ac001c453088200141a7812f088e001c001800b002e113a005c001042215b4225827301461162001c00502621124003845b000611442208031001608dc227800108960a0c09a8133007a0a342018001025e04c407b80f902e5002e002812f001a111a003c005025e111c09a8133069e0d340018451088200c422980070c560e240c7814700ea0f24012803d089e08dc00584e0804b019c0078009089a084c11b844e800f000c017400580061104018845306a60014013844f04ca06f40168447007e15c4032851b00a2001c01a8059004a09ec01b4025807e0b0410a81ef004a069c0e582d701aa0e0c0a482d2806f06f42b8803f0a36019402880590002112c139803700a6111201bc0b901fa02fc2218043006e013c22a4059800e180c15e860904e6014c22280bf017a08ba029c50708b100d6000844b08b6183c14d8603057a191c22c402d88a6009c227800500061144016812308b100b62298441004e113c000844b000a000c228802d089200d413980a30aca048201ac2bd005f0a6c307402d88a61104013844f0002112c1a9803104ca00140018035005a09cc13a858f06f6116c1d8845505b2013c15f81f9005e014c0c7814c809f0adc29c402d88a61104013844f0002112c1a9803104ca001400182bd05820a6c027845b00b20ec422a81f903e600b202cc37b0bbe055c0bc854b0886144403e404f873a1462016c2d9053e0a942f981bd005900d6000844b037a0c1c1bf853506f209cc22d83b1057a0b04152845505b207e419d802d89f60f942214027800611440188237089a00142298035005a009c18a8454805b000c2288453005a0dfa01ac035000a005c229844708b2000c2288031046e1134068816702e211140278059004e115418f806103a90166229800308a200c411b844d0892013c02f837300c20164226810f024a049c2bc857708a90186224827105360ab42be862680bf013c15e855905361154138812700b315340ea404f850e0a540ea4035800a11040018451006208dc2268017088e185c22980b90a3600cc0278459005a111c05c844102e2111428d8033000611440188237089a114c10e81a70192110c2bc8015006a038c2fe81c2809f0a5c164401789c211040018451006208dc005c44d001602e400b80ca805b09cc2b282bc802f005422e400b85d6032a002c00b088e0014006c3530062158413240058016111c220800500c2114c04c809f000606f427d844305c2152c06b80e5020a0032005c441000a018402f84530142112c04c809f012a00c41a9851b0172002c132802d0832005c221804b85ee03ba021c2fd01d500de16b8036805b110428d805102f205240168043079a063422d82d908aa0e940d0404385ae02e43118443006f03b40948162805b05e428d8003007600dc016403b8886107c0724037806e0e7422c81710a1a111201bc1a3071e043c09481250652115422280fd068500b60de845b031a00361e984170b7d002e00184510466000c2288031046e1134220800500be146c05c806108a602842258099013e003420c80170886002c076810f0252049422a844503ea0b9407e834680170b5c06a800b03860bc40fa8454802f030421c400d800611442258149001a0634086845b0c920ab422c8171088a146c05c81d5036a0b5c169400d82f2005c22d826f0316056c224400588a611040508099013e000c228803106a605340a7817902120f6c1fd8005089a09942b08447001a00b4031800f0a3602cc00b845b0a7e1124119826f02ba03dc07c80c2802f005c225402d88a611040a6814f000a0d4c0018109006209942b0844708a202842258099013e02540338033046609ac00bc3810c92151c0b38458801b005401a400588a6110404f809902120f8420281790142112c04a800308a200c40de8237089e001422c800d02ea0f6c1ea83e107ee0294033851b040e03ca006c53f08b60e740d04005813e026408483dd0142112c13d8037000a059c0b48447088a144422180cf0c0e17ec2ce400584f600dc04c809f02120f6c1fd83e1080a0fdc1f883d30142151c03b839504d203140b980a5027a019c10380070166030a001c4410062114c1a9821f00aa097c106805908b6000c019808d00ca027c050804b0896111c324812f0c5a11640a781670085000e229844106a600c410f826300b2097c02a8005044a000c034845b0142112c3248459013e0a741518055002e00340a7810900f2)))) (q (q (ReplayFast.packedGroup 6 0x5c2274009801207a40f58218802f005c00540138016004c221801d804a0072009c1d3001600240f281eb0006115c1dc80b108820b0c010844d002608c41594021801600240f281e90006115c12a81c8801700240f281e90006115c005844d05e6072a00dc44b0046005400d400b8012002c22981f50012000c22b8321064a11642228171088e07f422182e30271002e18b84548013000c22b800b0012110c01082f5004f000c22b844b0102116c07880ef0c3204b406380d08047000c040802308b5003600184570362093c00640218042114c00484430016000c22b802708a200b422682ff0362093c12d844f088200bc04e845a805f000c2e78456805b00840e98027055e11440018457001600b41d18337071900b622a802b85b6116a014c00308ae0bfc12181b0804f000c22b80090886009c1d185f4804f00840e9848c80430024221800308ae0084012844b0102116c1d084dd00461102012c0030c4a115a010c00308ae113c00e82590882007e000844b077217d200ec00308ae006422582f506b9006622780178006115c040800108b617dc22040098016000c22b80090896020422d8019003a11042fb800308ae112c00e844104b60cdc11881d3002d007600184570002113c0d7824f0392078c10c40198006115c004844b0102116c226801900020054227801d0462114400d801f08a50076000844f0006115c125823908a6114400dc055014201a200cc0090016110400c801b0c0201ca00dc0030012112c040845b08ae006c1cb86148037002406840198006074c22b824704b20cdc00bc5290006115c225808108b6052c06840098006115c00483a300160cdc00b8449026216f42a5401783260e3a009c2930c0a1142008c6050a59002600580d708b6115419682dd05a5001e00180070012112c007c08108b5002e00184570016116c040854908950036227825b00021102005c003036e115a004c0030796115a003c00308ae0bec27e40058006115c302854f0881000e0018005000e00240cc80d10a5e066422d819702b20072004c005088e04bc001844b0012113c08f8459001611040a980af02e211140bc81a1074e116c0c6818f082a115415a819f024a110c173800f0066146c00680bb018205242b380110075003e00284470006112c004844f023e11640b88445015e04bc005844102a605e40cf81250886043c0d083a708b606340c782b5022a13cc228824900aa1134006813b01f5003603280b500cd002e1268096801300142238003001201c41488458801300142238003056a0024019800f08b602dc006800b0a360834026844b015e004c0bc840d08320e24059829b04ce0b14120825708a21134101851500ae06ac2e140138006002c22580af0341003e0058003089602bc0078006801b002c001844b015e001c006845b001f064c0d0400d8006002c0048033089602bc15a80b706620f0a005c005088e0024019851b0172112c097800307660e9c1dd845908b611540b88361088a09f4284844305ce00342d080c101760d8431183c7083a0cac184838706820d0c01585ba8013000c22580af000e001422380090766002c22c400d84ee03d2004c005088e000c22580af000e0024005c07102e2020c04380190889002622580af08b20a441be808703da014c00d40078012001c2254009800a18ea003c449000a111c0018167000e0ecc22c40078892059c2938458800b039c001820d000a1144003800108820904116829b0556116c0c18575003a1162003c4df0006001422880070526116a003c44b00060014228800708820ad405b8009023e05e422c85750b8e000c228829b045a08f422682b5016e0e1c2d6842d086210d41fc800b01520f84035810b001e1982005c42d0006114414d822d047a1134133801300d600a408381a906620f7a004c00508a208cc14d8003056a02dc1c280af03420eec1968454800f090427f4005800a112c000844100061804056806e800b080c10f820d026e000c1a980af0016110402a850b044e0a6c0028007023e1164004845b074e0b141638261038e06f40064009800604dc0058441000e047c22c80af000a005c1dd82030011005e220850b0536080c10f820d00060d4c0c28008801b142c14d844d02be115402a82030012116c1d382c5058e07bc0e2800d06820ca41c98179014d0036183830f0b3e1112004c45506c20cb404482d3028a0d42003c273043e04040a04005826e002c2208005006614cc1708442800b080c02a82270006066415a808d0426077c0328067037e008400480a908220fd2001c005089e000c02e803108a6001c22c827b001a002c01c81670892005c0bc8193081a106422d857d0b9614ac1b08395053e114402d8387048a0fac1f6810b060211341ef83e10b2606a41608021020d005e001800d0016001c22c8171088a114c002844f04f6059c224819900e202ac00b82150066020c043801980f600640ea4017801a000c0058005089e001c22c8171088a106c221812f004a009c00b83650825009e00680030016114c002844f000e116413d81670892066403880ab03ae078430680330302020a012c003001a002c003845902e211142298005089e09ec055836306ea0c242e28454802f00142278003001a002c229800708b209ec01c812f00ba00c41a983cf078a) (ReplayFast.packedGroup 4 0x110400ec2db0222114200cc0170746116c1d68459000a114c13d81990c3607d404e84510aca0aea006c44f000a114c00b800d08960e8c1db845b0032090c12d8451013a110200cc005002e0bcc0d8400d800a005c001808108b60e7c179800c802b044400b40118022110400a844b080205b40b5801e802b00442208015089a110c00b855308a20064223817d003a0fca00fc16108b1007606b806d034205e420c4019802e0064176845505b6116c0f3801705da0504276806d025500661ab8016802b005c179835e8023113c2218017002211442c8844d01ae0b8c00c8447007e0054000844b003a043c072401d834a02542a840198886004422880170b22113400a82e301ae13bc22a84ed02321112008c013089a046c00b4005802e001411f825504b2114422684410026005c00282590882092c00f844e800b005c001800501ba0044225802301020064220845b07421372008c01d000b005c00280b10882110c01080110899008600b80050772166a002c0170006112c040845b0742110c002835508990016001844b0102116c1498451002e0e8400240178006115a005c00708a90026005800308ae002412c824b0882113c000844b0772005c2fa8442802f002c001845704b2110411f8451004205ba009c60508850026009844b0012)) (q (ReplayFast.packedGroup 3 0x3e000801700061104017845b000e001422980290a3a114404e844e801b0004005832d05b611442b283848007000400380268003000400b800301c21132001c0030002005c00680010022004c228400d89ba1102001c001002211440028453002e000c0068459075a04fc00d84408007005c00184550c360e7c007400d800200442288017001a112c1d1802a802317fc00b400d800206641b8800508a6005c0688529088217fc00d84508003005c001844f0022003422680190896020422d83970002114410180150282034200ac459000a114c13d8033042100062258001002a110200cc01703320e8c30d845b0032) (q (ReplayFast.packedGroup 1 0xbd4000800b002e000c017845b001a001400e844c800b003400480050002001c100801704b6073a006c003002e00bc22d852308b20d84007800d0899) (ReplayFast.packedGroup 0 0x1002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1184660 : (runProg 5 (evenMask 217) (s1184660,get4 s1184660 0) p1184660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h44 h50 h58 h64 h66 h73 h78 h92 h113 h114 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u3 := (R u67 Z88 67)
  have u68 := (R u71 (R u67 (R u65 Z115 65) 67) 71)
  have u75 := (R u71 (R u67 (R u65 Z125 65) 67) 71)
  have u83 := (R u71 (R u67 (R u65 Z126 65) 67) 71)
  have u99 := (R u71 (R u67 (R u65 Z127 65) 67) 71)
  have u72 := (R u71 (R u67 Z319 67) 71)
  have u79 := (R u71 (R u67 Z327 67) 71)
  have u87 := (R u71 (R u67 Z328 67) 71)
  have u91 := (R (R (R (R (R Z1391 u75 75) u83 83) u89 89) u92 92) u123 123)
  have u27 := (R (R u67 Z3906 67) u91 91)
  have u33 := (R u67 Z3913 67)
  have u39 := (R u67 Z3919 67)
  have u103 := (R u67 Z3920 67)
  have u51 := (R (R u67 Z3930 67) u115 115)
  have u59 := (R u57 (R u51 (R u27 Z3014 27) 51) 57)
  have good : Claims4 f s1184660 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2061 u72 72) u103 103),Z3550,(R u1 Z6 1)⟩,⟨(R u78 Z696 78),Z2358,Z4005,(R u78 Z696 78)⟩,⟨(R Z1128 u94 94),(R u37 Z2703 37),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u27 Z1559 27),Z3211,(R u27 Z1559 27),(R u27 Z1559 27)⟩⟩,⟨⟨(R u7 Z339 7),Z2188,Z3670,(R u7 Z339 7)⟩,⟨Z777,Z2388,Z4057,Z777⟩,⟨Z1202,(R u114 Z2796 114),Z1202,Z1202⟩,⟨(R (R Z1655 u92 92) u94 94),Z3296,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩⟩,⟨⟨Z460,Z2256,(R u67 Z3896 67),Z460⟩,⟨Z878,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4143,Z878⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R Z2880 u64 64) u184 184),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z1825,Z3315,Z1825,Z1825⟩⟩,⟨⟨Z551,Z2273,Z3945,Z551⟩,⟨(R (R Z992 u28 28) u148 148),(R u51 Z2656 51),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨(R u30 Z1501 30),(R u57 Z3106 57),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u37 Z1911 37),Z3386,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z2076 57),Z3609,(R u1 Z39 1)⟩,⟨(R u7 Z710 7),(R u78 Z2365 78),Z4013,(R u7 Z710 7)⟩,⟨(R u7 Z1146 7),Z2755,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u27 Z1565 27),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3742,(R u7 Z343 7)⟩,⟨(R Z782 u14 14),(R Z2408 u39 39),Z4070,(R Z782 u14 14)⟩,⟨Z1226,Z2806,Z1226,Z1226⟩,⟨Z1723,Z3301,Z1723,Z1723⟩⟩,⟨⟨Z482,Z2260,(R u67 Z3908 67),Z482⟩,⟨(R u114 Z903 114),(R u114 Z2586 114),Z4151,(R u114 Z903 114)⟩,⟨(R u27 Z1358 27),Z2908,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z1866 u68 68) u99 99),Z3321,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z2299 u173 173),Z3980,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1017 u68 68) u83 83) u92 92),Z2666,(R (R (R Z1017 u68 68) u83 83) u92 92),(R (R (R Z1017 u68 68) u83 83) u92 92)⟩,⟨(R u30 Z1509 30),(R u57 Z3116 57),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u101 Z1937 101),Z3417,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3635,Z158⟩,⟨(R u7 Z723 7),(R u78 Z2371 78),Z4019,(R u7 Z723 7)⟩,⟨Z1184,Z2773,Z1184,Z1184⟩,⟨Z1577,(R (R Z3260 u123 123) u125 125),Z1577,Z1577⟩⟩,⟨⟨(R Z410 u137 137),(R (R (R (R Z2220 u75 75) u99 99) u105 105) u123 123),Z3754,(R Z410 u137 137)⟩,⟨Z803,(R (R Z2432 u79 79) u103 103),Z4105,Z803⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u51 Z2817 51),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u114 Z1750 114),Z3305,(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩,⟨⟨(R u27 Z496 27),Z2264,(R u67 Z3924 67),(R u27 Z496 27)⟩,⟨(R u51 Z921 51),(R (R (R u51 (R Z2615 u49 49) 51) u59 59) u179 179),(R u51 Z921 51),(R u51 Z921 51)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3327,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R (R Z594 u68 68) u75 75),(R (R Z2325 u105 105) u125 125),Z3987,(R (R Z594 u68 68) u75 75)⟩,⟨(R (R (R Z1021 u68 68) u83 83) u92 92),(R u114 Z2686 114),(R (R (R Z1021 u68 68) u83 83) u92 92),(R (R (R Z1021 u68 68) u83 83) u92 92)⟩,⟨(R u30 Z1518 30),Z3158,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2022,Z3446,Z2022,Z2022⟩⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R Z2164 u105 105) u122 122),Z3661,(R u78 Z293 78)⟩,⟨Z765,(R u78 Z2375 78),Z4027,Z765⟩,⟨Z1195,(R u114 Z2792 114),Z1195,Z1195⟩,⟨Z1606,Z3292,Z1606,Z1606⟩⟩,⟨⟨Z450,Z2252,Z3823,Z450⟩,⟨Z864,Z2439,Z4132,Z864⟩,⟨(R u30 Z1293 30),Z2859,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u51 Z1773 51),Z3309,(R u51 Z1773 51),(R u51 Z1773 51)⟩⟩,⟨⟨(R u27 Z512 27),Z2268,(R u67 Z3936 67),(R u27 Z512 27)⟩,⟨(R u51 (R u27 Z932 27) 51),(R u51 Z2652 51),(R u51 (R u27 Z932 27) 51),(R u51 (R u27 Z932 27) 51)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u37 Z1906 37),Z3353,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z2340,Z3997,(R (R Z621 u5 5) u14 14)⟩,⟨Z1076,Z2690,Z1076,Z1076⟩,⟨Z1553,(R (R (R Z3206 u94 94) u122 122) u125 125),Z1553,Z1553⟩,⟨Z2031,Z3475,Z2031,Z2031⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z2067 57),Z3601,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R (R u78 Z701 78) u94 94),(R u78 Z2359 78),Z4008,(R (R u78 Z701 78) u94 94)⟩,⟨(R u7 Z1135 7),(R u37 Z2716 37),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u27 Z1560 27),Z3231,(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3689,(R u7 Z340 7)⟩,⟨Z778,Z2389,Z4058,Z778⟩,⟨Z1205,(R u114 Z2797 114),Z1205,Z1205⟩,⟨(R Z1656 u94 94),Z3297,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨(R Z465 u14 14),Z2257,(R u67 Z3900 67),(R Z465 u14 14)⟩,⟨(R Z887 u50 50),Z2482,Z4144,(R Z887 u50 50)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z2881 u64 64) u184 184),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R (R Z1844 u44 44) u164 164),Z3317,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩⟩,⟨⟨Z557,Z2274,Z3951,Z557⟩,⟨(R (R Z994 u28 28) u148 148),(R u51 Z2657 51),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,⟨(R u30 Z1502 30),(R u57 Z3110 57),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u101 Z1933 101),Z3388,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z2080 57),Z3610,(R u1 Z45 1)⟩,⟨(R u7 Z713 7),(R u78 Z2368 78),Z4014,(R u7 Z713 7)⟩,⟨(R u7 Z1148 7),Z2762,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u27 Z1566 27),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z2217 u99 99) u105 105) u123 123),Z3746,(R u7 Z344 7)⟩,⟨(R u78 Z796 78),Z2414,Z4071,(R u78 Z796 78)⟩,⟨(R (R Z1231 u72 72) u87 87),Z2808,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z1727,Z3302,Z1727,Z1727⟩⟩,⟨⟨(R u78 Z485 78),Z2261,(R u67 Z3910 67),(R u78 Z485 78)⟩,⟨(R u114 Z905 114),(R (R u114 Z2593 114) u122 122),Z4162,(R u114 Z905 114)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u57 Z2924 57),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R (R Z1867 u68 68) u99 99),Z3322,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z2304 101),Z3981,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1018 u83 83) u92 92),Z2667,(R (R Z1018 u83 83) u92 92),(R (R Z1018 u83 83) u92 92)⟩,⟨(R u30 Z1511 30),(R u57 Z3117 57),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u101 Z1939 101),Z3424,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3641,Z159⟩,⟨(R u7 Z725 7),Z2372,Z4022,(R u7 Z725 7)⟩,⟨Z1187,(R Z2778 u50 50),Z1187,Z1187⟩,⟨Z1583,(R Z3262 u123 123),Z1583,Z1583⟩⟩,⟨⟨Z440,(R (R (R (R Z2222 u75 75) u99 99) u105 105) u123 123),Z3756,Z440⟩,⟨(R u1 Z814 1),(R (R Z2434 u79 79) u103 103),Z4107,(R u1 Z814 1)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2821,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u114 Z1752 114),Z3306,(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩,⟨⟨(R u27 Z499 27),Z2265,(R u67 Z3926 67),(R u27 Z499 27)⟩,⟨(R u27 Z922 27),(R (R (R u51 (R Z2616 u49 49) 51) u59 59) u179 179),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1447,Z3052,Z1447,Z1447⟩,⟨(R u101 Z1891 101),Z3328,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u92 92),Z2329,Z3990,(R (R (R Z596 u68 68) u75 75) u92 92)⟩,⟨Z1041,(R u114 Z2687 114),Z1041,Z1041⟩,⟨(R u30 (R Z1521 u14 14) 30),(R u30 Z3178 30),(R u30 (R Z1521 u14 14) 30),(R u30 (R Z1521 u14 14) 30)⟩,⟨Z2025,Z3469,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R Z2166 u105 105) u122 122),Z3663,(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z768,Z2382,Z4030,Z768⟩,⟨Z1197,Z2793,Z1197,Z1197⟩,⟨(R u30 Z1609 30),Z3293,(R u30 Z1609 30),(R u30 Z1609 30)⟩⟩,⟨⟨Z454,Z2253,Z3854,Z454⟩,⟨Z866,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4133,Z866⟩,⟨(R u30 Z1305 30),Z2862,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z3310,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R Z515 u3 3),Z2269,(R u67 Z3938 67),(R Z515 u3 3)⟩,⟨(R u51 (R u27 Z935 27) 51),(R u51 Z2653 51),(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u37 Z1907 37),Z3382,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u78 Z635 78),Z2341,Z3998,(R u78 Z635 78)⟩,⟨(R u30 Z1078 30),Z2691,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u27 Z1554 27),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2033 u39 39),Z3488,(R Z2033 u39 39),(R Z2033 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u57 Z2070 57),Z3602,(R u1 Z37 1)⟩,⟨(R (R u78 Z703 78) u94 94),Z2361,Z4009,(R (R u78 Z703 78) u94 94)⟩,⟨(R u7 Z1137 7),(R (R Z2722 u49 49) u181 181),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1562,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1562,Z1562⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3690,(R u7 Z341 7)⟩,⟨(R Z779 u14 14),Z2392,Z4061,(R Z779 u14 14)⟩,⟨Z1219,(R u114 Z2798 114),Z1219,Z1219⟩,⟨(R (R Z1658 u92 92) u94 94),Z3299,(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩⟩,⟨⟨(R u78 Z478 78),Z2258,(R u67 Z3902 67),(R u78 Z478 78)⟩,⟨(R Z889 u50 50),Z2484,Z4145,(R Z889 u50 50)⟩,⟨(R u27 Z1352 27),(R (R Z2884 u64 64) u184 184),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z1855,Z3318,Z1855,Z1855⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2275,Z3956,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R (R Z995 u28 28) u148 148),Z2664,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨(R u30 Z1505 30),(R u57 Z3111 57),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u101 Z1934 101),Z3390,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨Z155,Z2117,Z3613,Z155⟩,⟨(R u7 Z714 7),Z2369,Z4015,(R u7 Z714 7)⟩,⟨(R u7 Z1149 7),Z2767,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u27 Z1571 27),(R (R Z3258 u123 123) u125 125),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z2218 u75 75) u99 99) u105 105),Z3752,(R u1 Z395 1)⟩,⟨(R u78 Z797 78),Z2420,Z4075,(R u78 Z797 78)⟩,⟨(R (R Z1232 u72 72) u87 87),(R u51 Z2811 51),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3303,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z2262,(R u67 Z3916 67),(R (R Z490 u66 66) u73 73)⟩,⟨(R u114 Z908 114),(R u51 Z2604 51),Z4163,(R u114 Z908 114)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u57 Z2925 57),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R (R Z1868 u68 68) u99 99),Z3323,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩⟩,⟨⟨Z585,(R u101 Z2311 101),Z3983,Z585⟩,⟨(R (R Z1019 u68 68) u83 83),(R u114 Z2684 114),(R (R Z1019 u68 68) u83 83),(R (R Z1019 u68 68) u83 83)⟩,⟨(R u30 Z1513 30),(R u57 Z3118 57),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u101 Z1941 101),Z3427,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3645,Z161⟩,⟨Z758,(R u78 Z2373 78),Z4025,Z758⟩,⟨Z1191,(R u114 Z2790 114),Z1191,Z1191⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z3263 u123 123) u125 125),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩⟩,⟨⟨Z443,Z2250,Z3757,Z443⟩,⟨(R u1 Z823 1),Z2435,Z4110,(R u1 Z823 1)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u51 Z2824 51),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u114 Z1755 114),Z3307,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨(R u27 Z503 27),Z2266,(R u67 Z3932 67),(R u27 Z503 27)⟩,⟨(R u51 Z924 51),(R (R (R u51 (R Z2618 u49 49) 51) u59 59) u179 179),(R u51 Z924 51),(R u51 Z924 51)⟩,⟨(R u30 Z1450 30),(R (R Z3099 u122 122) u123 123),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3351,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u92 92),Z2330,Z3991,(R (R (R Z597 u68 68) u75 75) u92 92)⟩,⟨(R Z1044 u5 5),(R u114 Z2688 114),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u30 (R Z1523 u14 14) 30),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u30 (R Z1523 u14 14) 30),(R u30 (R Z1523 u14 14) 30)⟩,⟨Z2028,Z3471,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z2168 u105 105) u122 122),Z3665,(R u7 Z305 7)⟩,⟨Z775,Z2383,Z4031,Z775⟩,⟨Z1199,Z2794,Z1199,Z1199⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3294,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z455,Z2254,Z3866,Z455⟩,⟨Z869,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4136,Z869⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2869,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1818,Z3312,Z1818,Z1818⟩⟩,⟨⟨Z546,Z2270,Z3941,Z546⟩,⟨Z970,(R u51 Z2654 51),Z970,Z970⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z3103 u92 92) u123 123),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u37 Z1908 37),Z3384,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u78 Z685 78),Z2346,Z3999,(R u78 Z685 78)⟩,⟨(R u30 Z1094 30),Z2692,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z1557,(R (R Z3208 u94 94) u125 125),Z1557,Z1557⟩,⟨(R Z2034 u39 39),Z3524,(R Z2034 u39 39),(R Z2034 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u57 Z2074 57),Z3604,(R u1 Z38 1)⟩,⟨(R (R u78 Z704 78) u94 94),(R u78 Z2362 78),Z4010,(R (R u78 Z704 78) u94 94)⟩,⟨(R u7 Z1139 7),Z2753,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1563,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1563,Z1563⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3696,(R u7 Z342 7)⟩,⟨(R Z780 u14 14),(R Z2404 u39 39),Z4067,(R Z780 u14 14)⟩,⟨Z1223,Z2799,Z1223,Z1223⟩,⟨Z1712,Z3300,Z1712,Z1712⟩⟩,⟨⟨(R u78 Z479 78),Z2259,(R u67 Z3904 67),(R u78 Z479 78)⟩,⟨Z901,Z2485,Z4149,Z901⟩,⟨(R u27 Z1353 27),(R (R Z2885 u64 64) u184 184),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z1861,Z3319,Z1861,Z1861⟩⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 Z2278 37),Z3958,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R (R Z996 u28 28) u148 148),Z2665,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨(R u30 Z1507 30),(R u57 Z3112 57),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u101 Z1936 101),Z3415,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3632,Z156⟩,⟨(R u7 Z722 7),(R u78 Z2370 78),Z4018,(R u7 Z722 7)⟩,⟨Z1182,Z2768,Z1182,Z1182⟩,⟨(R u27 Z1572 27),(R (R Z3259 u123 123) u125 125),(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z2219 u75 75) u105 105) u123 123),Z3753,(R u1 Z396 1)⟩,⟨(R u78 Z800 78),(R (R Z2430 u79 79) u103 103),Z4078,(R u78 Z800 78)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2815,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1749,Z3304,Z1749,Z1749⟩⟩,⟨⟨Z494,Z2263,(R u67 Z3922 67),Z494⟩,⟨(R u27 Z919 27),(R u51 Z2613 51),Z4165,(R u27 Z919 27)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u57 Z2928 57),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R (R Z1869 u68 68) u99 99),Z3324,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u92 92),(R u101 Z2317 101),Z3984,(R (R (R Z593 u68 68) u75 75) u92 92)⟩,⟨(R (R (R Z1020 u68 68) u83 83) u92 92),(R u114 Z2685 114),(R (R (R Z1020 u68 68) u83 83) u92 92),(R (R (R Z1020 u68 68) u83 83) u92 92)⟩,⟨(R u30 Z1515 30),(R u57 Z3123 57),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2011,Z3443,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z2154,Z3651,(R Z164 u3 3)⟩,⟨Z764,(R u78 Z2374 78),Z4026,Z764⟩,⟨Z1193,(R u114 Z2791 114),Z1193,Z1193⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),Z3291,(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩⟩,⟨⟨Z444,Z2251,Z3810,Z444⟩,⟨(R (R Z833 u49 49) u145 145),Z2437,Z4111,(R (R Z833 u49 49) u145 145)⟩,⟨Z1288,(R (R (R (R Z2855 u87 87) u103 103) u115 115) u117 117),Z1288,Z1288⟩,⟨(R (R Z1760 u66 66) u97 97),Z3308,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨(R u27 Z509 27),Z2267,(R u67 Z3934 67),(R u27 Z509 27)⟩,⟨(R u51 (R u27 Z926 27) 51),Z2647,(R u51 (R u27 Z926 27) 51),(R u51 (R u27 Z926 27) 51)⟩,⟨(R Z1473 u157 157),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z1473 u157 157),(R Z1473 u157 157)⟩,⟨Z1905,Z3352,Z1905,Z1905⟩⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z2335,Z3995,(R (R Z620 u5 5) u14 14)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),(R u114 Z2689 114),(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117)⟩,⟨(R u30 (R Z1525 u14 14) 30),(R (R Z3205 u122 122) u125 125),(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2029,Z3472,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2170,Z3666,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z776,Z2385,Z4032,Z776⟩,⟨Z1200,Z2795,Z1200,Z1200⟩,⟨(R (R Z1653 u92 92) u94 94),Z3295,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩⟩,⟨⟨Z456,Z2255,Z3868,Z456⟩,⟨Z875,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4138,Z875⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2875,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z1821,Z3314,Z1821,Z1821⟩⟩,⟨⟨Z547,Z2272,Z3942,Z547⟩,⟨Z982,(R u51 Z2655 51),Z982,Z982⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z3104 u92 92) u122 122),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u37 Z1910 37),Z3385,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u78 Z691 78),(R Z2353 u14 14),Z4001,(R u78 Z691 78)⟩,⟨Z1112,Z2693,Z1112,Z1112⟩,⟨(R u27 Z1558 27),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2054,Z3545,Z2054,Z2054⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1184660 ok1184660)
