import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (lf 59926672416781) (lf 16175079633) (lf 62129722662957)) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (lf 132504104607889) (lf 8255152219) (lf 13577312605488510992432)) (node (node (lf 1279072873855819788) (lf 125355600674856) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 16980123805) (lf 140202833862871) (lf 17114833147)) (node (node (lf 8265006124671624773776) (lf 139653010145376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14295867589) (lf 13208364209916567142438) (lf 3326223))) (node (node (node (lf 11342651529) (lf 3244369) (lf 11342651529) (lf 11342651529)) (lf 7449468971) (lf 981902380739747986) (lf 139104396091621)) (node (node (lf 30238650327059) (lf 3473785) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 68725718605909) (lf 1007667)) (node (node (lf 6375858207) (lf 1490998) (lf 6375858207) (lf 6375858207)) (lf 69823350956063) (lf 1585320401457348688) (lf 16980599021)) (node (lf 25841275035683) (lf 14564335813) (lf 66528037642341) (lf 3391773))) (node (node (node (lf 148437157003280) (lf 3277149) (lf 148437157003280) (lf 148437157003280)) (lf 26941189365801) (lf 1540278906820018198) (lf 69826572574827)) (node (node (lf 963870386419851410) (lf 3473791) (lf 963870386419851410) (lf 963870386419851410)) (lf 855784546461073558) (lf 139103322218715) (lf 16980582645)) (node (node (lf 35736342749209) (lf 136351656640566) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117039) (lf 1013431976446263456) (lf 140204511707358)) (node (lf 127005338427555) (lf 1925339) (lf 132506789388457) (lf 3457321))) (node (node (node (lf 10805715081) (lf 3457381) (lf 10805715081) (lf 10805715081)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 140203907735727)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (lf 34638576115755) (lf 9298167940976811278492) (lf 136905574121688)) (node (node (lf 88521357631641) (lf 138551351017536) (lf 88521357631641) (lf 88521357631641)) (lf 1441187619047604256) (lf 13134568226422340206660) (lf 3482023)) (node (lf 101716168335497) (lf 14832738501) (lf 109412288176133265261609002) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (lf 1351139265060642828) (lf 1080987069898653840) (lf 68726792429645)) (node (node (lf 14295474323) (lf 3457393) (lf 14295474323) (lf 14295474323)) (lf 1466419) (lf 14967087323) (lf 13577312604388730732592)) (node (node (lf 1286285) (lf 138549740404776) (lf 1286285) (lf 1286285)) (lf 138551351525532) (lf 122610245099679) (lf 17114816747)) (node (node (lf 1400995) (lf 138553766936676) (lf 1400995) (lf 1400995)) (lf 125358554316997) (lf 1071984270166999238) (lf 3227927))) (node (node (node (lf 24740957921293) (lf 3424597) (lf 24740957921293) (lf 24740957921293)) (lf 91277957943850287122169894) (lf 186922681647172) (lf 139104396091565)) (node (node (lf 10256777031044749778962) (lf 3219847) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1396146124410372118) (lf 68725987057749) (lf 1666398938913718322)) (node (node (lf 12819112095) (lf 1753174) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 1585320401457250336) (lf 1139548161054703836)) (node (lf 56628003282983) (lf 15638143185) (lf 132506789404901) (lf 3178785))) (node (node (node (lf 11678236816) (lf 3277151) (lf 11678236816) (lf 11678236816)) (lf 62125695688745) (lf 122609976533143) (lf 69826572574767)) (node (node (lf 153933305790472) (lf 1245208) (lf 153933305790472) (lf 153933305790472)) (lf 101717107875993) (lf 139103053766813) (lf 16980549845)) (node (node (lf 35736342732825) (lf 117660227125306) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866551) (lf 7181475939) (lf 1148555359906676926)) (node (lf 1035923583082487970) (lf 6241787981) (lf 16712081641) (lf 3391789))) (node (node (node (lf 14027071633) (lf 3424615) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 136904298930389) (lf 1080995317913796782)) (node (node (lf 50029859659795) (lf 125354795368476) (lf 50029859659795) (lf 50029859659795)) (lf 11585104749883086422042) (lf 69825498701915) (lf 136904768684216)) (node (node (lf 123708011454623) (lf 125358553464916) (lf 123708011454623) (lf 123708011454623)) (lf 12953575601) (lf 1603340847951945796) (lf 3178761)) (node (lf 1400875) (lf 8707854109071898083468) (lf 16040943843) (lf 3211583)))) (node (node (node (node (lf 22541129293829) (lf 3162443) (lf 22541129293829) (lf 22541129293829)) (lf 1417357) (lf 5704933395) (lf 110016382146554406048989228)) (node (node (lf 14228357266) (lf 3391859) (lf 14228357266) (lf 14228357266)) (lf 3959840803) (lf 16846151899) (lf 1085498367919587536)) (node (node (lf 2214846487) (lf 102266124582956) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 1144037465621479582) (lf 16846119099)) (node (node (lf 11611218083) (lf 138553901154406) (lf 11611218083) (lf 11611218083)) (lf 15503909063) (lf 1071983720075411622) (lf 3408153))) (node (node (node (lf 9887797121270329483268) (lf 3359063) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745452199) (lf 14832804037) (lf 130307497500845)) (node (node (lf 100615985504407) (lf 3441021) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 68725987057693) (lf 2007219)) (node (node (lf 14966579355) (lf 1966192) (lf 14966579355) (lf 14966579355)) (lf 96111964126363120197550110) (lf 123710025212065) (lf 1720444884832075870)) (node (lf 10847144907794660253730) (lf 1044949476048404616) (lf 136905372803303) (lf 3457315))) (node (node (node (lf 2214731785) (lf 3408225) (lf 2214731785) (lf 2214731785)) (lf 62125695672361) (lf 999917878962077846) (lf 13503521126143666995246)) (node (node (lf 10268893321) (lf 117657945423896) (lf 10268893321) (lf 10268893321)) (lf 136902151184553) (lf 139103322218701) (lf 25233924200)) (node (node (lf 53330676293661) (lf 131953878499386) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833759) (lf 15504023779) (lf 3227907)) (node (lf 57727649128487) (lf 7315497029) (lf 9150666052579048063144) (lf 3178801))) (node (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 136903762026649) (lf 62129856946281)) (node (node (lf 120409073885339) (lf 138548935098396) (lf 120409073885339) (lf 120409073885339)) (lf 12953542829) (lf 69825364451415) (lf 8389615723)) (node (node (lf 123705863938193) (lf 138552693194836) (lf 123705863938193) (lf 123705863938193)) (lf 12953526433) (lf 9003074085041039229124) (lf 3178765)) (node (lf 10994736881380318601250) (lf 62128917192721) (lf 62129722712165) (lf 3375425)))) (node (node (node (node (lf 1188972292932182020) (lf 3293515) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 3288719399) (lf 14295916691) (lf 132507057873069)) (node (node (lf 47830433718291) (lf 3375481) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 1810525) (lf 1085498367650955440)) (node (node (lf 4228112411) (lf 125355869110316) (lf 4228112411) (lf 4228112411)) (lf 35738356211759) (lf 53332690051153) (lf 208915598884972)) (node (node (lf 11544101026) (lf 138555109113976) (lf 11544101026) (lf 11544101026)) (lf 14564335815) (lf 57731273498665) (lf 3522841))) (node (node (node (lf 112161730035853) (lf 3490135) (lf 112161730035853) (lf 112161730035853)) (lf 16040452263) (lf 52232641372183) (lf 9298226494919463764140)) (node (node (lf 118209782145171) (lf 3359103) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530086) (lf 68725718491165) (lf 1859795)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 1013431976714764496) (lf 14093884496544365527102)) (node (lf 100617059377319) (lf 876635) (lf 136904835915945) (lf 3309863))) (node (node (node (lf 5436088337) (lf 3539297) (lf 5436088337) (lf 5436088337)) (lf 35737416572945) (lf 136903762043093) (lf 140203907735787)) (node (node (lf 10805780617) (lf 92369446043676) (lf 10805780617) (lf 10805780617)) (lf 1116998273120780456) (lf 121510330736797) (lf 25233924200)) (node (node (lf 53330676293649) (lf 125357211287616) (lf 53330676293649) (lf 53330676293649)) (lf 35738356162593) (lf 15504007331) (lf 3326211)) (node (lf 1333122667527872520) (lf 7315496973) (lf 7315742763) (lf 3424567))) (node (node (node (lf 1269907) (lf 3211631) (lf 1269907) (lf 1269907)) (lf 132503030833297) (lf 16711884953) (lf 62129856716849)) (node (node (lf 51129505521691) (lf 102265856147496) (lf 51129505521691) (lf 51129505521691)) (lf 16980074669) (lf 12913288357382577635358) (lf 8523833435)) (node (node (lf 123708011454617) (lf 136353804124246) (lf 123708011454617) (lf 123708011454617)) (lf 55531042086981) (lf 61029808136231) (lf 3211535)) (node (lf 1053937981860438178) (lf 16174948557) (lf 59930565189677) (lf 3506497))))) (node (node (node (node (node (lf 141839281831940) (lf 3227973) (lf 141839281831940) (lf 141839281831940)) (lf 1351106279510458380) (lf 15101206673) (lf 68727060930637)) (node (node (lf 14161240211) (lf 3375473) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 6241869851) (lf 111225344864161882050265136)) (node (node (lf 10805813403) (lf 126455112319016) (lf 10805813403) (lf 10805813403)) (lf 16979959965) (lf 123710025162911) (lf 16980599019)) (node (node (lf 2886000675) (lf 126459138850916) (lf 2886000675) (lf 2886000675)) (lf 15369609413) (lf 131407143526599) (lf 3457297))) (node (node (node (lf 92369178460297) (lf 3342673) (lf 92369178460297) (lf 92369178460297)) (lf 4228243495) (lf 1744981) (lf 132507057823949)) (node (node (lf 47832446984211) (lf 3506553) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680279) (lf 51133398294557) (lf 811091)) (node (node (lf 86441664369572614550798358) (lf 1523770) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148527) (lf 12986944728738600452128) (lf 16980599005)) (node (lf 30239321546787) (lf 14027366537) (lf 62129454227497) (lf 3490077))) (node (node (node (lf 1302673) (lf 3162463) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 1540282755446259734) (lf 62129856929839)) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 123709890977949) (lf 16712114405)) (node (node (lf 53328528793625) (lf 138550679928886) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117023) (lf 1013430876934635680) (lf 140204511707326)) (node (lf 127005875298467) (lf 15705260236) (lf 16712016101) (lf 3522857))) (node (node (node (lf 11879456905) (lf 3539301) (lf 11879456905) (lf 11879456905)) (lf 91882494649641645491191824) (lf 16711885015) (lf 140203773485287)) (node (node (lf 32437673631771) (lf 105563585773596) (lf 32437673631771) (lf 32437673631771)) (lf 11585104751532957909034) (lf 9298154428528259072156) (lf 136905574121656)) (node (node (lf 123705863954589) (lf 139650862661696) (lf 123705863954589) (lf 123705863954589)) (lf 1441187619047604256) (lf 1603340847951945826) (lf 3514795)) (node (lf 128105521160359) (lf 15906480325) (lf 16040960235) (lf 3391803)))) (node (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (lf 11879686315) (lf 1728595) (lf 68726792429613)) (node (node (lf 14295474329) (lf 3482023) (lf 14295474329) (lf 14295474329)) (lf 3959873587) (lf 14832853203) (lf 132507192107241)) (node (node (lf 1810589) (lf 139649252048936) (lf 1810589) (lf 1810589)) (lf 138550948757660) (lf 140202699612319) (lf 17114816731)) (node (node (lf 1466531) (lf 139653278580836) (lf 1466531) (lf 1466531)) (lf 1630279) (lf 1071984270166999206) (lf 3277079))) (node (node (node (lf 24740957888517) (lf 3473749) (lf 24740957888517) (lf 24740957888517)) (lf 11879702695) (lf 1531274456545771588) (lf 132507057627309)) (node (node (lf 10256777044239291965458) (lf 3375485) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1396149973036613654) (lf 53332555767837) (lf 2056437)) (node (node (lf 14966595743) (lf 1835104) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 1585320401323032608) (lf 2089087)) (node (lf 56628540153895) (lf 15638077577) (lf 136904835916005) (lf 3211553))) (node (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 999917878962176198) (lf 69826438324327)) (node (node (lf 1261025489527685128) (lf 102264782405656) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614297257) (lf 123709890928845) (lf 16443547861)) (node (node (lf 53328528777241) (lf 123157785346106) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866543) (lf 6778806307) (lf 3162371)) (node (lf 1035927981531652258) (lf 7315529805) (lf 136905372803241) (lf 3522861))) (node (node (node (lf 14027202705) (lf 3457383) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 123709622493337) (lf 1144046262788374702)) (node (node (lf 50031738707987) (lf 126454307012636) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124557991190806554) (lf 69825498701911) (lf 1121530463204868280)) (node (node (lf 88521223381137) (lf 126458065109076) (lf 88521223381137) (lf 88521223381137)) (lf 12953575585) (lf 15369789637) (lf 3211529)) (node (lf 32438747504683) (lf 1712209) (lf 16040943787) (lf 3277119)))) (node (node (node (node (lf 22541666164741) (lf 3195211) (lf 22541666164741) (lf 22541666164741)) (lf 1941677) (lf 6107619411) (lf 110016824881924623630434348)) (node (node (lf 14228357272) (lf 3424627) (lf 14228357272) (lf 14228357272)) (lf 3959840787) (lf 14967070875) (lf 1085498367919587504)) (node (node (lf 4228128799) (lf 116559775957036) (lf 4228128799) (lf 4228128799)) (lf 35738356244527) (lf 1144037465621446814) (lf 2072701)) (node (node (lf 15369314467) (lf 136355548954736) (lf 15369314467) (lf 15369314467)) (lf 15436792007) (lf 1908841) (lf 3424537))) (node (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 16443416773) (lf 139104127393965)) (node (node (lf 118208171548823) (lf 3473789) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 68725718556749) (lf 2056419)) (node (node (lf 12819095703) (lf 2031736) (lf 12819095703) (lf 12819095703)) (lf 96114251527134608856825886) (lf 123710025179345) (lf 1720444884832075838)) (node (lf 10847144912193109418018) (lf 1044953874094915720) (lf 16175145191) (lf 3162407))) (node (node (node (lf 3288473609) (lf 3440993) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 999917328870719638) (lf 13503584177088541573166)) (node (node (lf 12416393367) (lf 125354526933016) (lf 12416393367) (lf 12416393367)) (lf 136902151184537) (lf 123709890863261) (lf 25233924200)) (node (node (lf 35736342700049) (lf 138550948364346) (lf 35736342700049) (lf 35736342700049)) (lf 7084410014100092207262) (lf 15772459235) (lf 3252619)) (node (lf 1333122667527872550) (lf 5167947789) (lf 1925227) (lf 3309873))) (node (node (node (lf 3422740499) (lf 3441003) (lf 3422740499) (lf 3422740499)) (lf 132503030833321) (lf 16711950553) (lf 62129856946257)) (node (node (lf 837756402579759250) (lf 139648446742556) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953542813) (lf 69825364418591) (lf 8389615707)) (node (node (lf 123708011454621) (lf 139652204838996) (lf 123708011454621) (lf 123708011454621)) (lf 12953460897) (lf 1892455) (lf 3195149)) (node (lf 129205167038635) (lf 1513262256791060496) (lf 68727060930667) (lf 3408193)))) (node (node (node (node (lf 92919001391241) (lf 3342667) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 14698602707) (lf 139104127639781)) (node (node (lf 30238650343447) (lf 3408249) (lf 30238650343447) (lf 30238650343447)) (lf 12550824099) (lf 53332555817045) (lf 1085497268139327664)) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (lf 35738356211743) (lf 53332690051105) (lf 208915598884956)) (node (lf 15302230178) (lf 15638077639) (lf 66528037642343) (lf 3195163))) (node (node (node (lf 253969) (lf 3539287) (lf 253969) (lf 253969)) (lf 16040583343) (lf 1540282755446358086) (lf 9298240007367613317292)) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530070) (lf 105180088500219139439820828) (lf 1859763)) (node (node (lf 18144022470681) (lf 116560447045686) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372719) (lf 8302034753247350751392) (lf 140204578824415)) (node (lf 127005338443943) (lf 181426532859980) (lf 15638257833) (lf 3326247))) (node (node (node (lf 5436219409) (lf 3375461) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 119311441764505) (lf 132507192090799)) (node (node (lf 12416458905) (lf 94568469331996) (lf 12416458905) (lf 12416458905)) (lf 1116994424628641944) (lf 139103053717661) (lf 136905641238713)) (node (node (lf 87045020344130017658339344) (lf 126456722931776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1441187619047604256) (lf 15772442787) (lf 3350935)) (node (lf 11879653543) (lf 14027432133) (lf 7449960547) (lf 3473719))) (node (node (node (lf 1466515) (lf 3244399) (lf 1466515) (lf 1466515)) (lf 106114751733905) (lf 9150593986187843240088) (lf 62129722695729)) (node (node (lf 1279039888305635340) (lf 116559507521576) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 16980074653) (lf 123710025195735) (lf 8523833403)) (node (node (lf 123708011454609) (lf 138552827412566) (lf 123708011454609) (lf 123708011454609)) (lf 55531042021381) (lf 13208364209916567371846) (lf 3244303)) (node (lf 1053944578930204834) (lf 14027432081) (lf 68726792478765) (lf 3522881))))) (node (node (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (lf 1351139265060642858) (lf 16174948497) (lf 68727060930605)) (node (node (lf 10537345171) (lf 3408241) (lf 10537345171) (lf 10537345171)) (lf 8855301943827497320616) (lf 6376087579) (lf 13577312605488510795824)) (node (node (lf 1286299) (lf 131952670539816) (lf 1286299) (lf 1286299)) (lf 105565599924380) (lf 140202833862815) (lf 16980599003)) (node (node (lf 10699552943005631823907) (lf 131956697071716) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 15369674949) (lf 131407143526567) (lf 3358995))) (node (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 1531274456545771588) (lf 132507057823917)) (node (node (lf 47832447049751) (lf 3539321) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036711974) (lf 68725718605853) (lf 811059)) (node (node (lf 10805829787) (lf 1572928) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 1585320401457348640) (lf 16980549869)) (node (lf 56627600613411) (lf 14564237449) (lf 66527500738601) (lf 3522845))) (node (node (node (lf 1433745) (lf 3211615) (lf 1433745) (lf 1433745)) (lf 62125695688749) (lf 119311441649815) (lf 69826572574823)) (node (node (lf 18143619768329) (lf 85772107743256) (lf 18143619768329) (lf 18143619768329)) (lf 106115288719513) (lf 139103053766869) (lf 16712114389)) (node (node (lf 53330676293663) (lf 105565599039546) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309487) (lf 1859683) (lf 140204511576254)) (node (lf 127005875364007) (lf 1679437) (lf 136904835899561) (lf 3195179))) (node (node (node (lf 14026940553) (lf 3359079) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 14564384921) (lf 140203773485231)) (node (node (lf 32437539397651) (lf 116558702215196) (lf 32437539397651) (lf 32437539397651)) (lf 11585104751532957909018) (lf 1826911) (lf 136905573990584)) (node (node (lf 106113677910169) (lf 117661971955796) (lf 106113677910169) (lf 106113677910169)) (lf 175926222913568) (lf 1603338648727339076) (lf 3547567)) (node (lf 12416589993) (lf 13758931085) (lf 15906726115) (lf 3506491)))) (node (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (lf 1417387) (lf 5839167571) (lf 59930162339885)) (node (node (lf 10470228114) (lf 3539313) (lf 10470228114) (lf 10470228114)) (lf 3691405347) (lf 16846135515) (lf 132507192107217)) (node (node (lf 1302559) (lf 1409068) (lf 1302559) (lf 1302559)) (lf 138551351410844) (lf 140202699579551) (lf 17114816699)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (lf 21878194247) (lf 1044962122311188646) (lf 3326231))) (node (node (node (lf 42334217805837) (lf 3490133) (lf 42334217805837) (lf 42334217805837)) (lf 12819243183) (lf 186923151433796) (lf 139104127590605)) (node (node (lf 100615582834835) (lf 3391869) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579116744491030) (lf 68725987057741) (lf 2007267)) (node (node (lf 10671579287) (lf 1867876) (lf 10671579287) (lf 10671579287)) (lf 69823216672815) (lf 123710025212121) (lf 69827243663455)) (node (lf 56628540137507) (lf 1044953874766020804) (lf 15638257893) (lf 3359011))) (node (node (node (lf 1140957193) (lf 3342687) (lf 1140957193) (lf 1140957193)) (lf 35737416605737) (lf 999917878962176150) (lf 69826438324271)) (node (node (lf 153933775577096) (lf 105563317338136) (lf 153933775577096) (lf 153933775577096)) (lf 136901614297241) (lf 139103322218709) (lf 1135043461982748884)) (node (node (lf 35736342732817) (lf 125356808634426) (lf 35736342732817) (lf 35736342732817)) (lf 140200551866527) (lf 7181492323) (lf 3187075)) (node (lf 1384489) (lf 5436448781) (lf 16175145129) (lf 3359023))) (node (node (node (lf 7674638256168252833928) (lf 3506535) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 16711885013) (lf 1144045712696983726)) (node (node (lf 10404368998033204142098) (lf 131951865233436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325099) (lf 53332690001951) (lf 2056315)) (node (node (lf 123705863938201) (lf 131955623329876) (lf 123705863938201) (lf 123705863938201)) (lf 106115691389105) (lf 15906676933) (lf 3227913)) (node (lf 32438613270563) (lf 62128917192781) (lf 9224444023324234498218) (lf 3326271)))) (node (node (node (node (lf 22541666230281) (lf 3244363) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 14430150867) (lf 132507057873125)) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 14698569883) (lf 8892402629997261095088)) (node (node (lf 6375612447) (lf 117659287601196) (lf 6375612447) (lf 6375612447)) (lf 35738356244511) (lf 1144036915530088606) (lf 68727732019293)) (node (node (lf 15369347235) (lf 138554572243056) (lf 15369347235) (lf 15369347235)) (lf 14027382981) (lf 62129454243941) (lf 3473689))) (node (node (node (lf 112710479126669) (lf 3424599) (lf 112710479126669) (lf 112710479126669)) (lf 16040452267) (lf 9003002018649834406084) (lf 9298240007368016167084)) (node (node (lf 118209782161559) (lf 3506557) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 51132995575837) (lf 2056403)) (node (node (lf 14966579351) (lf 2064508) (lf 14966579351) (lf 14966579351)) (lf 96114251522628260181950494) (lf 123710025179297) (lf 1720444884831944766)) (node (lf 100616656707747) (lf 1044953874766020744) (lf 132506789404841) (lf 3227943))) (node (node (node (lf 5435957257) (lf 3490145) (lf 5435957257) (lf 5435957257)) (lf 62126769446957) (lf 123709622509781) (lf 13503584176538450182190)) (node (node (lf 14563877015) (lf 138548666662936) (lf 14563877015) (lf 14563877015)) (lf 136901614182553) (lf 139103322218653) (lf 3080313)) (node (node (lf 53328528744465) (lf 116561118134336) (lf 53328528744465) (lf 53328528744465)) (lf 9371810785588751483038) (lf 15369789603) (lf 3285391)) (node (lf 1333122667058085896) (lf 7315628109) (lf 7449976939) (lf 3359031))) (node (node (node (lf 10109185075051814371347) (lf 3457387) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 106114751766673) (lf 15101272217) (lf 62129856946225)) (node (node (lf 981871590655615122) (lf 94569274638376) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980123835) (lf 12913153249393756520478) (lf 8389615675)) (node (node (lf 106113677861009) (lf 125358687682646) (lf 106113677861009) (lf 106113677861009)) (lf 869299194036617376) (lf 57731273252903) (lf 3244301)) (node (lf 129204361715875) (lf 1513271052884082704) (lf 62129722712109) (lf 3440961)))) (node (node (node (node (lf 10268844169) (lf 3178833) (lf 10268844169) (lf 10268844169)) (lf 7449485359) (lf 14430134419) (lf 130307900350637)) (node (node (lf 47830836387863) (lf 3424633) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 68725987057755) (lf 1007715)) (node (node (lf 4228112407) (lf 131952938975276) (lf 4228112407) (lf 4228112407)) (lf 69823350956087) (lf 53332689952801) (lf 1711436586065690716)) (node (lf 15302230184) (lf 14564253833) (lf 62129454243881) (lf 3277083))) (node (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 12617996332616565440534) (lf 1957999)) (node (node (lf 819742003801809042) (lf 3408255) (lf 819742003801809042) (lf 819742003801809042)) (lf 828762948696850582) (lf 105181121531399715726917660) (lf 1728691)) (node (node (lf 35736342749213) (lf 117659958689846) (lf 35736342749213) (lf 35736342749213)) (lf 106115691372703) (lf 1013431976714764448) (lf 140204578693311)) (node (lf 127005875314855) (lf 1794253) (lf 136905372803301) (lf 3408169))) (node (node (node (lf 82209907429036952849055752) (lf 3391845) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695639569) (lf 15101272279) (lf 140203907735783)) (node (node (lf 14564139161) (lf 1277980) (lf 14564139161) (lf 14564139161)) (lf 1116998273120665752) (lf 139103053652125) (lf 136905641107641)) (node (node (lf 87046200935750735069642768) (lf 131954281152576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 175926223028272) (lf 1053968771944571042) (lf 3416479)) (node (lf 11342766217) (lf 14832771277) (lf 7449960491) (lf 3506487))) (node (node (node (lf 1728659) (lf 3285391) (lf 1728659) (lf 1728659)) (lf 132504104607913) (lf 1794139) (lf 62129722499121)) (node (node (lf 1279072873855819802) (lf 117659019165736) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 12953428125) (lf 140202833862875) (lf 8255266875)) (node (node (lf 7084274890716363292816) (lf 139652339056726) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1459212463857246212) (lf 13208364209916567371814) (lf 3260687)) (node (lf 1417261) (lf 132506252353741) (lf 68727060930661) (lf 3547567))))) (node (node (node (node (node (lf 1327250) (lf 3211591) (lf 1327250) (lf 1327250)) (lf 11068532859376786292748) (lf 132506252353681) (lf 62129722466349)) (node (node (lf 14295441555) (lf 3441009) (lf 14295441555) (lf 14295441555)) (lf 8855234388183685070992) (lf 104576584825608357357961242) (lf 13577312605488242360368)) (node (node (lf 1319069) (lf 136350717116456) (lf 1319069) (lf 1319069)) (lf 138551351525548) (lf 140202699612375) (lf 16980598971)) (node (node (lf 1368227) (lf 136354743648356) (lf 1368227) (lf 1368227)) (lf 125908377247941) (lf 131407143297191) (lf 3211543))) (node (node (node (lf 15944059559941) (lf 3391829) (lf 15944059559941) (lf 15944059559941)) (lf 7449600047) (lf 186923151433810) (lf 139104396091597)) (node (node (lf 10256632915856673923090) (lf 3187075) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1396149973036711958) (lf 53332555767885) (lf 679987)) (node (node (lf 10805829783) (lf 1736788) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 12986944728738600452128) (lf 16980484317)) (node (lf 30239724216359) (lf 15637979273) (lf 66528037642281) (lf 3522847))) (node (node (node (lf 1433759) (lf 3244383) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 122609976631495) (lf 62129856897071)) (node (node (lf 153933775577110) (lf 92369177608216) (lf 153933775577110) (lf 153933775577110)) (lf 136902151184567) (lf 121510733455517) (lf 16980549861)) (node (node (lf 18143888220177) (lf 116560715481146) (lf 18143888220177) (lf 18143888220177)) (lf 105015911309471) (lf 6913040483) (lf 140203706269886)) (node (lf 819750800968704162) (lf 5436448837) (lf 15638241449) (lf 3309867))) (node (node (node (lf 11879587985) (lf 3408231) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 15101272277) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 117658213859356) (lf 50031738724379) (lf 50031738724379)) (lf 11585104751532957843482) (lf 53332690034775) (lf 1121530463204868280)) (node (node (lf 123705863954585) (lf 123159530176596) (lf 123705863954585) (lf 123705863954585)) (lf 12953575609) (lf 1603340847750594628) (lf 3383707)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 16846266603) (lf 3522875)))) (node (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (lf 1450157) (lf 6107603027) (lf 68726792233005)) (node (node (lf 14228324498) (lf 3359091) (lf 14228324498) (lf 14228324498)) (lf 3691405331) (lf 14967070931) (lf 132507192107185)) (node (node (lf 2214846491) (lf 100067101294636) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 1008928926708973726) (lf 16846250171)) (node (node (lf 15235080355) (lf 136354877866086) (lf 15235080355) (lf 15235080355)) (lf 21878325319) (lf 1071984270166769830) (lf 3375385))) (node (node (node (lf 9887797112474236461060) (lf 3539285) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040468655) (lf 14564368581) (lf 139104127590573)) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091763) (lf 53332555702301) (lf 2007251)) (node (node (lf 12819095707) (lf 1884262) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 123710025212113) (lf 69826438225983)) (node (lf 56628540203047) (lf 972891882010476680) (lf 128108608659625) (lf 3424547))) (node (node (node (lf 3288473613) (lf 3375457) (lf 3288473613) (lf 3288473613)) (lf 26941055115281) (lf 972895731106496662) (lf 69826438291503)) (node (node (lf 10805780631) (lf 116558433779736) (lf 10805780631) (lf 10805780631)) (lf 106115288604825) (lf 123709890928797) (lf 2039929)) (node (node (lf 53328528777233) (lf 126456320278586) (lf 53328528777233) (lf 53328528777233)) (lf 140200551833775) (lf 6913024035) (lf 3195139)) (node (lf 26940786663433) (lf 6241755205) (lf 16712016041) (lf 3522863))) (node (node (node (lf 1204243) (lf 3539303) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 14564368537) (lf 1974385)) (node (node (lf 10404369013426501148690) (lf 136349911810076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9224227823600260169882) (lf 69825498701855) (lf 8523849851)) (node (node (lf 106113677893777) (lf 136353669906516) (lf 106113677893777) (lf 106113677893777)) (lf 12953526449) (lf 16443547845) (lf 3326217)) (node (lf 58827831877675) (lf 53331750395921) (lf 1941613) (lf 3350935)))) (node (node (node (node (lf 1188963496839159812) (lf 3260747) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 3288719403) (lf 14698586323) (lf 139104396091627)) (node (node (lf 30238247673875) (lf 3252619) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 9224371956933029675162) (lf 1085498367919390896)) (node (node (lf 2080595991) (lf 123156845821996) (lf 2080595991) (lf 2080595991)) (lf 69823350956091) (lf 1843297) (lf 1711436586065690716)) (node (node (lf 15369347241) (lf 139654083887216) (lf 15369347241) (lf 15369347241)) (lf 14564253893) (lf 66527500755045) (lf 3490073))) (node (node (node (lf 94568470151309) (lf 3473751) (lf 94568470151309) (lf 94568470151309)) (lf 12819226791) (lf 1761367) (lf 8855504637150434525356)) (node (node (lf 100615985488019) (lf 3539325) (lf 100615985488019) (lf 100615985488019)) (lf 7010591510958326464662) (lf 68725718556701) (lf 2056371)) (node (node (lf 14966841503) (lf 2080894) (lf 14966841503) (lf 14966841503)) (lf 106115691405495) (lf 123710025113761) (lf 1720444884026638398)) (node (lf 127004935774371) (lf 1044953874766004360) (lf 16712016103) (lf 3260711))) (node (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (lf 62125695672337) (lf 14564384981) (lf 132507192090855)) (node (node (lf 119307817394327) (lf 139648178307096) (lf 119307817394327) (lf 119307817394327)) (lf 864792845495894168) (lf 139103053717709) (lf 25233924200)) (node (node (lf 53330676293657) (lf 117660629778496) (lf 53330676293657) (lf 53330676293657)) (lf 1581121) (lf 15772475619) (lf 3293443)) (node (lf 10920940892388331929608) (lf 6241755149) (lf 7315742819) (lf 3408183))) (node (node (node (lf 1237139) (lf 3309933) (lf 1237139) (lf 1237139)) (lf 132504104607917) (lf 136904298930329) (lf 62129856913457)) (node (node (lf 1286173) (lf 1376296) (lf 1286173) (lf 1286173)) (lf 12550774941) (lf 12913288357932669026334) (lf 8523833451)) (node (node (lf 123705863905425) (lf 131955757547606) (lf 123705863905425) (lf 123705863905425)) (lf 1613893) (lf 61029808365639) (lf 3162383)) (node (lf 837765199746654370) (lf 15101206733) (lf 68726792478821) (lf 3473729)))) (node (node (node (node (lf 11342585993) (lf 3211601) (lf 11342585993) (lf 11342585993)) (lf 4228243499) (lf 14698569875) (lf 139104127639725)) (node (node (lf 47832447000599) (lf 3449251) (lf 47832447000599) (lf 47832447000599)) (lf 837769598262853778) (lf 53332555816989) (lf 1007699)) (node (node (lf 6375596055) (lf 139649520484396) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 53332555735073) (lf 208915598770268)) (node (lf 1368103) (lf 15637995657) (lf 66527500754985) (lf 3326235))) (node (node (node (lf 385055) (lf 3178845) (lf 385055) (lf 385055)) (lf 1450033) (lf 1540282755446358038) (lf 62129856929895)) (node (node (lf 963857191877664914) (lf 3441023) (lf 963857191877664914) (lf 963857191877664914)) (lf 855785096552431766) (lf 123709890978005) (lf 1126034062429536434)) (node (node (lf 53328528793629) (lf 131953610063926) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117047) (lf 1013431976714698912) (lf 140203773386943)) (node (lf 100617059360931) (lf 1925325) (lf 16175145189) (lf 3424553))) (node (node (node (lf 10805715085) (lf 3424613) (lf 10805715085) (lf 10805715085)) (lf 62126769446929) (lf 136904298930391) (lf 132507192058031)) (node (node (lf 7969822190145161576584) (lf 100066027552796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 8265136760400524181660) (lf 136904835801273)) (node (node (lf 87046201075363972919820304) (lf 136352327729216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 175926223028256) (lf 1876069) (lf 3449251)) (node (lf 101716705222823) (lf 15906513101) (lf 7181459499) (lf 3522871))) (node (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 6376104027) (lf 13577312605488510992464)) (node (node (lf 1279072873654468620) (lf 123156577386536) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 16980123821) (lf 123710025195679) (lf 8255135803)) (node (node (lf 8264866511433774596240) (lf 138553498501216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1459221259950268420) (lf 13208337187768711561254) (lf 3293455)) (node (lf 59926672416811) (lf 132505178579089) (lf 62129722662989) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea636c80c7174f228c5d2c8570f2d277636386b30aa627743944ba3818e0d6c5d0c9ef0f2528a60b38a28973f02d415e4b9d8aa20e442d6858c96a316dc5a84b9b83560a925ccc6f506221c64505835c972f158c34e8718972b16640d581d297271a8452e4b9182ae29a438c4b8f87da0fc41dd802f1022229c3b84831917620c25c6c05903a6088c5c5c0410eee1d3440e83f29713010419a8b878efa21f43f54b858d6a2e121c3c38708692e1621a87030e0a2e0e1c383c29703197434c8b69068614143a34b7f8c2e1a425bec0b100912dee09c835e96f30c741ae4b77882e10d25bac9f9115509b6136804896e718545b8c5530ae12dbe0de858c96db1acc3a14b6b93ca2daa576c70115d92dae1c0843496d30a04137804896cf10140244b65872211425b1c71716c31a7c2134b5f8e9a20441dd4b5d8c8a13ac39b4b5b91521d3a5acc25f16af0fc43444b558b760e4a5a9c6ef0e312d461c88ae30d7216325a7c31d0c8a16744d84b4d881a10fa5a5c6fb05c52d263508734968f19841368698968b08e411781e6968722c4414c89f10512d0619382a6967f192c3984b3d8816113259dc6a10e352ce611b81e6966f0e142b84b358c8a19fa599c39108a52cc640983ba8f470a2c18882e48ec71d8c3d14ae195c21b52597c34b069a0122596c2fb12c12cae2808744965325642d0895c92c70c9c4b14b2785ee2432592c60112592c8e275873496430d2415d48b98ece22e439a42b783720d1415b4b1f85aa173c57e4b1d8b921b8258dc10701bd2c661fb8542962f1c0c58ac70507852c4e18089349623022c4aa4b0f8116249a586c4d502da2c2e20084750a852a4e2068a930da92c2652b88aa960f0d041a1804894e7061c0f3486594e62192582c33705752c0e0dc804896031b043704aff811623ba57ec4790dd12bee2c5892e95f302145594af78aa215c23d0c8af0f412bd613986290d352bce1a882ba95e30f8c1f0872895df1c043944aed8cba1d0a575c6c30dcd202e43e880a95d31d844504ae78eba275a572c70d05dd2b8e1c8844e95c327c41b24adf8dde182c38c47fb8ff60d9256ec6f50e352b6e34f871a95b3065c4964ad7911622ca56ac1b5052e0af2375c6c10dd52b4e2a385970ac92b4619f8742959f151c2cb8565159b26fc368482b90c2222c4154acb83722b2619d82be958f06d414b82b6958b215c45a4ac3845a2b060948048957f05940244abd84d606e40f347a58eca1e924dfc9bf10b92aee13580489573221455bc8af10b92ad60438ab38326001a558c1e7030e066a557c3b507660f6c1c44aad8a562aae3af8852955312c40804aa78dde1cca552c5930da52a8e2aa8a80954310342144a1993e20d8a3fdc7fb14321b4a54fc5a10da52a761c8858c953712ac216479b91521e6a54cc8af0f912a5e002809082f305e44954a958b861b9a3e2c8a90f892a4e2148a9193be226a547c92d151b065c4864a8b8b2e1b4a544c40107692a1e23c846f12dd2a162cd86d295071b2c1c285710d7210d2540c087000d217e44f885e94ff24b42df893094fb09f434c47b790fa1eda52eca5d06b929ee2d586e094f3295c4274a778ab61afa53ac4590dc929ce45d888294e30c9c39a47d5818e1f5445d878e94df191c31f8a6d80820eec3bc88a9102529ae15c82bd026602fa534ca0b06c9299e3fc885590ae2152532c525115b22b4457885094c710542274a619412221252fca57110529763998a31946222e252dc43f10621d9c3c780c690d3227c43447df8eca1f7a52cc4ab02a2149252bc8bb11712956434889f117d294e44f889c94a315442d7858a949f27f444c4a4d825a01fc05e4a4b89d61492524c14906c9291e2728730948b062c521c299000d290620a844c947f22fc3ecc89f0fb128f621f8a3b917e28e644f8834946f105c35f4a35825e125a519c1ab0af928c645d87f0945f134c26183c2945b22bc3c8488f8d521c6c44788bb115528ae25b871a945305dc0244a27911e1aa2512c23f03a5288e00780ca8ed3010400c8777114e1da2510c57d0d4a0aa250fc4990e2d1e06407875b80821d6c3c04a1d8962149250dc03300d928663b288a4942f0ddc2144a1582ae0d7a416c7631059284e25f8a1189960f0a507ca0b06bd28360ab835f0e36282e3f98a09915e22b2503c2cd08e21b143724a05880e14fa501c9f9113128062a381ab0ac615f44ffc85b13fb22ec43249fb8fe227e645d87d493ef172c37149f58dae27ce1af89f1913a27be44f87f493db040407e802b01ca038c3a9c00300821d3c45487788ea3000c3a9875093d7222c43049e986b6279e3b287fa93cb131426b83c293c70cfc1a4830493c31fcc4efc8af104d277626084d10785276e2a3856293b3000c1dd8751112e20524ebc89b0dad27561e084e293a722b43ae889b0da9274637a8718939f101c13f8698939b165c4e5c54713931b4c4e3c89b0eba21742b149c58e32270e36989c1915a26fe457889a937b015c4ddc04104c21ddc45387d093731c2438583c2936f05c40b18048936b16d40de81e69367062400349b1835615f44d7c6a5054926b604f8440935706bc323857c93530294276831b134f10fc35382a6934b0fb4257852a9347127c273852493430e1421a499f933e260c2cd8984933f16842cb898c933b0c444cdc25506b9) (ReplayFast.packedGroup 6 0x944592892f17f624b2572c745126d26861288688917717bc2b148af8d8216c437048a980860a1a453c095033e2d4244fc28b034e0a9244bc4b102a203f244ac24b0be629b2449c4070d3522463778899114a226c52b89e7141230841af835d0e36045423f84f500ae222e3ad884c9113198c2ab85ec90eb1c4424b4873852a0d245724871853a0a6c003486b803a101403648578d962682425c549144d210e2a58a26907b044c5c647ef8e0a2fe23acc7ef0eb11fb63f787ec8f771fbc3dd479f8fde1e7a3c6c7ef0f191dbe3f7876e8777212c1dd404190960102001c84b000520164258804901b212c40647b5912e1ed23c4c8970f11202644b8808907322a4598474f91521d3a400c8a910011dce45487728eef229c3bb47fd914e210a114c7fd0451048e3fe81228f871ff43e147cb8ffa1f2a3d8c89f0f611dfe44f877e8f5f22bc3d747e3915e1f8a40cc85710711e9e44587a68ef7222c3bd405d911601723e7c88b11111f36445886a8f5b22ec3d644879176121a3c1c8bb0f05061645d81848d53225435447b191261aa23d7c8910d51178643985e08f5b21c42f047a790ea1782243c83d090d0eee40c83ba84531f3c11447838f9a08a20c2c7ad03091dfe3d781848ef71ec40c241238f4e048a02ec78300b901063bf80408eef1ddc02047578ef60102001c75700051d663ac800280eb094403a4c678592319a500c5991401309e2e68c2697f3105c5fc4b5188c62d42655c59713b50ade14a82b696830a2c5a04abd85862af253dc6c314f529d63628a74985308d46144ca987d61a1a653c403009132963228ca38a8e15f2650c5010a79327e1c88588993b103464dc09f087d2fc61c88bf08efb1df40204b5b80062d6c3c3487d8c7a1d22198c87d06611d3e3a78002992f1f8c45788bc958712a464b47e78ffa1f9a3f0c8bb0fc1019e0338ac299331bbc64bc9d30e2d325605c82ba9173139445c4c938a02100422e8538944f22ec5134c9184f209a40244c8f81da0ba250dc01d1435311e2548c4690270eec3288813115221e2646c475080214ea645ca5711313226272844a990f02ec15d4c85891a12243a24c83815a0242640c6610d2d31fe05a845098fb1bbc63dc6d313821c5a63cc04b14d931161088c448f531ea4020415b8082056c3d4c777114e1ea263bc4e516c931d65af87fe970f0ccc43ecb8700811df643e877c98e710e42bf4b6d8cba2db460a4a1b880a286a638c62b0d2d28be51788e098df16cc32e869889c703dc2714c6d8722112a548c40d15221b52635c6ef0e3531a6057844c987330e4369489d8da2209e44e889b113e22bc458882716c21c6a633c2bb057202c45814c658d321a6c631c3e70bc60f0a630cae90e35317e01080de98bb0f841ee83ac98b718f45234c59881a109a62bc33d0676012262ac37707592aee13d8aba98a70d3c1a8804898a3100c2a04c4f816a037a626c8311131312e3028c4993a61c7a623c6d513822b72622c01b00d927561df89d49887227444d889f115e22c44138c418e3630fe34f8424987b10342204c3b8c1618144c24c3993821c7a61bc5a70da530d62df857098670f7434d4c318dde30be4e9871a985b154460a4c2b812a13942264c298bd607e2613c27f184b007c0f34b6f8d5a2dba611c6ad0cba16cc2c54c218dde1cd242ec89d1136227c45788b110ba2e5a3a5c8a70e96000a401c8971005307e09c852a983b06f460dc02103cd306644e889f110d1db644b876c982f11e42e78021076d2a465488424982b19742c44c138d6e0abc3a14aab813e052c21f88358a4a2aac41a4c118c4e1ca2565c2c31595303e227845108361442606c06101b2008a605c45f089930262e586e8980f279c1af4c058dea300e258871a9037206c1dd49fb902227ec1af4c018bc61a625ffc6c3176d2ff60cf82c097f7151c2cc8b951792158a5fcc4c5092d2b0615e82bb046e2b025fbc5a10bfa27125fac9f30da92d0e5f68b430e352ab6556889c97e711e42e78bf180420eca5f7c54d0a9e27625f6c4a9084d2fae188828b06b62fa64fd881097cf17245f2c4730dd12f8e04d80970ea52f86353842697bf1c74574cb43084d2b5e22f86e4958b1c64430ca610d11204604f82a68fab09d413380488f93052c29547c195ae21823cbcac50f2d1efe2fe87188f27227c3c947b3914a1e6606687658eca1e623c2c2550ff51de63bc80408ecf1f54153475f8a8e15ea3aec7f50fb22e6a3a6c5b70dc103ae57487c080eb18042d187f10fe61fd43b3875d0ebe1e143e4885d0f7e081410485630ad207640e981eb03de013400686a30d4a151c01787710e9a1d2c3d98811000606cc1dd809701d601d23b0c7610f812f76020881d114e1dda5edca030dad2f660de82b897af05443fd4bd58d46158a5e9c40d0dae2a4421349ef93de07625e8c89f0f7d2f2e533852a93df27bc3df4ae795ce2f2a5e7c0b90579205640a83ba979b05241af4bcb904e21745e04a2d945a209a5e4cab70f792f1e0cf81d2978b055c0634bc38a8e18042b14bc18aca1a8c2144bbf84b60d925dec701126d2eee05a82ba97730c3c15c4bb78b861b825dac0b505920aea5d9c27d0d352ec62e6869a96d72c5c38186b50d562daa5d7c1b50571205e420875587761d5440b4bad834e0c8c1524bab8d6a1aac1c084570869)) (q (ReplayFast.packedGroup 6 0x8940e9484390362d7c3ac87ff0522210c1bf41a19a6a206c3ac81a103a535ee00981d89af320e46bbc427079e10a225ec755108212f241fcd650eee1df441f884909ea10345508427079e12f26a9c6d5114a1d9400a80cd00ae1f0c2d381d89aa317e441c4487881e039c2518d65090d0ba63f0841101ca109c51382e9094612d42ef88389a9f359427a4cad819a004c3bb87ff0ef2169c4fc8d53195a35445e98d4f154133ee2d68cfa9aeb055c6b9c5a704b61fea6b8c141062a0d7a6b7c24706260d726b6c84509e934c637d8d631a62031a6b5c8dd1ad30c0c4864d678282047c0634d65881e11fc2134d539a6a354a5adcb5b015534c637d811f1a61358e08981150e6935863d4815e9aa3031c0668d3519a6004c3bc877d1002354c3c58d510155357e37d84ef1a6135762fa86071071339e344868107da339a6adc6fb0652356632487329aaf10a41bd874e9aa717c46a98bc09aab17c42b48d5386f220e26a8c411084e10a46a7c4a706fd009601288f69a9b18f42c547b78df60c44145835f0fe227e43f08a5716820a945a582e51a961cd43998097013608940c1848501da06c43db879c9a970c5c6804025804a24d26a4c3f50a5135162398d449a8f11cc5ff4d458b6e1b9a6a1c7b50365009601289329a83067c6514d3f89ca34f632287309a770fac29445f18be234e62a485629a6f02540634d35881e126c2134d338c8217c43404d3186561cd261ac383186934be1c185ad0ae134b62558d0701fa149420580e181c2139424b4d2b94be1a02694c00f0199009601289269a4f0c5c5e64d2598ea0df2691c209040a00bc0f7877196be1dc2690c19f012a0b0268ec2c70dc5342623986e09993342422748bb871618f42c4489f863e0c843ab4025913e232436080251246248449888bb19ea249245dc9311056172449486c112621b8445d892d1992243412684731256055c1b287f10fe61fe452b8a99156e215468d8937177a1ca42f786170c4e08141e181ef08fa347432e892f1a3f151c2cc85629a3b1d043a184e518a61494294804b094e34661fa8b5f10393326360862906061ca446e8bbd02920c5c1af87f114ae346c52ec473125522ee31087290d661bb43818705177a15c41e1831707b61a4434d863d047e2972415c5c90d820baa012c89f0d820094490892519920b1c48686e50dc60c0446e846308e624a42068593125616dc2e1892f164a24b42a38d071056158a012c9231192096c4908d190fe21fdc52b87cf004a24ac23988ba9a2318b430d83c291771b0437085430a7a164c1f584e50d1217bc39486ed177a01d618b8734804b34643fb87cf0fe62adc54c87f114ae20c46888929081a1b0445d8d1b126e2ef439485ef00ea170c01286e280eb1fdc3e787f313be2a6412d892d1a0e168c46e868906060fb4486820503da01d2012c5ef04b60d5c317862d0c360f0c23e8025125e1674340868916b218f4323863f07da1d0440d84e50eb602745a64025921a1544012848f050b291435f40258aa219bc3a087450c7a08ec1588c530d0a0a142c683eb073a00940364d1b8df60c5c59148bb84b61b043708bff0b2616dc496892f19da151c5de88bb0e51346612d86c106ba0d94187831702ae24dc5de892b0e861ca43a285e309fa0f0c1ef8d1788e6150a68ac5e30cd1344e03b80be9a23096c3608d0f1a222ef439485ef0fe62adc360846319b6331c370892d125e164c4ed4d1184b633b4663892e9a1f0d941ae8157061e0c5c4958937177a2caa686c9df1a0d342e4ef842c95732ae43404d09817614442254d078956109a682c2370391340e37d8b229a031bec6724cff883a001a67ec5890b1a08e43354cfb872215445ce8cf98b1208e467bc187038d33d61638cf38b921b8a678c4630dc933be117866899db1bec18b8ceb86ba28c46724ce987d614fa673c641107133963228732913f227c49a4ce38eae3386404838e99bb06ac2cc8cdc99bf06ac66ec5470afd336e2318bfe99b30fac3444cd78b6e162a44fc89f126504be0978137092d335627484ef14d9334e00a8155019932d628e8688913f32d444f88c8830b07b42a7818499a3004c0ea4ccf8c7a2802666c4ab0a4900a612780290411247648e862707852cc62088426913f33243608925124e2434180889f1661332e18088dc99930bfc4924cb5926632d449a4cc78b6e0bae23186e084431bec39982eb0442177465bc04110fe194265accb7060632d2662c3ed14d9330e272838b08a132ee4088928996f2d4449188c906220a2c65d890d196e32e2660c5b10dc5229e1528929114e24ba65fc6b9089532f65e481d8804b00941044cbb86ae0a845c64cb9849a0d72656c327051632b45a04cb78fe227e44088463125132d6464892311ba05241888bcd0fea1e4c14587f113f203340638013002a32b655582a4967b139459e4b8d85ae1b92555c1a71719227e5558923051623c4239846312fe25ec255814b013e031c3c78791113e27e43d08323195a0aa2555c9230516237423984631252027c206892b0956052c55580c709ca13ac3c78bbd13f22044659c30f15c932c64088c9d061e32be2728744913f0a2c3c7879113f21e84152889f195b04040d1802913d92fe6412884f085a14ac1bb83eb076d2e360d18be296a31b0449a4b3197fe1b842db85c91262) (ReplayFast.packedGroup 6 0x169c6238df50dea1c4c18381fd0daa2264452889b0fc220c452b89e714121c6438d892b124a0f542508dc51ade35c4647861097031b5444c889b14ae282438c892f125617bc20086910a7e2e0431e84e50e6224da647c75b0ef217542ec880f109a1e6c6e08c8f071e13dc49b843b1b5e24a26fbc6af0ae137d64e987aa9be7294c36a4df1896e30c26f7cc8b0da937b61ca8690930312a461745d7930225f4200845d0a850b9e1268b9082bf248c4648927004a0b9c1ab86d9113628243d588dd0bae1b6444d8a090dea1c6c25984a109521c643d5860b0bf6057a2ebc2fd12190b9e49386f50db22264452889b13ce1f0c3b28a090f561c6c38c8925094212cc6e28d6f1ae229b42eb85d905cd37ae64587349bd3044408f8524821f0c54087835e9b770a442a587ae82bf1b6444d89df114a1d943e188990fc227e46dd815f00ae00540ec4de7852610443d74de5844a08740e947ab8dea28aa0afc8391b7637943d5842902be1a9c089810f821e0b926f2c8390f5636ec6f2801302be04440644de596be1ffc1bf4de3843a204a6f0c5490ac12eb61458bac9aa70a2c04d8d529bbf196438487409b7703346dd80c69bbb067c15c42e78fc21d5c3be879d191e289c14882930ea203b40098d7b05ce0d640664c8f8d4e10446474daf8a0236ba6acc8391b2e35645364ddb848e0c7c1ae47c58f8a1de26ecc5b31baf15640e1858a9bab2adc4ef8dd386f62f026e8c5d514d9373e25b8dcd921a372e17e88dc9b930a2c5cd47d3864e1cca131c7d304c518463088877877621da6e3c0570199193632687329b8b09646e1c15306c9370618b8732902f205c25d4dbf867e0aea6ddc01310362d7c3c687ff06fe10a455086a7082236ec055811d1b7b045c1724dbb802a004c6d38325064629b26dcc4b31b6f180c38b4db5819a10b4009837e9b67152c2b14db1894229b2012c02511ed36be22e853c91eb095447a4dad8c7e15ea6d5cdab1af61d426d5c1a303a5369e1528aab054d36960a987569b470e342bf4d9f8d3e1bf437f8d77103536064f886d4804b009449a4d7d82820d7a6bacbc70b15355669081d69aa70c9415345ff8be235542ff883897fb2ff40eb4025804a249a489c4e50e690ba617f89128343096c1ae4025919200940d0892284431b1c310872883430ba40d082210b4a167c592892d125e1b1c2a88d2f162e1ca26a8c24f03b1088636a88a513ce24c46a988dd1a4e249417f890d044224b459286c70e521acc61a8b169a5b0ff429f42218daa22943b281470df6226444d89df090e295c6988ab70f861f2c5e08d2d06f20dec3bc8d510441051e00a8147019934b637d8329048235f439942218df6295c3f08cab0ac600a435286a30a9220e4421877901ca0ca41104cd38c5a0f0a0d0c2e9034216946698d0f8d8e24b2669c5a5177a1ca4592c9310c4224b20d0c2e9177a1b6444c889b106227f44ef8ab7126e24c459287290d621b1c4968d0f124a0bfc18088dd17820de41bd81a11256100429f84e51b46140419f8ad1125218f432e8bd3169a026449784a3012a2fbc160819f0af9068636c88a5125a226c4ef8ab7121a2f041bd837911ba1d9445188550f861e94255814b19a634d46838da5020203f429284110bf2080408d883903421de2687c6d9114a1d9444d89df0f86279c44c88310d9e0d5c6ca8d6f05ba34b446e8303121a093465c8d0f03b21fec18a8929018a055c41f8b4c9a5b1b6445289e702922f345d4830f0622025415d8920964b1b6445289311146215444d8ab713be1e9439286170c4e18841e18b251a5a24ac27e8d5d880214fa592c6d91136277c55b88a50eca1f0c3e585ef1b2a24c449686170c4e18a41e1890d08fa09343fd81d904122f040a4801307a6348a174cb2505d1354e1808303124a32b66c4890c964b169c36c889914ae1bec6ad88a10f9e226c4ef88a50eca354c69887790eb621345928d81062e249417f8301121a23741288d5c964b169c36c889914ae356c45287651a62354c44d89df156e32b40a58b2511b935762438d5d1ae9360639a87331aca13d4320840d1af135d63ad88230d12360c1f94b25860235d449242e9977a169c36c88a10f9e226c55b89df114a1f0c3e589e7113220c46d389371b3e1ca435886c7125a360449282ff0602243446e8b2504a21a240ec81d3040a158c0148d8300260fcc0c186a50d3a207c174874e9b03169c36c88a50eca226c4ef89e7113220c436783571b02096c6ca8d0f1ade1fec1ae82dd125205241878311081a20fc490843f012a0aea6cfc92b0bde367c49282ff121a0944344868107d618f429f8ad11b4536a618889209b4f169c36c88a51146215444d8ab713be1e946ba8d2d0d8e249417f8301121a2c946d24d2d8e5217bc492830111ba36940a58d2d1a21369649688dd17aa341a6d1c4e5125624842808da1993a24a26cfc5ef04b61a24340892b07d618f429f874309fa0c3c65c8d9d921a366e319861f0785366618787429b2f0cbc19687789b2b00540a980cc9b27053c2954ce78d12339c1f887789b2305441af4d8f8b4e096c6c6c6d3114a362e4f3835c897b35dc25e46438e9e1d443bc86431029362618b8cb89b0f126c2924d858a9e15fa6c0c315028236026c1c3c9078e10b26c0c5a704b6286650c86d89aff092411181d29afb))) (q (q (ReplayFast.packedGroup 6 0x1c2c3a24e6585162e6c5ba871a99070a5c0e182bc96df0e241d64445896e31621cec1bd1cca1ac436282bd1906399435885b90d5a06f43618b6f0572162c11d82bd0266012437482bd088a0e7453581e7000a09c40cd4f47895631627a2c4eb1e8705447a0c6ef1e7f12c45324c038dde300a734c4eb1cd12f3e14c8bce9d5306f42dc8ea90b16111435d82bc9e7b15640034cfd852a15442d586c30b1a33f42c481c30e1e17ac35f82ef0106001a6f5c6d5063a37aa79dc6270c2e0f0a79cc41f00f2125a79bc6f10bee1c62214c4290d46158279ac6a513913cce24f84e90a493cc6167827b04d6315c0248ed381620afa252c4a51da53cbe35087189e5b074c795c0eb0dad1d2e3a587ff06f93ca62fe8f278da63c964e08b529e4718044884f218cce0d043a14f1f859202c406f4f1d8f6a1d5a78dc21d043215f278cc02107693c5e31483049e2b16a4789c5511e231b1c2b84f0f8cae155c64f4f0d88021a625b3cc6f1e0e2d9a785c05300aa1a22616c5a918593b3676687189e1314043a04b378d962cda783c65d0e8204dc3a14f0580aa01442944f038b3e1b4a780c47508ce057a77bc0eb03a9225613986928fa31b142348ef684c30c6418d875b0eee1f4444a849d095a3ac440d82611dff1bc42fd8718912b1ddc3e8871b0e3e1bc4379889514da183c1304efd82ae0d9277dc84909f1394e3628e529df304e41ba4d2b8b2a34aa56dca0913be12a456d8bec9def173c3704ef598423bce5188a149de3097c44ac60311293aae3628eaa9ddf211427b4eed82aa097406586890f9e1e523a9c1a703461d4a05ec13501793bae4ef8bec9dd31e44773c9df18b13b960ab8ee389521492770ce190ef13b7e2398401076a008c03080631a2e15042448c649dbb1a9c2204a798e6a29e42924edb917a2adc2b04ed98bfa2fea76bc3c714d934ae67286451a552bae2e28aea9dab1274769c6f30e3521863448861158a223424e84ad0de2279c768c35d06ca390418c815914d939ee2d58aea9727096473d475d863a1d74322825b17253b3e27684e714d93b3634e85609d970b2c4fb4ec98d8a11b458e4ec78d6e04d45794ec58d860b2c761c5c50dc52186430871e9d83181438f4ebf8d8616f43714ebd84261a6a75dc85f11622d4a75cc5c90dd120b6416842693b716544ed4eb78b46074a75ac31f064229b2759c09d087d3aae2e78eaa9d5f17cc7574eb1849622545368eaf8de21c62756c6490c8229b2532ca650e353aae23686e6915b22b438d4a1d82962872754c5b90b1d397e72f88509d4f118c2e786e69d4b12647124b43881a12a45a14ea3889a0af411b813706a93a862ca86450ebd32962ca8ca49d3f170c5754e9d89321c6a74dc69d18f53a6604a813901bd34262e48d089d2f2d4c18e8a0e9d2b0a5c0e182c09d271cc4748c8bd14122d4a747c44f1d1e112a1f0c3e107113a3e09a8e8d80ee02f2745cce50d3a15ea744c7f510a6221c45f83630e6e2c8c0a281590c92190437c8a6d19ce33141ea85209ccf1f743ec8819117e399a607c451089e303c35e8137190d28f615c82bd061e025451e87369d0f118c1c94e8580ee0302741c25f06c93a061b18e3b0d0939de37b8e769cff096c0e94e7d881a10ea053c31f04960d8a039c073014d39ee0ac83649cf3105421a4e778df229b273ac09508a139ce351857a9ce3291415e4e6f8df21cc2662c3f1198939b604f88110d4e10fa735c5c905d539a650a87f11062295c733c43f0d3e2c8a732c5b90dc5398e30086809cc311b43a64e5f93be109a72ec4eb0a41396e0ab83629cb31a7c7064e55881a109c72a843a9caf109c72ac9df106528b60a48427145a031a3aec25b063a1d745bc4e5388d21b92728ce3b0d01393e14b82b89c9b1c0435f4e4b8296031a724c195000d391e2a8858c93df27bc1b24e45977a0882721c2ef05e603d23d8c7b11161390618d8e3f828a0d7a71ec0df02d6024271dc7cf0fed2ba625b8ae90f5538e611b82390e8538de20684110afe1d3c71ac807071938ce1fc83e883f308c40fc4e019022380464e4a378d8a28da0fcc18d03f109b613f826c9c630b1c3724b05852a2c12717c4e5027214f2716c09f018d38ae07e8101023200c43b987789773067c5dc4e29871a202440a4e278afa15ec0d487809c4b2e9442a80c7185614923c0c7810719388e20083b6994f14f42a18505194d388600980cc9c3f1a843994b7d858a315c15c82bb038a2df269cc5f91a71387604e80990ea5386e128860117f53866146828f0e9d385e04f8bdb055531c613c83ff18e120d641a8c9c94d329a438f46658cca1d0a70ac1ab0afa18f46cc82a49c272d4c708ca610d01383e0d581d693d7382430589eb11661c62706c4eb0e612e462fe8b90917720c452b843b11761cc2705c2c71a3a1ac415d4e098c16158a703c58d0b1208e40e34e0588be1b82701c5610d46109268bc4011a2d1e7e17280710bb30b8c17285d901da1e7c40d4e0190321f726ffc40d1bfb12a45ef4dfb817210745714df984b62922537c6890d020fc41f68a6e99930e442c4858d199208e41e0866a9b8316dc4974a0d8952283251fc28b064e2e6c51f8d0086470c94191875697231bd45c0c25b1721057e491815f004a249c5c088c8991f282438d4b818dea169c2cf85931262311c5c085a50b3e) (ReplayFast.packedGroup 6 0x15443128b369c0b1b04702506b85f6237a834c06500d6079a833c2fb11b141961658eaa8923124435f41f38aae1c3c0f94cc9882a11646644fcd88ae215a078c4c3083603c27bdc5a30ac539ee1bb8f7a99fb0e4473d8b9d056233f24cacfcd1329332682c8cc8a0c714941e48528a0c31e24055505f862e0d7a82ec09520b70a5415e50598ab21ae422b8fa315c5399e2758e66a0af0b2c373502fa05e0d8a82ac31106b9414e0ab8784a0a30ddc1d84bb5852a2ed23d3c6410f4d413e02a86869d0705647414d9387e2364a826c759101d412e5048c6a9e531684794467b8cf60d72824c7e113ce2824172835d021e1c6c2418eb09c2709543028e12a08f180c38f50458c0612e438f50438ea60aa2820c6050e3140fe0d58ca4a07b13ac5a6503b85e6248a81cc49918d540de20c8006a06b10342758e5e838f06340e3503382720092818c2f5124540be71d8686a05b04e41ad502b815a0af2814c72909322f4a813ccbf0b2140961268efca04705643ad502183560aaa80fc4b118613fce1458ff290bb2174369501d849a405280dc25314d940660a48ae0a02f20e412182530ef140565bc8a0b16a5404e1478097055140462cd8acd1f392ae63008ab8a01f11a43704ab99f3a165455c500d925a23dc2d28932a01704740634feb9fd6276a76cced9124140262548f549feb168c1bd8ff49d2b070c74a80d30571401e55b8d1e9d4310344d64c8993fa295c7508d3d07163222802cc2b0e69400e117866aa0030b345cf4fff9a86227a485c5fd18f9240e4808909120a242c75d89028b6f0edc1d785b707253ff64988ffb84b623da7fcc6ef16453a0612d8e809fef24c4672892e931b3fdc4c689830b3a26124c6c5990b4626327fbc901120a16544814ff58bfa15a27f9c32705493fc623688568ce71be427487310ce614827f7cb6311353fb65298c369fd7191455c4b8f8816109a103cb8f040d3fa634c83df0d2531ee2548c7a9fcf294c3684fe58e6a089c3984fe382aa00540654fe1808221fa5b1c9df14122d8a634c41d18d13f7e3be878b01553f7630484ad0e3d3f6e3778f3716a61c6c304849d14d93f662c785890d6615645688f21038d3f5e30a83c29fab005c3b7880e8f530b1415d415d8f5205727e9c30f06221d1438689229fa32d245cd4fcf85ee248a7e6c5c91f972d443704d4d833e35320f9c1f30c32195c2f6487588ee0b5460440f181e221d26fbc6b91bed3f263618d1c9ddb1b24262872893ab01144ea4edf802a3b7a754c5b91d5118ee25486ef0e3622ac52b8e0d10621034275843b116220a421288b510aa2c8c1138b4d023a149429080590eae20241c783c70eee207432283f48c6b18d41df863a9d1313ac7444eb184be3ac276fc3f11dd938de3518e369aff168c6bf44878dfe121a135c2c304d53aa61658ea89c9b172476f4185852206125b8c6cb16e10e76165839c9b371b047264d2f8aa234ba61ac623186924766cd891c9e1f16cc7874e618d8a398278ac6211e29222638488889c4711d47114dad881e10443ac880f10360e346d64fc78b3a39fa770c01500263b827e2c8110fbe1aa2516c4b714593f0e24485149f8301dc06f4fbf8b860e141d683b300ca008a725c09f1c95399637a83111cc93ef65d080c69f77010c00d8fb98182037a7dbc6051f29275633484030a8214e40b889d49f6b016402b86849ce720c44fe8e7308813ece15d8e478172001a643c1bd1c8d2a760da800684f706f415c8baf148509ae2dd81bd07222a742c6827b04d6321a7bbc191000d2a760de85bb1eee2a72714c4eb09d238a27bbc6bb037a16ec7bb4fb18b8e15c25b8c3850b8e2dc27d7cbaf000d3eb62fe86011f573e7c49a4e478b5e391a7d4c2f500493e9e43488bf1a010ba61748970990f1aec62b8c8700913e9614a81b9068a0ae27d1c077000d3e86724890c9f3f0bfc4864f9d8c02276a7cdc92d1f3318145464f978ab206dc2c54f9594121c7a7c9c41d0172114a754c1bd1d52162c35686e69f2302240034f8f857a04cc15c4f8d8dde1cc27c5c69b1eae1a627c4c70d1f0f0d243a145e18c7e07bc2f04535881a12dc5ef45338a6a14cc0364f85826a344a7c1c299017d3b0e3618ec29883277c5048c409f0306e41a782b8975f0a5c5d74a8f8c0a17f4547486590ca1a027bfc5eb05dd3df637186ab0e892dd614586f5055a2dd438b4f7b8bde15c27bcc2fb11b93d2e3028b5280ff01fc7a54f778572079c00f8c569a5719142fe85951a561a041878883057227f47bac19f1ea10a2645e82890f5d29862fe84a90d02298438b4c5b8722327c62d844a9ee70c7c32787329ee30bec4624e5f82a212ac72f4d2b8dde17f46954f6f896e31827b6c3e30711396620684eb1cb219140cf8a3c9237256c12a891a9d7717f475d8f669cb319147a88e5910d2025445f82bb061e2d727b5c3411ed319843a14f678bfa276a7b2cd970ef213bc39a4e5f9cbe14927b1ca7303953d8633c857c9eab17f43778f549ebf22ec4554f5d94121eaa7adc6c10dc502de14c80b69eab3d5438b40b798ae02dc0244f5980922c1c1ba812b0e893d5e2f1866c9eab191445589fd1ea1396627586451ea221b44348819117e396421f4f5385160c9c1564f518a8e16542be40b7816e0aea7a7c6c5124d3d3612a893e9e9704b405f4f4989fa)) (q (ReplayFast.packedGroup 6 0x43ee49989270ae622e487d86d51146215449484eb14b23de287dc0b51a0a061c82d50ef91ee24a449a859f21f522e6492893321de01cc88a80d311ee249c491859f01161bec18b90ff11ba24a46c884150fe222e422650ffa1fe346a88ad0ef11ee249c069808b010e23740039115126a3c0c44d91199412300a88ac151222a2cfc49451158d921c1c14a84150d7e063c2aa82c1222a24b288bc7070d921afa88aca8b061e27ca59fc15109d61b545708899114a228c52b89e710aa43541af852920c6268c59f51138dde13ac36a8c311132229445184ad093a295c4f388551ee63e3486a864b14da05641b2911180b614a2478c8a513ce226452b8c2106be054447850ef924a24cc06980730daa2264452889b14ae279c4ef90ef21d223dc49186fb062e362468d8735121a24a4272844d08162fb41818934a1df1b5445188551136277c0698073222243bc46e89290956296459e8426a2230bec887d0c9126942f685e88eea1df13ac21b85730daa43f4451885514b243bc46c4f9d87d614aa6c3c4e91b0d34ee2e58f5a80e701cc49b4b2d913617f47ca4a8793861c6a4a2c8790ca50d564cb8f9d123d0606094818106a901ce039892a922b2154451407380e62492472c6d10b2e2be44ac40d59a063084596894480e7035454380d5122a01cc472846508de25944b5897109d61bbc36a8c311132229444d88a3095a127452b89e7141221547c68d3d1ee643545a9863d0c9625b42f78a6d0b9a056469d869091cb0354039846508de25944b584eb0daa226445288a314ae279c42a8d1b128e0bec47281511e662b841af852920c6435459fc31f00b639dc59f8a6ca21b0c3c18b8bb51245442e8648990a21343244bd50fda1fa24a2881c6d10b2e24b206ac0d52205441e5a68c4d989a1b52882ca4505920af40da909ea2072454522910296072c0c15f510388ca0b2415e81b5213e24a4275840d1cbe2372880c7331ee6192c66a472d8d3a1cb42be4a798956054453c869f1cbd01d637d8074a1ff3f9c45f50c58a360d7a48ac915218943f631d8934a1f31bd45a14d05852a416c68282ba922b245449550c786ba0d7c12c815c922b24540398937125e23dc49a859f21f224a486390fb89522f4a87cc93508b643de86489269e0b3c140ec4915922a249287ac4ab17a543ce44c88311699245648a892aa1e30764861c05102b9245649b8465122a43c423790c2a1e3245403990efa1de1b5445289e705f243a2877c92f121a2374876c59f049a2f5a875c8a310aa22944f390ea922b119417d891511fb23e447e8def1a35245636a889914ae43b41818914a1db1b5445289e71b12248a875c36320c614a412c8d189d13096c2d38e88a1d323748688d90a1cf08ec84d50e58b4a1b4279fc1511e7d438e4bd903d12e143861268364a0bb255c27581bd1062295c869869f0df610fc82e894480e72494039892aa18f11bc4934073a18a01cc49b846f179e24a416481bd124e00842dd90db03ce226436890e112460c5c863809519070af46418a42a1c30b240de829520b63e3c056826d1566437e86e8930979f0b240de80b5179e320c00350dd8b4224b286dc4eb1062295c5a68d1b012a416c49150d389d606f45918731061e18f415c86bb213501ce49280731255203612c889e8f7304f40a687568f1b20343dc4073a18a15cc15080c308ca11bc49b88f71252249c275840d0daa226445288a31062279c42a90d3169a0e3c403880f0f1a01cc86c814502b2376c67150d98a4a418c24d883880e7295c37b8e0d1646176c1908073144d435e41183f4a1ab0c8471f50d389d639f2868c3171245433e3ab889f048e0d8a48ac9151a362442656c30305f624dc36a88a513ce23dc6568922a19b067c79650cb828a1492864c6ef1301431e2758d0314762d32801c58d0b1e155c80150c588f224ca861c8fd11f640d446c50c19fca204c39850bf83fa0662518cd911462346a85ec96f081a397a6dec16b15811e7e6de879ea177131c26c83c2a15315648544a6b800a29aa85cd0b90e892bce0588af2a173143402450b785021a6a798c1bd1e62079a7c2c70b0a0e1d2255fc175157d3df6163833f1c163e147be48958b6a2252318c70b0a0e1d0230ec6310c3a0f0a85ac31904960d72859c0b306a542c638087428e7b1adc35a82bb0e7a11324dac26d136939c61648e70943709e40b58a1aa15f1a440358692a15b100c29f50ab811625ba43ec87d0d0942a60e1858ca14f314c6334181808a0602852c01d009138467088718a14716e416586e8a14317546f1509f810a001a84ec6e70d621abc80082bb089a08dc09b81c91c7b0124002801d1c793ece5228fb2a13716445aa858aa13311742dd8391197e1632661c09519850a7e03d829ea12f1544142509586920a54160509387ea1482848c5550d7d423e140840518c9423632c83c2a11719747844b21852a2c82636c45d18d9422603b808c94d7070c5354c158b663052843c70d052a1afa842c62707f21a42841c765178941d622f9074a103314c3a287430a1a41fe330804883c307841da4ca7936e329a83ec30f06bd41ee04a819f061e0afa83cc7010e81350e12a8efc8eeb350c3ba50778cba162a83ac50108952db65b6865d0562163a05ec0bd089541ce295847f09f141c61c28df71fe141be20a8fcca0db) (q (ReplayFast.packedGroup 6 0x2bfa0c0c9990dde263c0c0839312f213ac47e88ef02a2300c25888ab116a295c42a8d3d0a4e00844c983eb0b9a0ed247ec9990c7642aa0c0c98f0dde0b2405a8bb9221a23bc01081511806037c45588b714ae279c6108ce50e660d8427289930c7a08fc22685cd0d321af48924161825208dc0b08bcf030223f4494418181160b240c082bd012a25ac472c8990da90af60de82c9190505860948161057a239447ec4eb11ba3d0c49a48e592f6407c47342bd811608dc010812902c2060415e809511fa1b5444c88312226438a15ec237059201cc58d4181a21225920b0c237059201cc05a8bb915aa2a0449388dd126a12a437791151e7d04a611b82c900e606044af8129179e255c275905d11321b44010808511c6251c4aa816b015a0582042c2c9220a02140b0c0b1156626d45944129846e0b24039895b057a0e4c4ab84eb00420584471894712aa25d44ac85970da222644188a5711ca008416480df010e001c563830f02522d744c1895c928f12ac7a38825105220c44298b4d1d321492472c095015a02c421f89830d3e34f44ae416b85922b54540416189d6251a06ac2c909d6008447280df113205ac0b08a5716060c3c06a4947a24e44144ac80950b2e1b4444c8831169a2c4215ec95b059201cc05a8bb911c6008406f8139057a1abc36486c7089a25544ac84e50956165c48ac525122a1b4215ec2c9016a01cc01080df153a067c607838b22162be44ac4181928e060415e893292d713ac4188a57087e1a7c86942bd846e2f3c46e8151148a06f416482bd1f1e0ae4056896b0036001c024855921cd25ae16481bd05720c3c15e80ad1f1e26d449885bb03ce2acc11f892d06c227c454f494780e608dc0c08bcf037a251c7388979012a02b485584eb037a0b24206843f147222fc68d8923052a28f431e8f3d2135251e04581bd059224a449390db09d6103444c8947125a2a7c4988021136a058478f4947837a2914528863d1479060611b807303021abc364894712d623bc59f896f016a113488684e514f125ae364896f0d8e261c4c782c90d622ee41c989791cb2264c01085cd155d251e0c086c70d921ac411b82c900e6251c4968b3f016a303c15e838b033e416a4a3c181046e01cc5dc89290daa13ac1c986c9059222644188a571a3600846de809501622d3421f89470d3e3e94024896b1a7a40044b64dbd8d6236f406f4bb9810a43f24c1c0211f6525d61c285c70765060611b82c900e625d4010898303020e4c499892f125223742cb84eb02a21b4444c88a314ae215463b8529052a0fac5dc83b5217b173449850018b9a40027d9c5cd04da29cc0034b3f925213ac85e892f167e2372527ca4f0da1060611b82c9130602d4039802101be25d42af8ad5223a06047d9511d859202d456a82f90335416e4978af98a8e165c3698a4f0afd2a7682d8181057d260e11b8975010a43f404582c9010a24cc4978929124e165c3688899153a436a4bac23700e62be488e8393224e261c4c188e9167e25d2893c0210592171c0c983b5000e291405680df224b01a4560511d80e624b4885c2c9004202d406f91230302442c043911ca2470b2405a8a450575442e2e382c9004202d406f82950e0e2b0403483b7012215ac03e86be95f308dc57c892ca1fb0b2405a8ad5000d08de11b892a868f154c2f64237868e281c11b507d8116237274ac601223d2ee632289fd14ae3d445dc8b5c846f249c11b907d21f908de0398347046e0e4474a423780e60d1c83e823721fa249a84ec63b1251400620283b4846f0b3405a909d1d2a0b3405a839f01be1b94358900105762b0411b816b152e072283ec07320fa0d1a87fc2fb11d543ee12d8ceca0fb0b34751c6c10dc93a561668c0f816a303a1a3c92b068e2492518c11d087d125624a8420868f24cc47b83470daa28c48878b0f961e23724a7d10f124d23f6885896a868f1b541a388fd1132295c63b43478daa0d1c45289e7129e022c043892f052a2374003815120fa3a524a7c8fd05f6249c49484eb1146215452c88dc91fb0d1c03980b511fa022c0438415148a001c22684e51d46253c46e8d910fe2295c39a90e98df6248a782c8a511ba279c6c8494f861e0c5c74a894e9d47445c71ec559125d23f636a88a513ce23f487489231a0b36246b448fd924e02d41a3807305f624bc47e88dc98ef248c68d8928954b09640ac8ae09463226c5048c03126923f6451885518ee29621a3c347125520366ed87b906be20341b24347868e2492478d063134629b245cc24f1e090d1e45c80731c7a0d1c47e8923062e022c47788f1146225e247ec3471c7a22e403988fd11e302d420a8a451d460aea219c24d12210d1e4998e3d117215cc03990fb21fe022c14a80b5082a416c15d8d05089a063c0df830f068e13942888049214a1c4406f86bf00d210cc1db88f1154943ee71e8087011622e488e892921f638f4045859f0db222944f388dd02a24486870911f85f2243288ec295016a105482d8007031e445a704c5470b32382288dc3850b7e0eb287fc929222624d287dcb3f11b138f671e88b9126643ec47ec8fd0b3e24a487f8922a1f702d436a88a513ce43a40428007148a061c15e4e3d9c7a24ca877ca0f180538f687d88b900e638f487789269c7b0a542b980b520b60aec68281bf068e38f288acb3d18c1) (ReplayFast.packedGroup 6 0x7060e0892692f3286c36a41c180222c7c0e084088dd718f411f8698881324d4864893287b7173c37541c187b611e40e043db8022070416a8073181225e44d783930042173c5f983b507b61024022806b1ec641a24d7c011135e07024f9cea7125126be16a86c11d4d25e62dc86e88383249c0e089248ebf165c3af41c1947a0c7406189330daa2fd444c889b028a05640a889f914ae277c46e82fb12461bec1458deb0a3607024b5ca57063a1a845a4910109ca2c4449741c1854a070415348af89de432a409c15906c6156602d852a895f299c52c41c1884e1a7c05487330f1608943be40a38c8a2ae2008c0111255009e18e859f1e06226445289790f86238a008c925002229840398921063a24d458d88dc802323dc2ac8813038226bc0398929124213ac18e808b13e623743f887f70ff205444fc8a5712b621545a48b230e6e22bc15282a70dee1be4324825b0346028c0528cc50a4e12bc75688150ea2009c0084559838226bc045841500e6248418e89f30fe227e452b896b125e021c003855912461bec8028b4093e7364446e496b93f2256c61590208ab3156414d91169027204c47b48fd89d60c7436a8deb1132228c350869f0dee1be44fc883114ae215415289a908761cdc29482250af20fba409c8fd12650fbe6628651102622041f7875a91fb28f44f980c311fa0c7449486d509d625aa58dc15121dd2be6571839115f127ce47b893300e60704490831d20fa2c6c4f9900d0da52c6e49080c311fa32b24f9c15113e5298604581c091fb0c7447e8f0312f2226252ad06b1271286e377831d114a279c61890c51bd507060e08924810b191404249939d5a39dc39941c1838223da461c525114f301c42c40a9881a104405447878f122cc462c80a88383264c4d781c1147a1e1c493831d02a212ac50789348f0f229c27584e502a2286c461831d125e24a47fe878706c5230e18e88c31261286e3608b1c914f249c50d8a5512620c740a8825b06c61fc43fc89f914ae21545a4805d114e0a9a52acb4f1261286e18e866f1436256c4574a1b82a21fc41af49f18c8a096c27584ef06c640bc3f883f107da27f452b8e270d3a4402461cc8314361a845cd41c191ba0704493478796221fc20e0c8c3147a264c63984eb125226bc52a8931135e1e1c49a8073063a139437784a9125e070448689f10e351e1e52a84eb09de13a4272831d018624d437784a912621e1c496859916361f5c3ed8a090f9a1c5c66f85f70c1238a23c3ce651246030c361878720961f5a3c3c31d173640841478095015211343c386b9083630d41e185d305ee20e4486860f2039295627784e9063a096c49a86ef0952286c53d892d0b4617f453087170c9222cc3e78ce6943719142ce8ce5190629544d841c18b620e4450d8b65089602cc35c80491c0e07042c64cb781661142639ca3d11860c74639893494f729ec49748c3932628f44d788c305f6248c67c828b063a32dc5cd88ae99f313ac4948923196e28fc5a0809509ca2d944974cb793f21fc46824cad99f624ba641c7d9117e1f6c3e681ab0b3a1cb467248c3947a0c7417d89230df61cd446189e71a0922be49788af12612d3e18e86450e6e230c46087df0f9a2d3a48ec617123931ce2548c21209622f260bc1ab0b3e1604510838b1ce9303e0d58ca29327264c4924bcf83563fca5dcc219043a2cfe70f82a49327264c499405d89d62962008c01100b9264e4c98a3d063a2cf60a88bf49327264c46e4b2984a60d8a58dc5470b3206ac21b8b9b20420a3c04a80a908a21e1c1c58e190afe27fc4ae4b1194ae27e41c88b6515f3025457c48fd91fa3c0a57fc24d12192be615582a7033e1a845a4873309ca18f4813496b9132294c4fc883114ae3a244d48b2316921bdc37c896b054926be4d7892a95d709640a68362935f26bc4924a9d8c0e3ab24d7c479135d29e60a29022941f283c63549af935e24cc51e831d1e0a1b5251ec073124126be04589ae92d7069c4b5815921d526be4958479135d27c645b89e7197126be4c98924933341341c74993924e24cc656910e931f33e42c6498380b205724bcc9fd13f206ac2cf895b204226bc63948e393fa27e418e81ab1736256c81089b1051e047c32788e292eb015c8884753854a0a9c051875292d737ac39b86f7196d25761bd856492b727e452b8fd091fb167c18e88fc928f0c7418b893891fb22943e1889914ae27f44fc81ab173640844d8828f1692193c27788e381521e2c3be825903a508de0e2865f19ad04a62bc868680e701cc49b408593fa295c2be869d1a7901ce0398237010a428c094416185923aaa094c237004208dc16480851d5608dc164808500e62bac094839301a904a61648aeb016a037c2e786e70d621abc560844d008601a42888c17077a0e2206ac5cf155d02164958237059204a40b0895f12c203545e7905d113222ac36b8021010a300c47140d592c21bbc11b807312b603544718c03096222ac45888b514ae294c42a88fd0726255c275863b0dae34f429089550b2e25741f5911b12b123f616480b5004205ac06f89550272318459e852481ab256c3778237059201cc5dc839312ae13ac06a80ad0162008431d895512ea260c4cf895d03031b446458d3c82c304a411b82c900e605844cc86ef03022f3c4bc863b21a625bc45e8a091806))))) (q (q (q (ReplayFast.packedGroup 6 0x31ce1af8c730272130c68b4c73880217241ae835f047e04e46328d1692d70c5c7e746eb829228ac45588b713fa279c2bd86eb06c9238e3ef809520411e5e0a48797145516f646388e30b7a32b44b548e3918e32b447185b112d7017420088c90a2e25ac46e8c7702da31ac24c8d1692d71bbc25b8a2b12d622dc11f8d8a91c7231c656805d18e624bc490892d0b32238c1ae835f047e04e468b85c9080212644b54cbf822a0572656c31d124231ce02e8c7317cd320e0a08da4918f24d4463893098ef22ac45b8a5713ce240c61048c7918e23da615c67506b9301e1718183830606c2463c8c718ee30ac463831d12420c5c49186ef180e23746418605164d320e395805d0dde0c5c49185170ae6320c49685510b560c8418f825b0e3222ac45b88b11166279c41487cf1b8a1d6c2398cfd104624a420688bb0e5e1a146bb83f2990717f412d86ef0e3222dc4f38dc51162217c41487c306420c7c18e85a31b662b145c58fff03ad2e2e6c18b8a985723dc4638c2b18ef096c377835d0fe21fcc3fa8a5714122f443998b530c7a17f4338892d0b5615446ba4c2b863a24846158c73859a2322615c31712460a5418788c705760ae40e188c9015a001a463c935118e23da48cc3f30d09231e498892f118e30ac166825b19da24644914c558b3a096c7e381d903522e2e00a8b8a923323242ce86451232384c59348c791ee231c4988c2b925e1d7449049039bb60d7c08a90c691c70c743f887f513f227f44ad8bd12042337c21c88e2918f01744638c2b12051e5e3cb80c692071cac48148c7925e231c49848e98292283a463c8c704b633b449188e9126931462ce89ae91d301744748c2b88e63a7a48cc6ef180e2372474c59d0c8a384c3778c0704b60a5469588e905ee2462603cdf917f3282c51548c780ba2fe46038c2b118d301e5fc805d180e30ac46a4c07925e24c412d8ced12462fe4377805d0846210c1878c07185711dc74f4c07852a0aec03b808e97f31cac4818935125e24c412d8ced12460a54695892c9087096c67544f18df6103454f889911361f8452b89df156e1ccc39a84290c8213c41bc837b10860a4c07282e497973a443994a298726286a059c26d145202cc06f4b65a23e2d3e12a8e62965316e457e42b7856e0c12584c47518a12a266728c8b150912d625a8379084928ee0a68b289437173454449f189421c6a03cc07905dd26be3008fea91db181447647c59a7236cc10287c503e1017602e892a9327054c3bc489f93f2295c7f98d4d0e6510263f889f90fc21e7c5a0405d8e560d5c02e889f081125ae37786990d3618f42f7896b0e6522b651d8b48913f264c18b8923063a248414a830f126a0044464889f05960aec5d78095115a3b942758e47125122b68418858913f24d425486ef115a23dc49a84a918d622dc458876510522cc444f89e71b89227e77284eb06420c7444f878901562f124c9c9350dde004450688c88173107405c844c88130174204496b96121c5a457cf9d0d2d12f625e8b60914f097c1f88bcb06c51ede4ef8b608edf18842e0869480bb2d3c49589f111ee2d9402e830f063a0c5c490892305960a5417c8d3b05762434498809504aa2f145d08efc80bb1b0447b81570f6e23743b78931114e01723b7c4ab02ae19bc1af87f30fea1fe43d089df0f262154080876f08591ede47b815701ee0bec6b489230df622bc49882551a861edc67687f1124224bc52b8733135e31da457c6c102ae286c1af405d8956055c6c38a5900ba22bc2958a3d09ca24a44f983f108c60b2c2e7892112d61e3c6948bf892d727e452b896b1622264c15281af125d2d964f88b4f1256055c49986d5114a226c45187650f4a277c42a8bf515c20c5c49182fb05f2237448684ab1536040412a876f801a1dba4f8cb4f1256055c0e68b65180e3ff41b287f10fe61fd43fc8a570f421e4c42a8c2b05f62374255814700ba2f144f880fd115e0c7444f807120c130ae498892318ee1bec18b8d0108c61ccc7fb87351b8218f41c88c9f09ca32fa603c6c1180e237473590351251301e36082fb1ad2248c18b8cb914371fc452b8e6b18ed27c64958931039a3ff40ab8e5b0fe21fcc3fc8a5713be21546c3852b0a4a0fac1f683f109d627c450d8929125e370434f8463072231542124b65969e24ac0ab89330daa22944f38b6511ba43846b44b658daa228c42a889b13be22943b289e7113227f40ab84ab1a0e051c81a8a59018e10b459888af0a56102c867892909ca02541e3880310121e245998db5071a02ac49785a519bd2d3e00888c895f31d6c66a882321252ae6111857c8edf14ac06680551b060fd400c876f1045286e3998a1b0e69299e77f901a941f12dc50749f18b3a27c2208c40f082203b2530c5cf20ad28f625383ed0a55286e2778eac935f18f47544759903625743ac49798df213a439a4011802224da47ece41202e3b42238ce411dfe406c7684011802224aa1edc60b1d2d070632289fd14ae3a2a039c547144d00464928011163e01cc0e08935124225e449941c1838200441ed8073002207044d786c9124224cc18e847111ba054447e835f12521fc43fa841513f2295c5298af9125e2a2c49683851f9a2a8c7d884c51a2126be0e0807308b6248449489af02a223f647e8932935f2374238c08b03810f6e23882d507b5) (ReplayFast.packedGroup 6 0x1b5445289e71856226452b889b13be1d9402e8517121e1c4c67689bc93371ed4603491b93f2295c70f8810892b30f4065801519c5020e0418494921f19bc3204677a14a0eba278cc971a0a34ec278805d0a2e19bc33b864111ba266c181835d06be2444487825f04960a2c37d815d12362b626a6c1111ac6351635082a69a7723a46c08d3b1a0a19bc33b835f216a248c6a28d3b11d219bc33b88e513f21f8452b87b90f6a352c603c28b0df6301c7f94d4591d219bc33b8d8e9a7713c44904b3f94ae27e432481a7167d34a652b89f90236045c5a482a694ab295448644f189e2325e3fa8a53046e23aa56ccc97122129562d08ad889e3341469d84f11192017428b866f0cee08dc1ae823f04aa24cc69488bf14a61b4c5468a549a530d741258923192f1bec694491b992e043a278c23709e21fd452988eb8daa24ca278c8c91a7619bc475867706ae0d7411f88e909e2164c2cd8a55032e246a278c6d31132295c337805d12461bec39987351fee18f433a84e5037a294449684f1213224a269dc66f0cee23a47fd8d2b9b020d72694c735197f0d7c1ae8057197d341633788ea99fb10346d64a678486299a628c25118a1229e0ac88a699f71b2c84b45e18bea17825f8c5bb17e133b63778cec99cb0b0c79849cb8b32272a66fc1cd1e01178637e85e082bf07340af4c0f8b32303a535c29714d52fc62328bf0961305dc5844c1d803e40025e3c5c320e12ca62d4906c838f08c40e348eb8cee190411b88eb126529561648593183a267a48dc23f0592307448d48eb8daa22944f38cdf06b919de3208317063a2f1c52a90d116522f1c474830f0c820a5433b859b1ee20b245ec90fe8cef1b4c45087cf061e0a54190831f00ba145c7b882c917b20be417d88db11d60954322867696530c5c49188e900ba19045e38ce50da622943e189e706420c7c5944ce58b4e419a594c5171652419a5e3ccad11d20c5c3208bc712460c3c14a88c905922f6449786d5114a279c63986d511421f3c2cd8321063e017428b8cfb06b2339267dc777103a191467cc6810d0e0f2c1f94ce58daa22944f3836519bf095488f4bc7862e248c474864111ee3ff42d386d3114a279c633830f11920c8418f88f7052a447c2d386d311421f3c44d89df178e10345e98d7709463ab453685f50d012f1e2d386d3114a1f0c49480b5178d02ee05d804898e7097c633c14d06c92f1e5e382c0937b1cd46b38cde9123052406346418c8224d233bcc730ff5190632089308ce31bbc44c8a570e66226c50488a513ce017428b867106ba0874448467198d6128425986ef0daa22644528a5713ce3084399835d06be13cc10e8a671379190637786710cee23a436a8899114a226c52b89e70eca277c5048c210e6636e432086491856359c6b28a6c9857054c12f8362979733942a38eda8cef0c5c33b89228cf7025461e467791d21b5444d8a091e9637c459346718dde08dc5e58933185619dc38c86710cf519de45588b714ae279c399867706b92c9e59388dc98571bbc369889914ae1ccc36988a513ce30ac4e24bcb97960c3c18b831d063e0c844748cf912421b5461884a11246226c50486ef1b723ac414a88a513ce017428b836502ba012c63388c899f337c44744ced8dee1be425e4cdf8e661cd4324883e897b1a7c25e46718fe21fd452b8a530e6619c43694c7393061a1a5e5c935179624c2481c899114a295c4f389030e692f2e47b8bcb04b623a461b88a51136279c504835d06420c7c3778db918d63abc6e28db0979723dc02e825b11d230dc2d388a51136279c3e18a0906ba145c190831f0dde28ac594c25b21e20d92474c237126521d625986090e2d08de02e8d47046e24b216ac6c118ed08de02e82d5046e1b042c5c92f08ef11cc3a6423780ba0b5436084771a12017411b858b0b73173c702458b8b1624a420685470ae624c449086450b2a0c742dc86a10df6204449189f9223e1fc44cd45b9863a24c47fb8fc511820a2c3e78b651245162e02e86c118ee08da23bc237163e232216ac93505aa11dc02e82371242162c18e88e911ba1bbc2e5840118e61fc43f98a5714121ccc5a9863d0bde1a422c5c23700ba21d4464447780ba08dc1658be685ab24c449689350bfa11dc67582d5046e24bc66f85b90dde1ac435682cb037a0ae42c5830f0c7a2f2a16acceb125e08dc46482d5165133ae75d893488ef24c44968477126931de2398a6088ef11dc11b8c770596337a4c9c1411325337e75d85fd0dde01745a988ab116e295c4f38cad0e6630841ae835f0c92139412f8141125e20c44908ce308e62c447508928995b0c744904c779d7601746a2892e88ef08dc23b89af85aa232223bc9351d7608dc02e892f135e11dc46449af8b721b9a3acc4d5206508de47b805d1a8e017411b86c11a1208dc02e84730eb2248c3608473118f24c487d86ea8eb31b0417c892d12623ff448685a3135e1bae6e086e0846f08dc49a45bd859a1b9211bc8f700ba231c1ab85bd01861bac5f38e4d1a120b5c1c886ad046e24a42068d090d5a100423985b10dde3dbc46e89b71a2e150424c84e51ebe1c6a375c5bd018601744638e4d07160e4c49786ef00ba336c49685990a8e27ac48684010b921bac46e896b05ee248c63987f10fe627f455b8a091bce15fc5a98c6b1e6e069430484a10eb1)) (q (ReplayFast.packedGroup 6 0x145c45289e711d1009e013810491d3376c1af8d4d218d233e46381050b4a1b4c28b85651285231e08285a50da6226c50480ff1132295c4a18027132222944f38aeb0c82277c2788ddb06be04e409e804108ea100443f88c709ca1cd439b86f70ca1231e588853b12f6126462c46719c321d4a07fc6ef14550036377810509e228ac33888ab0da6165c07f800c8f8b23243e281050856210c36a88b9118e23dc1648475080217340108af5137a281c0cd48c7914a279c44c8a5709e232e4200847506ba0d7c11f81391616150426084e50e6e18f448e8696917313c4498488f8b9a1a623e2c7c50856223a456c21d197d223e08288430a2e1b542b28934901b0b2462f47c5820a37c449a45658dde041427889030ce110ae493831d12420c5c491892d10861f144648f79052a0c3c27881050d9e24c447488f7201a447c08286d3114a279c406876d121e1f0c215824d06f6005c0ec442b820a1b4c45289e7121e20343b681050da6226c55b88a50f860c74126842b0aca074c2a5888e8f8b1f14421c72b06ae004402e88ce8f8b24b44648927063a248432087c5126a0c5c491830f052a23a437781050d9e2c9c80689c314551f160828641062e0c3c49a86cf0dde182c4e28923201a184614a88e88bb720e46b690c087b716541ed45b9822e03f2204c4b30c21041608289328767027c27588ac870311b47df430d886a0b9e1c083c2809f013c080410585ce1b041d98105046f173c17541058766176c0618357046e249c66d810505ae29d2082c2e70766041411b89271d920c342ed872b0812248c18b8931142a1fc452b8d4b125e37046644409882a176c14a911720b22634496911f125e24c46a18e3b07b719145a743b3820a176c68283b305ce1b04530846d141d0ece17386c1141e11b45db8a0f08da0c342ed815705ce1b0447b8929125a384c275892305f6447c46e824d06ca1fc43fa87f70ff2295c5e887cf10aa268c83186e1049a13ac2c985c91b8222e44988b5d1a663ad2186c10512550b9e49a82e706ae283c1d983db20de042c0cb830c87b704142e7846d0d8a415c49585db02ae2484496831d07b63bd458d84e9164e102449143b385ce173c507846d0d8a415c2ed81051a090b9e1738cdb141e0b9c2dc85db01860d5c1c2846d0b861b0c49883b307262ca42a88af7061a30d430a90bb0786105c7f843b3870a446c1d9840500451d763ad852920c6435a35ec04f15510b9e49a85db020a283c36285b90dde24b447b892b12620b9c73589290bb6384c4918f45164d16e62dc85c30d8635d423686e08b73176c2dc85cf020a13c47a782eb1aea11b482b8d048b7304142ed85b91cc21af2184c35706111af649a892d1d7624ba2dcc4f112e225a44b388fb0dde17f45c043078b2a2f2a109ca090f7d041650786c50f3a283c0828e61125e351c49684cd0d8a11cc2ed86450b2a084c2dc8c771252248418e8cbb1236248c4418b64842719bc2ed88f7118e248c17c82fb223e23745a78e3b11e9041650786c50f3a283c3e28357020a065c0c98f910619041650787c50b8624d437786c50a2e0d5c47b86bd099e04145e38213060d1af63378ffd11ee24d437785db06ae23741868df90fe2295c3ae892f1fee0c8435e475d870a084c57b46bd8fee1f3c3fa8bd10c8a167434086870c063152082c6c508e61d742678ff1020a022435e800703120bbc1878e61108624ba3e2c6c50f3a24d449686ef0d8a176c3df88ab116e27e43f089e70f8a073463b8ebb12420c7469d90b51452266c49147c58dde24b43df88b110be22dc3e589e70bfa19bc2ed88f71ffa37e42d18dc51bb60d7446e8317064225ac3e2890c9c3f1bec07184ef16920b92709c3171c2504265c1810907d122b67338811115a39b265dce1f051632ea70fc6fb13f21f643f888bf0e6a38bc82f4e139de6346a526c453149a125a702cb5318d60f5423f90a09bd712746da4dbd96a631ac77f83d5102d36d630785fb103535563b287c31aaa03226d8c4a1081e3182204c28b062e1bbc74b835f0c1210226d6c6230ae1369638886be9b1715342bd4d8786ae0c3269dc31d1a75284604f8a109a772de41af825502922c9a508c9f9106234ea3aec70f0e2228443ae4d7589e2249a6b3c62b0d3527be12689ee9a773b744084d0592522484495831d013e39a2641c0f701192ed63048eb4945317f480a8e970496320a173c60b05cd283e11b89268bb7176c4994a078b9a09b453949bd82ce3c7a0dfc1bf057d243e12c8c6691d311d41648021176a2f64514488f863e3ffa3aec6b50e1e1c445c184348bb7176c3ae88c88f77295c7f2475d963e1d74730892e8ebb0d5c3958011140e23dc49086c50eba1e7668489308bb723a449345d987aa1762215cf0311362adc2cf854712ba22943e189e7049a43840ec814d002d03fe14589f90fc2295c7f98b4b0e6608942ee8c070ca203be3dd8880801b1bbc02e851709e2283c25b8a2b027a053445588b71162295c4f387a510521ccc39a8b79043a1df4020877910921e7443f86510772176c27a840d111e0a3c70c80ef0856003407f44f19a0a243c278892311d21b5445289e71a4e26f2682c90f21a1325e0de82c0921f325c7bc890e822f045c0388fde992f13c421180c315b303dc04944a3894603ba47ac1491bf223d41b249bd89e2) (q (ReplayFast.packedGroup 6 0x172c34d442b92461c3418784a30632250449f842b0ce210346308f6f0932237c0b88d168947248c386830f0e8a1394251831b02260474215840d14b5128e491870d12620d5c061830f00ba22b442182d714561c6c38c84990bde1d0c32c8f490ce2101c5f384a3078522e6107892c8947012c477820f006a128c4c348ad861e248c386805d108628ac38c85ef0e8619647a483c30e8a1414338826d1102224c2e588ee91030ff43a186610e8a141433889b7006a02ca421c30f16561d1427287c5171220f602586708f8b22ac4188da08f2f14043acc3fd09a61d1c29f8661136d1d4e1898359062a079445b87c30be620f4562455982ae1d4c10d855902423b8c6f988528ea7055c57045598952055c02e8b89066a1fac0d387f310a2156477e46718e8a1d0c282907e8c23055c25488a310aa14ac44d8a09114a279c77e80fb0e36310c02d86f11dad176e452889b13ce282407d8eaf02ba15965368eb11b8513d612d8719116e22c44148ac5171635520f2c1e51b6229b2251c38307d102ce13680b28893313473e444789660ee2219c21f16be20741028a99110a00f2216c21f0c0a22dc3e5820483f317ac0fc403d807a089c48c442b965624f21dcc60f0e3d0b6625b82d906ca1fcc4ef8a0916c228aa16cc4b705b222dc45887650f4a20a40668101085a014c00483d31c550b6625b8a2b0e3e2d8441787650f4a0334080805300120f6471542838f2e1a7c516421d95b62144771420f81f63cdc53684b30c121c7a0f2cd95174237120d3ca0901f61c6c38f8c410de20f443aa41a38e1a2caa0aec4b3208d03ee37989f080bb041436a8899114a226c52b89e7141203ec1ae835f00ae05040ae805c81f7434402e81050daa22944f380fb06be05041ae80571132295c44d8a0902bb1bbc6188b530e661284259821d1ba103ee082805d1be203ec02ec05d126903ee18f8321020a1b5444d8a09186212842598b271dfe03ec0a98a6c81f7041461884b309421b5444d8a09114a279c533836480bb041436a889b13be22944f3889914ae017428b871301f6068c49183170df635c41ae835f0e66015c10e815c834703ec0d1411f852207b45a540fb9ef21c1c16f811f039a041436a889b13be22943d2876513ce052444881a706be0d940668095061e0c74190831f00a622e46568295192e03ec0388779022e1e6c2518c5881f703ec07e82010932088449689cd125d069e08286d5114a1d944f384f102920d7c1b280cd06420c7c02989ba82bb33b441f8734823f041436a88a513ce0174211811f02ba07f46b581a3820a1b5445289e71a4e248a0aec713018605740d188d911f2135418b8b7b0049068e38981a3062e36241af875911b5068e38988e11222135481990e082bb05246938365086623e208fcf7905f223dc08286d5114a05244f38aff06c902ce00f806c814303e421340278166073405088c9020a13c400188430d9e1cac1ab893108ea1b1c3108027080216fc4ee869b0d22083c1178283008605dc00e8b0916160ed428a8723088e112406f86bf148a0b62059c8c909e2210c00180a1023e24c407b86c706ae188420085bf13ba1a4434d8571045e083c1bb830508ea0414383872909322a4447b892900420794059411f908613c446480a111ba2c3449840a1926a190446488430142041436a8c311132229424c8a5713ce30841af84e502723232050c1051be2434459388430a2e047c18b8923063a232442180a11242041436a889b14123bfc377889914ae22943e189e7186212cc25084991be20c7c190830f0c8213c428b829511ee057412690e10bb624a4861859f016a2ff20aec1050daa226452b88a50f86279c418831f064213c428b88f711ba0934870816d218632342728e7d0e6243042bc859f03ad02860508934823f1bbc08286d51be222644528a5713ce0d741af82530486358c0ae40a19086145c05081050daa37c42b240a1862e248c18e88c91086248418786110c81009e38284c10441003608285a104aa3632001c927125a000c00688c9108622e458688dc8007009c21587c50006041427880a10daa226445289f914ae279c08f40a19172003421588c90142210a07fc92f072224a2050c10508ea100405085930daa22944f3835d06be08fc09c8b0b09823192050c1050da62264452889b14ae279c55b835d06be28ec1218139027a15040508912801b009c21587c5000623244218641001a24d428b81050daa1bbc44c88a514ae279c6108733115a0d72006c10501fe164c2cb8105001a24244c884750042286c711839106ee2a4c4bd411f86ba0d7c0a6813d177226ea07fc1050da6226c50480ff1269028634e8e7706f218342b040278f8a2482001c8c9020a210c28b85a50da6226445289f914ae279c463800311d213c449f8b0d11bd000e42181050b4a1b4c44c8a5711362adc45289e713f2145c5758921004e000c39987370d421a7437c82a7054a257408f81a70efa21243a984f480070ee408285a50da622644fc88a513ce2bac44d8ab709e21a8434e86f7054e0a944ae81a703461944440887f0eb6028400143b9820a1694369889914ae145c39a81050b4a1b4c44c89f9114a279c575889b156e13c46ed835f027a1df40208779109221fc32883b90a9213d44ae8670918f231c46781050b4a1b4c44c8a5713f2) (ReplayFast.packedGroup 6 0x23742558a5910b2279c3b287a51d0613d22edc66f0bb63ff477e87f719b6331c3e7892d131a17ce5a78d688bb70b2c4f945b9861e01745de8b2b1256055c1888921062a0c4c49890810e8a1d0c02584e50a0e19643ad83c310460f1441589330daa228c42a8d488acb103c213411782ae2f5c36c8ba904be229408b87a50ac913d62dc8890894706940c2442b806a24d219ac035085624a419a8923061e00d449a8b2b12561d1427282fb223e23742578d42866b0c3c01a8335094613d44984565895603f227ac035125213d402e803508560a84499892b02ae420402586d515c2229410d85598eca09e2251c931006a24a425184f596a239aa251c929061e00d419a842b1246248401a84a3126a24cc49588f702ae2b84126911e89470c6c18c8035061e017449a89331256128c0ab87450e862c944968ae10a0e19642e08e45047e30cc1e144a389461b5425383791a16226a251c15700ba2b8436a88a51136228c3b289df10aa033469a80530efa1ddc424881d09f2352219ac33508571c043868952806b017401a8936839f27fc2b04035839e1c34376803508560a84495892302ae12a418983150e3622dc45888b513ce1d944148855166214ac5a1815706ca016c16ccfdf018d073e0e78035125643e416c43ff95b61fca16cc42b12460a5401a892b039e103418784f512661d142728ee51cbe213c42c883113ce2d3404a82bb059623dc8128b2684f30a0c5c4421d87fe09e46b341cf806a24ac254892908560a842ac81cf1262087437a8313062a1c6c45b88b113ce1d944148e8316623f7c5e2421d924600d44948559039e24ac254815700ba087409082d906ca1fcc50481a701f63bea10ec1570439073e01a892b0952055c215830f0e8a1d0c84084e50a0e143432c83c3039e1bd453241cf87fe0c3c21587430cba24bc025863d0e8a139401a892b05423b944288a0910b21d944f3884f13fa12a40ab805d1dfa299438f823f04361a742f78b8909461a6c08e88f70b26032c0e7857c8ab324cc01a892b188e13d601a892b08560a842ac408390e6020c843442d808a0b2c7c08f8316050a0e089900a83cb0b2c2e78be4807b24cc0618b2b0e8619c432e83931c9a11cc60e403588560c3c1ab80c303ca00d4386892306260c5401e82831262176c36a42838e161c241e186b70d9e1e5c3ac892909ca141439d9107012a0b0415d82dd03c609b47f4403d9bea237201ac1e50d9e145c215805d06ae030c01a8931085a1b5444d88a113be28243e780fb1d5e057441c881f108a10cc2ed8eb109ee0c4c8838923012a2c8462c82dd007a1c541414433823a0484883442d861e0cd6595892885072fdc7cd8718843f1b6454285a70b4224bc47b892d01fe321a059cb27124500d60f286cf08560c3c1ab80c30ce23d2459587450e86010c203892909ca196488383c30daa025408e83c51136282410f8ae1203204e446e84d3006a2c6405988f705ba2c8466f421f81f6012c11f821b14ce22e448686250b7e224a0f2c51708560c3c4998f49043e1adc35586ed0e1a1c2449183c306260c541e2828318ee23dc29984f50be60792141c6ab0f39087e28b842b054201741418931043e05240a0815306b20cd437886f30dea248c5c48b27085a18140ae8432866b087c1ac8149050624c418789330e8618f419a831312462c9c2169040866b054c0a0842b054201745c4833501f63abc0ae8a6c866b0d6428b842b061e22ac45989fd0f9e0cd447b85330d02180c3a945338b46184219ac2cb1d8a24b42fe85331c221ac42c986e2843f0a0c498830f12662cac494842b0e8a1394150805d0aca1a8434e86f10de61bd449182d906ca1fc43f987f5106228243c98b4d02ba025408e80990eaa425459087eb033e0b2c19a88f7043e38843bf89d885b324c410d825505b220f22b2c28312620c3c499842b0e8618f44218565043620d2421c30f165624a42068f6f05060c5408e8923107a3ef41b2483d9262095459345659262159441ac3650fe628243df86119a8e24b22b2c93104be3ff41658ec5175e22e449688ab13fa290c299cbd905723dd44974283861e24cc3a18f490cb20f0c14181390292159446e4283861e24cc595892908561d0c32e83931e9219641e18671080e1d1406186110dea248c141809516420b2c726428389ca0a0c5a688dd107605c4269803513ce1d942a18365019608fc00785328c2324cc3a18f490cb20f0c3388b2b125210347b788dd02e215962698d16885710ac2b2892106320c6c36a861112551596490842b061e0c44491870d165624a404f8caf220d10ae6d4842b12420c6c18c89230e1a0c3c41e86f30de220d449886f30de224ac0ab84a9198a14ac42c885113ce28240ae8564906b1d143a1866109ca24ac0ab84a91dca20d4428892914123104286871f00920f4463c483d8856248c386830f1256055c2548caf14c910ae21589230e1a210c49086f30de20c3c18c831b1079159637986f10ac920f659589290e8a027c2728b4d0f8a20ec0ae8eb113ce20e441e48438856248c4218920915b044c08e8a5a90870c3c18c831b0e1a2cac3a284e50f8a3abc0ae80fb0e3224a464e883b13ce20e4778883d93260d92215c9230e1a10ac37886f312620c3c3a18f490cb22484421830f06320c6c41e8a6c90870f141e144a384da)))) (q (q (ReplayFast.packedGroup 6 0x2c04743858b13f624a2318c6310e8224a42728e008b17106c2838a4c812f237412f80351ad2025c3bd893104aa162c69589328b1735a43bd893104aa00d41ae8d690ef624c412a84d515de17bc3f987f7156e1f3c63b88f70a661e74688892d0eb2162a3cec4d509fa3d2483c834f0c7a26dc67486828ef7135457785db0c2e0f0c27e877b20f1025e12f88dd05f6248c490879d012e24ca3cec3570f2f030c0f1477b8cc21a344db853e8eeb168c30087591d6e2d3c1048db31bca1dd4017425f84be24d22eecbef0afa17743bd4409803e0ec212fc25f07ff00d4495815707fe0d7a12fc25f08121e5c3cdc9310a2e1e6c3f987f50fee28243c987cf01f605747578839103e31dc47b8ffd0a66351c49685fd0d1236541f9479b806a0d7463b8ffc884310846ef83c28f2f3424204477f8b622db4371442b95ae117c280907508a21ad41598b2a88131da4204803512661004637823f1a5510262158035126624bc4988409150910ae20084118cde00d4499892f0daa2264452889b13fa279c504835f06ba05040a9823f031e0cd420887190bde1a6c2c985bf1e3622e2208c6f501651026452889b13ce2824215433581f61a742a3854d0e36102438c425f866a03c2076c03500ba42d41ae875b04be21343e284f70de603b219ac3570186078c49083351255078e23986e103c61b9219ac411066903c63bf80f10ed300d449986d5114a279c1af81410ed11dfe49984338b7224aa078c8dd1266248401a86d5114a279c1af8153028204e444d8a0901f60d7444c851700ba025c2198923125203c42698dae8ed300d41ae89330daa226c504825f126103c6280870d01e2423478447598b3a2f0a3a9c349057112be37a840d013e0a2c1538e011f8a1f5c3f189df05c612bc172474d84aa18141ae87f10fe627e450487159e5e2042308c03506be0d740a08153031e26ea2f9cd81197117ae31185bf0d21177e2618a048b7300d41654585813e00d436a91071132229444d89f913ce277c155835f06ba08640a0815302ae20fa257c4850236177c27b8d79108910ce41889f9013e327415584f70432222a215c35f06ba050412f40ed882200d445b80ed13ce30aa208c03502ae28341af86a117d103b604f803500ba22ac45b89f913ce0aac1af835d028208643ad884d1b6213da04bc28b006a1b5444c88a5113627e43f089e713be0a9c1528d5306be0d7404b821902a6264c3ad879b1b3e0b9407684110906109a19ac03500ba0cd2210c4d31a590cd60ab84a9141a0d7c35086f30fe21fcc3fc89f9034e215415388491dca026c27c42cb82ae2fd212fc15d01f63ac20c7c44701f6299a041c00f20a100d601a805d126d01fe3a290b1010601fc09a82f910e602fc0028c2881071d1485886c1052a2c8484a82cb031e0be419a8c290b0a020a10fcaf10c5a3c4a0f1c5cf05ad078616e82ba83bf16545374117910e2d3a01ac05d0846030c08b8437081a10ac21080351266077c495847b02ae1b54570889b13be341c46e89330daa228c42a8899043610cc4908bbd061e0d5c3a2874309ca18f4883844912ea1494294809507162e243bc849907d6436410f86b105760b0416e81e303c1087e37e87291ad217bc12a81ef164a15243d641df822e10ac01a89330842248402e8bbd081a0c3c1ab80c31e921d143a184e505aa23740a48a5b012a097c49886710cb2087c1e186b10c4e0aec16082dd03c6077c449425f881a22b40a486d504be229444d90190eca277c10d80cd1542002c6b98768843f196410f83c285ab2ef43a284e50e863d24499835705aa1ac4363892d095e0b7480682bb0dae025487944af8e8618f425789310daa168445087cf0be512be3a18f490cb222041e142d589aa18f45de87291ad2178c68883c3125a189c49886d50b4222843e78b4e806b045c2158421124201745de840d061e1d1427282d51256055c27a85eb11ba12bc01a809514b512be7fe84af1df900d608b842b084610dc210892109ea0c3c02e8bbd006a2d442dc45eb822e10ac210892105aa13d447b892b02ae0c3c02e8bbd0e8a139401a8b510bd6184412d83650fea1e4c5e24611a1622ef44988aed0cb2176c49783c309922d3439488330bde401c59245eb81ee045c21584230842248416a84f511ee24ac0ab830f00ba2ef43a284e5006a2d442f5825b06ca1fcc3fa87f915321e4c42a8e2120c61494294849909360fc417d8729124635a42f78d228bd702541878437126216e657685b88bb7189c26e8aee89eb0b2c2e78f5a85ab045c215842112420c3c02e8bbd0e8a139401a8b51081a10dc68484f511ba052452d803516a211dc08b842b061e1084490803516a201745de8437012a0b5421185b9948a0cd63a28335058113d6498805d177a3d2485884d50e520c0c6b485ef1a22178c12a892d0c6e2bc41ef81e511ee14cc239874d0b6e24bc0078cbd13b5108608b842b061e0c44491809f00ba2ef43a284e5193a20ec3b288911ef108d62f582350cd10cd671c81c9031f00140c786bf091e108212fc15304be2b8208bc1171251087e31384d115dd045e02e842b177a0cd41888313061e2cac495892102ae16e427a89331ae6087c47b88a513ce350c52a81171ad513d6187805d08562ef45958335125616e40ab831112420c4c01a8b5121621d1431e84e50bb6) (ReplayFast.packedGroup 6 0x11220d3c6cf0ed203c20c7c03d0b7224ac0c7803d03c603b403f81a7125e1aac32e874109ca157c36786ad0f0606bc36b8899106239f41c58c14834f03b403f803d03c610340c785970a8e1b5c44c80970692069c49181e58b2e1b5c44d89df114a279c44c89fd0a8e16e42068035179a13741ae825f1e3636ec6f38d571325069e2dc840d00ba1b5426e889b027205044ef8a0901f63cdc0d384491aee083c6708814831f00f4219803d03c601fc07886d5113613740a081390b721ab402e81a708920e2c0c78c15125d063e0f1807f01e2063c0f241a7941203ec27284f71aba212424c81a6831f03b41a48035007a1b5445289e706ba08fc44c889b1412277c4fe84dd028204e43378423018631640c78499066a35740af873f0c223c6c2c98f0c83cb15cc01e807f01e21dec36786ab0ce2101c20841e3826624a2076c03d026603b449489210ef616120d7c593139e4032078cd0f126903b601e86cf0ef603c204bc6ab0e8a1d0c272863d0d6220c44fe843f1a4215f201ec07f087a0ffc01e813300fe1aac01a8517125224cc49886c3125a17f404b892103ca23dc7fe853303421fcc3fb8a090f9e1c6434086f50c7a3e1c4914097806a027c04b835f18560504076403d87fe01fc35586ad06ae030c499803d0cba3c1c2d884730dd2100463782b104da0b5a01ec92f02660e4c49980c3007a24840f28e4c807b01fc49986c3125a04cc49486ab007a145c01a805d097a12bc0d788dd12461394597834b084106be04f840d006a32747008a5b107620cc147828d0fbe277c6ab82ab035e264a099c13308be00d403f81e3126224d4363892d0b421b6445289e706be0d740a482551ad5117e0f1807f087b2d44499435b80922cbc7b44133826610cc1ad413386b6078c03f86ab0a02422c7848745087a19840998095009224d449786c7125a165c36b88a50eca224446e89b709aa28121adc66f03c601fc49986c108c626520f1c1e30d9e1da40f186cf0ef603c4219850100fe0d6c21e41e387fe13d4389807f0d5e1aac211850112662cac22f8c0b02661d0411d804903c6275227ac4f507fd162e357844d1d0e114a27ac07f0d56108c2808f091656198421e813312660124361845f080e15042e4806700c20edc7b68892887b1abc2c5442b94161c7a107c0350a8e165c26e86d50282054c44c88a5113627f44f38a0906ba3c6c107435b80fe1aac59583491e1219842808ddf06b602ea210c9b70bbe10821adc77b09ba1b5409c889b140a282424c8add145d078e3578c6c812f1fc43f989f914120a9c35087be80ff1dd404b8149006a01fc0f186430d0610f421584f5125624a47fe840d06b510ae01a897b085625fa341c07f12561dd42e4807f03c6190c1ff80971d9601740a48035125223dc49a840d177a1a0c1adc35b1a1a1fca341c23f049a243431487290d261a6c32c83dd080a0f0c6298c848c871dd404b864308c612ac0a4879d0fe61fe44ef8d0708163892321c07f1255078e03f8097029200d40f1892b06be1fd43c9892908ef392c490442b9e8e278450a41e38eea0d5c061868a813b3ba4725407f8eea11dc0f18775012e052401a805d0846030c2158437081a1edc3f1881f131a1e6c5de807f124624c447b825b06b61fc43f987f50fee277c55b87930f9e31645508d77090e22440668d951c4224b424c8377013a0264007847315de16dc2f783eb1b66190c341479b926a1edc0f1879b0ee9207e6a387748fd71e444ef8444885724a43ba81e30f6e1f8c02e84730dca1b8404b8149006a10ac280839b0a72126421e8935177a2cac1598c0b0816109c4178ffd13d11f8e0f18c770ee91ede684877483c7030c1ab81e30ee910f625b835f087a1edc3f947c5876e2d541d747ad880a2ec23cec149006a0d7a3c1cc530ce11dee0a484dc8eeb025c0a484dd126518c630b88888b17117422644dd806a2fd225ec40d013e28b221ecbf906bd01fe1a4807e84bf1bf437f84bc812f237402e825f177a00d404b892b02ae162c21e835f0fe21fcc3fa87f9156e294c42a8a3d11d61dd424c84dd0992229c29283c309ca174c3a087450c7a198c1a48d69125e248c12a8631125213d476788f703d606a43c14775812e24ac2c5843d006a055c1af87f514a623ac3fc8855147a1fdc3e78bd10f261fcc55b8a990542237402e825f177a2bbc17d8d690bde248c12a8631125213d420688f71c421dec49685a316b21dd23bdc2550bde055c1af87f70f9e1fcc54c87f1106234442e1847d1eb61dec4978551056218f474083f11a451dfe0f5878285631d0c1588cd68ef7167453784ed1d6518c6318875999b624b2318c23705d623dc3ac8dc0887b162c04b892b02ae237402e825f177a00d449885db0ef635ac17d8923087a13241e186591bbe1d0c1a88630887b24c476588f7006a09341ad87f50f2638843f98ab715321fc4418805d177a2bbc2f78b251a3e0814497882b03da07ac576865d0efe24a462987410716103402584e51c3a10f23bdcbf51265162e04b892b02ae237412f803517ea24cc2c5892102ae0d5c06182fb1ad2248c12a8beb12521a2e23182371719162e12f88dd1262176c04b892b00ba2ef417d89230b1613241e186591bbe1d0c09b86319056143a2c5c921051601744988157177a00d40618aef0c2e0f0c318865d0d16)) (q (ReplayFast.packedGroup 6 0x1eec45547958e3637ac38c42238f86279c1ae81d303b2044c11190c28f272adc50481fe813310fc21d809913311e0e41386d48ef71bec0f787a687cb0f941c440af883a02bc227477589623b023b4c5c915f91d9e7fc911911791d3617889228e2b42d482286a906361082354ceaf094a41145368eb118cd199638486648d17095436c8c190d110f4e306820907a615a2341c64703521602338c25d03ad194e37d87d28c87287c21a45cb8a8e06ac2e542338e8608cc2f646118516354c82145df881a392c68687908b971aa43ef82a88b8b018c02284051f1516e64298a4a8b0b1fac725456b89d6103464e8eeb1065159e0a58f408a673664810451984ba092453644f58de217dc38b44e79006208226ec4050d3112f618b8472895f001404644738dde2264452889b14ae279c5048c210e660d745a986751c0911a60c9903688bf13ac22144598226430a08dc32b05ca046c39a44538d021a243238982886718fc6c54421894a0d741af813d1d61104e0a8836488232cf408243ff8572309c629439785da08cc0fb40eb81d6074a184c05303a90c0e1de83c10c6d0be62d18fe685af116473c42b1877a0f0431c42ab887e10ec0528ce2851b094475b42618e621cdc10d8e7684bf12c4543423782ae12c46c08efd04361b5444d88a314122154252871f0e36287429583cb0de2048402d8a6c841f1694369889b141222944f386ef121e12945da89c4841b182c4e841ff8c162e5a0f2c3111b91078e5e4856883bf15ac35f41a38dea1b4c44c88a52092226a0a9c6f51132229444d87e113ce2824171810f06ba054c38c418f8dea1b4c4e28899114a1f844f382e3021e0d740a9c21703fe26ea0a0c1871c9d00460bb8abf002104ce7f08652824f0954498407f926a01fc4904089863635f203fc07f011201e409386d5114a279c0f1892a81130224093c127122d022603c86d502820c44099870d0111050645289e7142a24aa099c0790cde0c3c3a284e50266055c495413386361b5445289e701da228c42a8ae104a61d74495412780f21b5445188551136282445289e7142a3bf4187831104c224444ba870d195d0226044894a80ff01fc49a4097914a1d94716407f831e01e404b890d0a2e1cac03f8921026605040a98127125104ce09986d480ff248428b872b034605240a0815300fe049e04f86d51132229444d883113ce2824076812680ff01fc47341a38a2e1cac494809f0daa2b8444c88a51136094c121883113ce28241af831b024d04ce44c88a5113620c44f38a0901da0d941af825504a60c6c4bb809f024f1df43ad8849024e1c6c38c8db5082611fc21f41278d3e1bcc27b843e81db0c64121835c812f079448680c3012e03b409c81490562126426788ed0e3d03b61ab8501126209543028a690e32126437682b102662cac3a0823b136d025e0618127099e03b404b412788aa140420a844d0562049c746413388aa140420a844d056214e4093820e81db22dc4f388dd02922f341b283111e99025e45b89e711ba05241b2835f04aa0c3c0d189508113055c57086d504a6229444d89e71412098450a407991ee025c4998079031e0be449190650606237412f892112520a2c188881113f21fc45e6407991ee24cc0c79065031e025c49a807901120c3c499809703fa00d41a5834d1242012402582371252027c106892b01da04cc17b85c511ba24b40a485fd03bd083604f81571746031c3c787910f2a27e44188a1114121f3c40889a713520aac350828d09ce08644dd87571de21ed438b81b10a3215d42bc867e80f3063c04b807901130c240448f7680f3025c06182f7011a1c34106829d00f108de362823685ab0a6464a42b188aa328203fc5cd0802119c267807e851f2e0c6d6420f80d205f204bc8f7012e24cc0c7846d041d097e22c820f8b9e2c020f2c5011926377c5094097812e361a0efc35f0fe21fcc4fc8a091a8a1c6204bc8f7012e24cc832818e835f0f2440b40979242025c49982fb12460a2c188835711ee06bc495815703be24a404f876683bf1b0411b41af8d821e5a0d3c7010441025e490890d034e24cc49a815703be0d7c3f887f313f228240c78097035e24b4494860b0e2906be22c87f314121b1455b892d0c161c7c38c84990d3a06bc73c4097812e3b24494874d1261025e362815706be1fcc504845920de126438f860511ee025c49841df831e23dc107825f11ee1b1418d80c308b2105404b81e31262079461d87f704aa12743e78e8f072224bc0ef892c841f1714107825f9252027c18889230e1a0c3c76481e3126207943f887f30fee181412a883114121f3c38c869f087e139428c887c841f1b1422c86e083cb078c4988fb70fe5078e6a18930835f0ddc2b341a7806a0d5c0618933034e23ec47f82d71ca5069e49587d1031f00d449341338d8a403a076c9271e9e24ac4988469012f172c370407f968e329a02ec6d71406204201ec44d072e114a01ac05d126e00f42dc892b00fe04cc01e80ed03c6063c0d381af126213740a488dd027200d46c788f7126a1b3c356805d0186025c49781bd21360b5426a873f215a314a04bc03d03c601fc076818f034e165c36b88990a8e06bc206809703ca0d2449141af8b72017410786d509ba226c0a08a0901f63cdc36a889b13be10346bb881510722024422838f09ee) (q (ReplayFast.packedGroup 6 0x1245b4885d8cbe1a622eec47502f2150a000c0010bb919360a5864c89b317f442e410989b20422554c327180d147e377851e82371bec08d407f839a01fa538c1131a990a3e1de828e861b119c18646838b3a1a0a216c34f085928662e68a709257119450c45eb87f217aa28bc46716d50046022801088f7145c23d417f8a2e05fa270c51709c1137e28b84de8a23145c288450f8a2e143a289c5170a2515062a0892a8a7714ec495453f8a7e24aa29ec53d125514e629c892a8a87150c495417782ee24aa0bdc17b1255058e0b1892a82cf059c495416982d224aa27dc4fb1255130e261892a8983130449544bf897e24aa22ac45512551186230892a88bb1174495447588ea24aa203c407125514de29b892a8807100c4954401880224aa298c531125514be297892a8a07140c49545058a0a24aa27fc4ff125513f627e892a8a03140449543fd87fa24aa265c4cb1255134e269892a89a3134449543f787ee24aa267c4cf125505b60b6892a82e305c449544d589aa24aa296c52d125511ae235892a899b1334495417382e624aa233c46712552a5632b8b7e90e7096c4394a938c362cda463c6c7118d0bae1c8858c817b370423182eb0d5a1abc05e4a758df640c2538c27d1459236e36a8c31114a226c24e84ad13ce282486a8a66913f0c9c44f45ab8aa216ac7e4898684e30e2c2c640bd8722236c00280bc84cb09c4132804894d708e40e54a61853240aa52dcdab03ae00543ab4a5583920ae2273c3c706fa139c1f949c98d3a2722528c63d0b2121762d0885c91c33dac4708b6911f1292e1158cf6947b16ec485479f8daa226c50488990fc227e4377828b064e37c45a08b5301f6111c3cf491b8b76008448d4a3b859200844b34a2f8d8611e454a4753852a1d4a13dc1bd0586309c62b827a945b0b3c60d499b8b5215444cd4a298cba1d0a50fc5510d7d286e0e6807894330e440574a138cba1d02508c2551431222e22b888a918f18b44634a0f882a0e44747430d8d9227941864a0d847e0dd24a5c7030aae195c2f6446988d2252a503cabf01bd281671e82970d7d27fe18a813d06bd27ee0de82be8ee71bec544402f802e00bc3b9876a93ef2c1c3a249f384a2074a421c2cf108527c6164898e93d30e0c2e18f1093c3027c5a049dd85a23b0a3b0c1ab17361f6c3b08fc693b73c9436a456789d6159a31ac1fd0c69275e20a86be93ab12a462449cf871a36124dec4ef1ac614924dbc457089526d61288680881317342028408817b02f422749a989ca1ce24d3c66106821d1a3f5c6a10d4e2f7a2b9c5730fd5267e2b98cee8b8b15cc2e242358ae608d2497ccc1125d266e83b892e933315cc68a458b8ae6162a318c631125d087e10f892e913f227c4974995992e24ba4c8cf97125d263e5ec892e931b400c4974987931e24ba4bfca6b125d25ae528892e84f709ec4974895912a24ba4b3c9b5125d254e57b892e929733ec4974941a15224ba48ecbf1125d246e672892e857b0af44974919a13624ba48bcb29125d09ae135892e92273f6449741f383e624ba488cb33125d242e62d892e92073c84497439d873a24ba47fc5731d0d23e65b3892e91eb327c49748ef9e1e24ba476caed125d23a678a892e91c33c1c49748df985a24ba45dc8bb125d236e703892e91b32df449748cf9bf624ba463cd2f125d22e66ec892e915b375c49748a798de24ba449cc23125d22465ce892e91172b8c49741c5838a24ba0ddc1bb125d161e2c3892e836f06dc49741c3838624ba1c8c391125d197e32f892e8ccf199c49746638cc624ba32bc657125d160e2c1892e837b06f449745ab8b5624ba2dac5b5125d16be2d7892e8b7716ec49745ad8b5a24ba2d9c5b3125d07262b981c88cd315cc33441cb8ae6072a2c8c591125d163e2c7892e8b1b163449745898b1224ba444c573133d197632e892e8abb15cc2ae45578aae24ba2a8c551125d0e4e2b983928cdb15cc33645d18ae617422d4c5a9125d16c62d8892e85af0b5c2db488186721c343a1487d85a227da3c6c6150d211596250856486130c2479641b1871e1e340d848738b421a1a42cc59b13891f063e087be81df03bc32a4851875a0ddc548422393ce088c1b2484f8dea4102426cbd5087d210e01080b5104e2b2c55f483f8c362dc241ec3f104ba1a22216c047085920d62548adc81af2afc06b8aca827f12ac09f482b9d5a0984340482788ca313a410c25b1df9207e16987688ffb2c1c85c47eb880a01142e686991eae1eb23f3c1ef04091c5644d8a09114a279c38a47e38b7e2cda3e9c6f3093a1c5a3e8c60513411eee1288d7a8f6f0cb459f47a78df629c209dc09b0276031a3cec04300c63ee2326c4ab0daa2264452889b1146295c3b289df10aa03340638a9b1a6a2d8429285d900aa026c00583c706fe1ffc3fe877716be13e4196864c8f3712dc485413f827e14922ecc4ab0f9116e641485b88a3f182c4e244838c163b3211bc3770ad1086611b8b3c83a316940c1c79313ad043e1958e1e81f3021c72440718dea0c441458899114a226c4fc87e113ce060c50482a705ca043c1af89c50e3601c424180f90bb1060e188828b13ce1f7c3f3905506be0a94171810f0432015c0e88f1d0305009e01a8026835f1b4c45087cf113628243028eaf138a1c7c34486f30a3e06ba3cbc6ef18d6) (ReplayFast.packedGroup 6 0xd546818b5d12a1076e48f8337067e315c18781db155e246c49b89230df62a242b98930923f06e455f82c903b60dd2174c2e9123e249a4b6c33d1da5247e0438abd157e0b242378f1f000e2aec53942e99236164c42185cd0b8e0e4c174846f010e25b41d783eb188e001c557891b032231341878337159a313c3b989310c02247c4a6c64518451dce4c589850ee62532627ccab13162614149894c989b0b245d74a078592281a623c2c9067e3eba4b6c5c70b260ddc557891b0da2226c55b8ad312590ba62e685c712da25a4557891b153e226c55b8cab1ece18041744aaf955e24ca503cacb140d2abe48d82c90042210c2e78eab145e11e41c98aae83bb0b240ee801b18ae0afa2e0c9310b8224b2621c02108ea037a620c6d11916340a61dc2c906ea3c7c55d4c3389ca3e4a616c97712fa34044a44c2b89621c7a613c4890a1d25be540896e98471b4444c8a570e66272437d8f22983705dc0b38048982b00d42118bbd13d2000a605c4030091301e0bb84030a812ff6201854297f32cbc5b54b4984a6090c3ab41b79c7a06dc1754a6b88ce2416200854291cb0c74239465188021a4222fc8991062117a01dc651126a00ec18e8925064e248c37cc6f90da921ee17988dc8df3226c50482f318062372353cccb1249016602c85248ca300ec193831d07dd16be88f89228af316bc2d4890485471a9c151843e844327a411043ef92460bd449243d594e629aa01dc03b11c908960f781eb14d900ee27589f91062295c591873716921a7c152843b044a15e415584eb14ae2c8c4fc88310e6e2d2415282250d3e10ec2bc819f0c7a0e2c2c785930075016602c8520807700ec27586d91132228c450883114ae21543e78b230e6e25d434f86f90dee10ec1f7838f0a42201c404883910f60f54344865097eb05e41ba497589d625d25f8c2591c1d2ca60638b2901912fbe3128894939f027c04d875717c620244e749c78b3a151c30089c721c92fae27a8db30e2e1a742b0895d06f22762338c0150ce12fa6200816d08ea150a5f3c60b0e3d2f964e989d097bf173420083b68023209c05a801115812f661888bf49797277c55b8e02928b20e44a24bc98d9213343944bc78c8a27f473981c120f616025e2c1d3033e2bea15ec2bd178702b45594bb983fa0c125dac6d3114a279c0d7835c9763191469e867f09ca0fac29c4b5f82e201225a3c4ad093a11c259ac24d01d7167c0d580eb1e052a6627e8a1292a7197446f85a91bda254a2c8c5450b21297e68c852a8a0705a4281854093df17345a34665845a19923fbc5cd04fa31923a5c4d10e510a4e59a8a5f1a0107b62e78a5d0dd103a62d182550c02055c77e89ef0fe21fcc3fb801500261f8454c8ab70f9e08141e98569169e07b40f781eb0e960df431e82930ffe42c45af8777061e1bfc07482e4900b386c12885a10c021b4c17c84e7114a226c44387c3156e1a2434081d91bca34e42b483ed001619541be880510fd200612885a10c02139c36982f91132229444d8887117e1edc3e18ab70d1207642b1856907da0fc4005869d06fa20047b240e581ca039c4ec4ba38dea2712273c5a10da60be4452889b110e1f0c55b860104a207642b486891e16002c2734ba1862e00325cec3151c7d2e5e14583110ec12e3612d81a10bfa168c7284b8b99221a5a5c2c16902f601225c1cc8b0e6126fe2fe8fed11621c5c34e8a9f137e3dea5c0c715153d0426084822096ff182c4e64b7d88020ed25bdc4070a8117161da85c5004516c62d8840115ae15042a1848906de31925b8c2bf052e07220c7c28b0da60c4444c88a500e227e44f38b9b20aa0d7c02b818e96db270c6024adb8b9a2b6a5b5c5010e892d9e136869896cb1bbc5444b6189822c2e26883c2936713041e1470f8aa2195c30a870f0bda07cc59589b288a311d405a8891072211440e28b0a96b302d4162817901be291400e8c57177507d60fa85ec95af05ec0b48ad69613105c25f8856936f10541c889b70b662c225aac80b10911e3632b878c95eb105457a41af86ca044c302889b114228243e78681035e089c3544b5189962cfe25f83c2967b00241e68030966f06a47674b2980a235824f4c7050e060f0c08487210d6627a251fc723124904260cc8925177a0424391c027124d06660cc89328e0f0dc401241998e061c1459481cd05fe0f0c3918109177a1c1c37686b70d661b1c3898923121a231c61a859f1262094451f8921033200941b583711bba3cb20ccc199166e2a220ccc18703312cde187832712420b1415c4b3387fa150a594cb2911ed2cae002819896532c5c39086b30d8e0e0c7d84b1b98ae1ea2454cbdb179d084602388a882131c0c3828b8316522cac36387030e0a084400283c309ae2e1423783a902120232108c7050e062e0c58d86c7162e135c5c283a907d208440cc4b2b8e0a1c0c6694b1b8b8e1c0c3828b8316352ca63828b1b8e061acc6698f108923100c1d7448f891e1242423c847108a202441c838d08652276254889c9633100c0bd8540962311742254b0d872211741d64b0b88ca140c02490a508060ed2584c40108ce13ec1c888ef05ce0eb2581cb6918c92c06244848f08692bfe1fe84cb0a712bf62038b0695ef16b42a88b3695eb0e444db4aed8a7a01a429c4aeb8a02377a571c4010a712b6e200869a95af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284655d8a2c86fb11742808b6b16322c1a0a1c143065e0df2070c28b064e1bec17280e10f4d1f2625887c88547385c4fc883105460aa24e0c9c118d5281e265843493e32e1429e85430a0a302a4f6c6f3093a30ba4d4cb2d153d269e09e8a6c93472bfc59f8538931b1c5461b498588ce2c224b3cc07165d0df604d8d2909de048a176c37d001603320d1c6590bda0bb43a1418f8dea0c44145818f138a180c0d14787806a204c6f487870ead253601a8002923f12c4617429b8aaa0a6c35f491b8ac237842a386548de31bc43798814923322644fc81e500e12226272853a9107167c519456d93d215b2421cabf214a209a051c40d08ea011450b80a2905f18f44d4853e83b706f42dd81da905b0a5c848480d852a0cfc1778e4302621d123f2c9a7170a14fa3e2c4cb14d51f062a987e28ee7067c65181bc8387070c71e85b305d51cf627284eb099a119c571472d8c9e06a418f8f730e5a1cda0dbc5bb036d15be18b89f48adb1b1c50f445f85a230220f6c2d103d90ffe0d585fd0b461bbc81f8f5513fa21a424c8883117e2ec21d4c33f0e8a1d1c35b87090cd208e415c439d898a2dda1b0c40d06ab13ac45d4305867e2b443a3870b0a1d0ba61db845707250b265c28374856f04b424b42b5816e001a132c6f50a69085e71e800683b70b0c19e8c57157630920dac2731d79035e2e680d6832f1bd470841778782143a0b5c4fd02c3130429f40a3809242940bb849101be0e2c33d4069859201a40da80a302d605842b6416b80d211d2051c069036a05dc00d8043014605ac0088437032e24c451d826d080e0e4c03683e50811065e4868011086e01a4051892d036a065c16481ed126616843008437153e226c4508ab70f9e15845a785450a8e18f40de8918836b028c061816b0006076c49b419780360ddc23a84030f8905ae0348011086e00840b580cf032e06d4201839308d60ebc2188542836b065c01082c9010e001c0b580b1032224340da808b00d211ac051892d002210dc1ce89671c7a246449989310c7a16843008b4f110a2adc20185bb046e0eda0cbc2c9010e001c0b580b10322022c02480d11f4a0c120b5c021010e001c045806908d60344164856d01be059c0248191056d038e6bb8d6501b320e477740a38146064c00380870e45035e010847516f9028e03482c9126e028c0da8007053202b485381771885028e1648a61156501a603480ad15660044071893300d202c404a82c9125a035c49b80a30092006c0b580d9037a259c0f38931131a2a7c1c5845e82d7004406b893709d6038c4998069012a164c36888991062295c21f8d1b0d3e248c7068735052a0c3c0b540a38022035c49b84eb125a038c49980690162025405185930da222644188a57087e346c34f89231c1a0a541a2816b93e2191485e40a3804206e4008843705922d140f3823f04da09941168931121a028c48c86bb13e1035e03480ad0592035c0b5892d01c624cc03480b101b206f451d81611262243454f85a10c02226c4508ab70f9e158c5a785450c7a2bea06cc01101b201a405684370726006c164846f076a001c0da906882d7038c49980d900d202b416485930b9a24c4045800711ba2ebc0c88151061e28444864161815a3dda071c16101b32c7c03480ad01c60ad406c800681c701a405682c91f5d03660618069124e00444998bc3000624dc496809505920a5c5d78191061e243406c83ff1261036654f85a10c02095444c88a1142220c43e78cb51699035e6298fae80d301a41648ac714860aea06acf9111b901a673881bd036a0c3c00882c9039a01a45908c531246012c174815102d6249c20684ab01aa1a9434e854f0a9a035c2128825105e20a43f089e70f4a214c06c82e306c2268c29580e3042e33144f689ba81af1a745a189350a8e24b42a280f106ee065c48684ab02a210dc1c980d7078e14ac5f98fb110a624cc59281df94a62a1206bc54d02a2035c3fc87e506c2036412180e701c629b206bc4ab081a20b206ac2c91ce206d40348c5305d205ac49384ab0022054400d81bd086e0e4c0cf80d7126611e451780d481af0044493840d18a6006c1a8843707260c3c0ef80d7114a226c45189e713be21541b084250a560ddc1f58409076224c42c98f6081af1b4c54285930b2e24c44968409080a09b406b41df90ce27f44ef8899084a2a141bb840912610366352869d05c901a60b58026802324a42328010804f249c0138936802324a41648a45173e06f42b780b5158201a406c83a900ce04e41aa8ad5000e107463487c10ee600442c9873d0e7e077c34c88888f832c7c4994773861e27d22b7c929016a20322b6c01b02ee037a1d4d12312510d56068892483bf171c1db856f03bd0ba684f88dc833707f40cd41dd8b2a151c2fe86f50f8215820edca45214d035e2b6869a81a3035c06881dc81af210c06b8a07015a001c0ed82c912da2aec0f385cd0326064455782e90752035c50380ad012a164c211891b01222ebc179830f067e2b343b983550da2253444c8977106240f22b9c4070a850ea606b8a07015a0ba4211809102f230ec62b810b17f9035e0ed82c90ae6001c056896d1596012406b8abb03ce171c1d48c45033515ce0ed8a19032606440ed82c912da2aec0f38593155e246c23a8baf061e0cfc19b8773159a1b4444c8a57185a) (ReplayFast.packedGroup 6 0xb344908b1f11ee1b0c49686af0d561b3c0828937038e1d043a28fd30c7a2cbc00e81cf080a19741da83b7181e0e4c01e88e310dd073e36780bd124a041449b86ab038e1d0431e8f4f006a232437482cd12423f4c21e8b1f11ee1b0c4968b8d1261071e05e89250d9e10f40648f4f095200d446486e9059a2c7c47b86c3125a1b0435586b10d5a041449b81cf038e0074105830f0e7e087449885fd0e3e282c0d0421d8086101485783b70d320f8c6488638841724843a1863d04160bbc2498271078617f43058931043a2432105c63d124209c42f785fd0c1624c44868405041509c647b871f115622cc4fe87cf181e28a44988ffd0b461a020e3c4e50952248447b8b2f00921d0c28681310a1618f449482ef0786071c1be871f115620c44fe8e7d181e09c21bec5ef0bfa182c498890d07f2082e105869a839f1aac35886cf017a24940828937039e2cbc024874302623dfa0e7c3c101921b0c49686cf087a02f44928105126e010c28781cf0bde17f44988659215d073e05e89251e9e00d4464801d0dd20b344908b1f11ee1b0c496837d126210144778599039d0df605e89251e9e00d4464801d01921ba41668921163e23dc361892d0d9e10f42d1825b039e0fac43041cf876a0edc1c5839106ee33742a381ce819302f44928f4f006a232437482cd12422c7c47b86c3125a1b3c21e86c50d56041449b837d12623ff42fe8b9912460ecc60d844f0a0214148528049080603242a1444f92ce1d121d9c5a306961d0c31e866707132194607437d8d561b3c05e8925020a24dc200837d0cc21a64116c22d0e850df620080bd124a3d3c01a88c90d8a1b0c3678105126e306c2a085430a02141485280c987c216da05ec37d0b921b8435580bd019224dc7b5849113e2141427e908f009103262008bff125a17247e58eb9058e248422f88f7103e1cac06485c50716337443789fd0fbe2f3c49182f110b6382448640c98b623ae205ec37d17fe24b42e486e11e9e1abc3558fcb1d720b1c490845f11ee207c464866f09520db449480bd071224dc37780c9012a026c2c5844f09ca0e2c66e886710da21a45048855117e13d443a805980b23f9457c40c98dde0ecc196832f09e614cc3c880c88a6712a464744f38dde12a43eb87dd14122e9442a84f510ea3f8c57c43b38dde12a481087d70fb61f6450487cd117e13d443a8cdd1c5230821c4cf6b0ffa0a04202869b0d3217bc667436d813e10342b58585126e23747b582f312461bd414585cb14520db447c437d86fa2ffc49640c983560aa4810832d065e3b84064437d86fa0b4447b893107660e2449084f3126a0bfc70d890c89e724c41be82d111ee0ecc1c489211c3624342fe85470b3a0b4c46484f31e9e249c2998ab70ac20ddc3a68a090dea0a2c3d7840b0c8514ce2a3859d03561f5c43387bd202640fc4d5867119a214cc49b44f392620df416888f707660e244908e1b0a8e16740d582d31192373c7aa84f3126e1f5c43387bd202626ac3388cd10a6714cc4e7870d0c22248a299c5470b3a06ac3eb88670f7a303c4d5867119a218f44e7853289e716742fe8547156e15841bc8db31baa28244ef8b310ea21bc438e43b386fa0b4447b82d311920e2449089311b823f2c1d989370dc202f453d86ab1e9e24a44968903013e168c22189f1093212442728505193a012441d883300961f7c4ef8dd5088a2cc446e86112075124658c89f6888717f42d1840d07fe1f5c4198cb10d4237f21ffc4a913be2adc5048b310fa62faa1d9cdc11f960ecc53d892c87670df416988c9071224846e083ff013e24c416888f70b460d5c37785fd07661b843568f4f0a6a23740b9844309ca13cc29e854109320fac38b88ab116e22cc41887b70eca1f3c61e84950d12015c6714443881a1bbc2fe8535013e327445d8a390f1e22fc39a8fe5065e2ca21d9c6ef013e0ecc275832d065e3b7c6718443106620dc51c8a090f9e22fc38b87d3095a20aa1ffc2d105a602f4494438191920e0464e892686fb0e2449086e91b820df449486e50dd2170c49685cf11ee164c49886cf0d5610f47a785fd07fe103449b849112460ce466787428923151c37a828b0f5e1f5c4338e1486fb1ba46e085c3125a151c1c489210b9e23dc0d5859312621b3c67886ab087a3d3c2fe83ff126e0df4254849112461bd41458717115622c44fe8a2710be36cc7fa8e368923333c44043ff835640241ff438992620b1c75189351612164c6e085cf0b8623dc49685fd1c621ac435586af1e9e0e2424889370dde3144644890d11560bf438b84b711b912462a389310bfa0b1c19f8ad116d61d145dd82d5046a12a427285071192203438f8923116a1bd442a89eb143a37321c4c9311612173c1638ea30b8624b471886c50d561ac41c98ceb126e0cfc5688dbf0e8a0ae411c8135009207243348005077e0f0405f83890a1e42942484b09858e1ba256ac2d11eb508c661481f704622bea566c6011f3d2b1e2a3837919f90fbe1f78934957b2c5c5e44ab98bf2183441c44e989d239ba559c227157122a62cf88a885cb1bec172811f01c92abe0b18b5e900320044024a6184ae2d5a51dcc8b1c1928ce4e588f6945f181c33f496592ca00ec49d4a2d9242287e01d8928913f1bec44f4a179a6a27620e0c59b14ae27e43228a890d4207041538cc30e6d)) (q (ReplayFast.packedGroup 6 0x147412484ed0929084e145809f055232c40cf88330b1a2adc2a28f7a83bb027c6e0840d02de037449885fd03ba0b4447b85a308860ffc76f870d0fae20cc4918d53175a338c4d641dd8952027c0b786e30d5a1aac2c6819f03ba13943a2830f06722dd449141dd895232747ca883282ef05bc0618f7c8103118c494846d124e05bc06180dd11fe02044ee85cf05a224b456a86e30a8e24d435581dd124210b419f83a915a2382c334813502ed07760b7840d0b0a23741798923106a1bd414587b0810324a4493840d02de030c06e88f703ba18f40408921013e06ac2ef88dd20760374498828b05521f5c3ed87cd1ea224b436185c304262c4a040c2c7067e0ea439d821d0a1e0f043348e3915920ae404080be843b0cfc023813516e236fa0eec8f71252249c206816f01ba2204491821d125a07740b780dd1262027c14585cb1c361bd47d5421d82de220449188f7081a030c36185c31f92248404f81ab05160aa43eb87dd10320e0410984e520f224d2109ca0913be12a437a87af084a1c5c2a28e7a841727742d541dd92420b1c56883051d8e0ea20b7c925006a249c2368030826334445e440dd8062037475f892d026224940ee85470d9e11b423187690b9233cc52e8927125223247ad86ab087a10347b5820b1eb2101434d869902de1d14187833f0672248449186f505163f120b7c5ef008624a439f850f06ea0ac40b782f111ba0994491420b8d9e0374679843d0d563afc2e48131124a0774496827705022da413e890d160e23dc30587450e8604d431e8e0b140224820eec92f0d562382098c0dd08da1da40e740dd8262037446441318262249401a846d124d073e49381c7806a2322098c6dd10fa23dc52e8131038e1d62098c46d05a6232416389211252027c36e887d11ee29740e3892d02621b7c49384a90b0a237417989230516073c0d582a91dce1f5a0e7c8df0cba266c1cc8a4b0d31071e16988c902620b1c490846d08c6249c494840d013e0db4376870d0e121c2c49183c305160fe42e5836f114d065e13b890c826304c452e8030826324d4018846d08c6249c4948035124a0b1c49085df199503a626b8c1081cf1aac3a2834b165e306c5bd40bd85e2243203cc91b0d0100f6258907c806300c401e86ea806301e436780bd124a041449b803d163a24c409888f717fe16f449688c9006a249c018893501ce1ad438687090e16248c17383c31722281a073c0bd0d9e24940828937007a2c7449881311ffa01e45ff892d006224d407385fd0b7a232447b859d0e8618f4340888d110a279c55b8df91c12237448682f7032e248a073c9250d9e041449b830f0692248c37a81cf06b900c605e89250d9e041401e80790b7a232401a892717fe24b43728937026223dc58e89310b3a3ff45de81c70ba600c43a087450c7a17a42f1830f055e314c6cd8aef1792012c20a849902ae2084494902f0fe20fb44fe8f51166e230a018c1c70ba602f449286cf020a00f403c85bd119200d45ff892d126e04c447b8b1d1262167427281dd061e0d3c62983490096248c0188aef0c3e24344f180e9155e2ff2018c4e50d9e02f44928105006a249c49b803d02622c747fe893111ee126426684db02ae03a446e835d0fe61fd43fc87a117a221546bd852707da03f408080e70ee200c20eec1c70d9e02f44928105177a00f403c85bd119200d44938937026223dc58e89312162178c5778bc90932055c41087f910aa14920e3c6cf017a24940828bbd007a01e42de88c9006a249c49b8b1d0262071c33480471c7208ec3a281dd05ce0f0c26b8aef1cf20f7c28785b7181a150a0eec507148a344c16041c78d9e02f44928105177a00f403c85bd119200d44938bff125a1b843728937163a24c409888f721623e24609874118a60d441598923038e07741e184fd146e03a42ae8d69095d077657884d707f60b5a0e3c3ab074e01841cf8b0114c60f0c28784d70a8501e605e89250d9e041449b803d026223dc58e8931124201e45cb892280f31b3c05e8925020a24dc01e8b1d126201e449a8bff125a04c449088f71ffa3a545fd4079817a24943678105126e00f4098866f1ffa00f403c8bb71259032625880c882631b3c2e78a1b135e1b9a03cc0bd124a00f43678105126e04c43738ed911ee01e44d741318bfa24842e78bfb11ed00f636780bd124a041449b86ab0d8610f4496803d0b261b6c6e085cf0b9223dc7fe89310bfa04c449181c712420e2431e8743061e1d840d086a1039f084c3f941c78ea63e240cf863d10ca3d42098c03d0db61b3c05e8925020a1ac4355843d0d8624b47a78035119237042e485cf11ee3ff4098801d126217f42c989370dea07745cb87bf1c222b141bb8921116e18f41f589e70e8616dc187902d104d04c64988105126e071c024813112462e5c579892082632cbc3a28743026208d417741c78bfa041449b8e39038e24845cb81ce838f314c15c40c982a229a201ec0bd124a3d3c01a88c90d8624b4367843d0d56041449b86e9163e0b3447b8921019212a401e8045008e38e40e389311ffa17f45cc81cf8766248a0e3c6ab11260d6c7328922807b02f449286cf087a03247a784a9006a232437482cd12422c7c47b86ab020a24dc01e89230622399441a88b713ce06841ae8931047e23e201ec0bd124a3d3c01a88c90dd2) (q (ReplayFast.packedGroup 6 0x24321dcc5010e8d045e17c811687671e1c15343ab820a1b5418f889b141222944f386ef11b61e5453c8364863f226452b86ef1ee60c7c23943a988ce215a1d3c6ef138a04121cfc47f102d0e6624c88ae87131894486438194121dd4546404d82962e943b18855019a040407e85250a56013459e83cd090a1dc21bec59f16da24d21b6c59713e90d6e389872b125a03c41ad8e4481cf1004073435b8992176c1e1435180d22482197cb830da10c360c7859b00e102162ce864507e20fb441889fd14ae13a418680850e6e1cc40d4869d0d3e1bdc73b857b1072044471a430d8b3a19141f883ed09d613bc713854d19aa38a4341412394ae27e4277832f1bd234a45388122860b132c1e142f7880211d456b82d709121502179c457141d0bc6082892485af10042ee42d380f602320cac19512190b361f383c2840700c4499402f806a234a004c203040a00241ec802e858f06ac2d18cd10ce217f46d98be30492191c34042b19f823eea157ca4503b6263a0e5ca7303950a26302868084ef14142a04265909e24d210eccc50cfd07d62a685e0822b1d3448640dd91ba03746e6411189da28c2076c03112661b5444d8a091dfe30bc38c84990bde183c536804b01da249c25b8be911b903b623585430a7a021c1fe850509fa001c1e180490ab626e432c81f480ff00c449989d300fd029609c888880ff00c449986d5006224cc4928eff014a0abc21b807f0e2622944f380ed022231ac38f821d126e17bc30586050c1e1bcc496893110720a244c9895304ca2322088c8a50f9624940188933055e08d424c8115022212cc25c860f07ae249c46e8dbd0e32274435086ed124609dc12a820884ef24dc45289e7113227e4492803112660294157823512621004158854314522abc59a89ef11ed045624c80fb0902249c38c85ef0c1618144968a7f1505044624c8925006224cc45289e701da22644188eff014a0abc41c8755108a21041448993119204445368a67029a2de446e84f704ee2fa44984111822a044409e8b4d09750a261af83650636299a13bceff1072201c45289e701da226441882af0c0a095438a871906ba0d9434f831b132610ec4c1838f0b361a2a11ac47508ce073a052c92512520acc452889b13ce28240768235168e22944f3889b141208d424c80311266117413b8b530e3224dc376850115c624c412a80a5176a249c2d0906f125909de22e860b0c0a24b4498906f0802009c2808538846b03b43898c6b0e3e087449b85ef0c16181430786ed0de629fc49884710802117428087450a82019c34d40e79836150203fc0311266249438986ab00fe19bc13b8641126e0a2436a80a584aa1814452889b1142279c50487cf01da0d741b28eff02ba03ec187831b0e9229b431e8fb480ff00c449986d51262249411a86ab1132229444d89f913ce28240738929014a1b2c496860b15be274438f8719126e248c24c86a1056201fc3a242b1861e2cbc1af8811080e04e4464846b0a8502964948235006224cc493802701f6111c15884e500fe441c18780a514ce0d72158c927006a232411a8931004e00c449986ab142609961c98b3501ae23da073c925046a1abc35582a104ca24b43658927004e00d428088c916d61d042308661089a039c85942659136282411a86ab006207f4389855f0c16099456f86cd13a21c7c49b8455124612645768bf8846b00c449982b1124e1b2c496860b0566229444d89e7141203b43e982350e3d0ace01888ea84cb1c4c452889b13ce282413242b193aa1b5430785fb114a27b44f388fc855f1b544f688a51136279c50480ed08e212b41dc407f851224c4355803112660a840fe87130a0228a41c98b3511ee01fc06b88c885131cac27280311266181412a8277006a275428089290daa229444d88a10e2a2b8488389e714121f3c08880ed1dfe111c07d898310721a2c34288790b36195213bc255006224cc4938bb50d964372138c92b000d099649a890d15be182c076871f126e1c6428086f3046b12b4238421d8e3624d2109c4b705062ca2105c8a310aa226c504889914ae127433987d283bb12b46db417785160c9c5a540ab8d92145c20a844b14c63a3c27d9089148a0c3453b8f90810302ac5ad878b0a9e06944058da280631b3c0408937020a2494018817708da118c52e88c9124e24a427581dd124215ac04f8c9d126a20ec3ef8b41206107760ee892d0b86020449b86cf020a3f2449241dd8d9e020449b8105124a082c49a8a75041624d4018846d124e118c494840d14ba020449b84eb02ee23243678105124a07744908c9d1066277c6838cca83bb1b3c0408937020a00c4236892708c624a42068a5d09d6077449282c71a3a37042e48547126239641448d3c841700c4231892908da249c0bb88c914ba07743678081126e041449286ef0ad637fc49085fd19ea24c20eec6cf010224dc21e8f4f0062118c84e8a5c81030204464817788f200c2040c031010229720b7c8dd01bb0bcc4278922810311b42318927125210340408dc102ee248406e838b135a20ec419876513be2484206816f1c9623741808bed126903760b7820b1b82248404f892702de0374498892d03ba24d43808ad5159a23dc48985a30c7a0bd4491828b042620ec10e8cb084271f7c109421d881a1f6c3ee87cf174a206433f8681087e) (ReplayFast.packedGroup 6 0x37a404044918b723162017c02f12d108c61bd8ac6805f00bc4ac41fd83fa08c20dac1b512190c0e0fe8302890b2fbc48644819716243207cc0f9121908460fe821088ff07f459541f383e6243223cc917121911ce44a890c872f07f41cb444f8c3a24320fcc1fd03f1112e3ea890c888f3244486442783fa2ac2019c033121909a6134890c84cf099c486403983fa00e21e4c61f12190ee60fe8636806f07f401b428783fa0a1a0fbc1fd03ed0df6319890c833b07f40ce41fb83fa07ea185c1fd06150d6630c890c866b18ac48643238c52243217fc62f121909ce139890c84eb09d448642fd93861eaa163c9df156e2f542134015802a3542132c9fd1bca09040d48ab30efd004e0d5859f0dae22644fc88a50f8627f4418801703aa0c246f28013139e40841548e19044e1fa440380350d4a0a2c2bf838d193a1cbc090833284bb08ec33442598dea247a124ccbf024203620f2cfa7194906461c8898682b724ac0db800681d7064448640c58da2226c4ef8d34813719142cd832e80af191400b40518b3e1b4c44d8a090136015c0628ccb00a220d449a405180a2015c58740c5913227e40f2892480af026c124837c80a3167c0d588a50f86074c02b859f035622943e1889913f207945d6828b17360c9407580c500a2231404d8ff31146215444d8a09002e014c3ad88cd0602235437a815b0f2a098a0adc77d109218fc33c81dd06463b3c29440578b3e06ac77b405182b6014402b81d6818b06ac145889913f20aa42cf89fd175a22943e180c50f32005400989ce818b03140ea40eb8b3e026c5b6828b113227e45cd830f03560aa44518855002e18f4075824911aa027c0a5897b1f0a1d1c3a184e50e1214941e1849909562eac4934249849203aa04dc89913f206ac7f98937013624d4124c89913f20a2c5cd830f002e18f485840ed939a24b204dc89913f206ac7f98bad1136282445287c3002e167c37a80ed01362c3c17e87190cea074a04dc0ed11320a2c4fc8b9b064a06ac1548ff3175a22843e7889b14122adc45287c3002e167c12488d7013625cc12e88f3094a0bf4757867104b1097604f897d099e09744cb82c720de262a12ec173013e175a124c89903560a2c4fc82a9012a2e6c192830f1fe62eb40f2889b141222943e1863d04ca0bf44649013013e092412e890d1dfe296c127813285fb1bd425287190e36175425c894484cb18f40d5863f1192213c4868095013e19c4124825d094a09668228a6c849325544ab841508aa140422640ed8dea226414589f917360c9418781ab05523fcc5d681e5113628244528831002e18f43d580ed049236e4427890d04b209744924259802e18fc4ef87c30356167c46b86710aca29b2124ca090f561bd4187828b04b22434124809b05fa23ca124c63d049209763a3850105fa231404f88e684b3111c77f80fb128903b644c828b13f22e6c1928bad03ca03b407542498c7a0ee43a3895709ca103473e85770f5d03b644d8a09124a1eac0bc8dcb0dea1c4c486826501f603b449840eb913227e40d58ff3126d026e1888962802f096412489250136005c0bc80eb08c20d64187825d126e14045b5853d0a821c2438583dd0785097604d801701d61184781889913fa295c4418c170d3a291a124c01701d609641ac81e5061e0c7449189370e1a2daa075c0eb066a096c492833504a2243412482ff1269092619a844b089e0d6412c81ab0b3e30dc44c89fd1442047445087cf04ba005c45287c303a609243ad882304a2220c2a6889b14120f2433f86030a3212946e643c98cfa0fcc1e48e9a84bb0974827444f8b3e06ac19a8ef7186d112e2cf81ab066a30dc45287c31cfe249219ac44b126211cc2278393002e026c2cf807f0da611d420088991136446c4fe8a09124e0cd4441447392520e4c00b809b0896157c4988a7f08ea100416b83ad223612641bb8a91124d11c620085bf0d35113e227893488bf306c599444f9262167c2278a4f181d113e49680170356167c22f844e88db130427e8ae286b309642cf8a4f136109662cf8bda802f06ac2cf845f1e06226445189f913fa215451085811362047400b831908da10e40e9825b04b20d643ae446d9e0622644fc859f13fa26c400b81ab144204742c088a310aa117c18c831d035611b41ac81d288db1e045f8805506462d541c64323a0e614a200bcf03113227f4441869d0b3e026c00b898104be2c3a00bc93508963c0c44c89fd110615144fc859f136206ac2c08c0f11421f3c44d89df08be026c49282f505fe248c486801708862c9200bc0c30356167c0e981d506120944191893110121db400b838d0fc6002c5508926888717bc31784430d01026e464809b0356167c04f8a4f17b6288204dc59f0da623240d5859f113222944fc89fd2026288444185811362153c2cf81ab0f86074c10d809b0eca0e34403880f0e9e1d6c0098dc684c70104131446385b60dd222fc59f1e55113e31085bf0802289434d444b8b3e1b4c44c89fd181e24b2221c251121910fe4fc8a571fe61ccc0cf8a50855f0b0c157443d84a2398a216c601134106062cd84eb0df606021ffc2550b421fea1cec6c907390fee20085b315ad0f8e2d98a9487b309f456d4399914a228c4f3885506ca08fc1cc415385160c446c0835f20aa015c0a986d487af3a740af43cd98e2)))) (q (q (ReplayFast.packedGroup 6 0x21fc176807886c322943694345826a037a180c51b073d040e14a8102824b1b2c4c28467070a16fc5b983c3051e1ae409242e98a0224da172c021059e09f429a42d38d6e0ae2146c3e5076109de5ee83f484e3117427d8540844b101485b420985d20ec2102ca4511b1061e0c58f9105a500b61048205005a0892084c1e7124503c63678935126203c446389e902123e7c18090bf09be061c2458891140a28b211ec97b0076250a119c4ab199508b61b0882518b107ee490803b01fd079e14a8da483c31bbc51d86d48387131c46e41bf838609c20cdcff314061b520c4c6b90df610fa092c6cb09960e1a083c0eb1ff9036e24a8960812724ec222893c811b197c349400583f608f2000c005011a0004049400586020012067c4ff1469000600084c105ae0012046c0050002130416b8467006200042608109000a0c0436483c1080229ac257808d0a720fec03d855d091d022e519892c800b00c400084c10e0a001449b83df0116036c20b892512420c7406788c90daa226445287e114ae279c070835f051a248a067c925000a24dc0458921063a00c400084c1021224b41ef80db0312100453581391836033c4fa408b806200042608109000a24dc0a084670115040e4ca81e0811700c400084c102120ef404580c301b62af41918a6b020e12bc0cd40db800a24dc0188001098204240a040cf8b26165c42e408b800a00c400084c102122324067808b03cd033e000812509fe232408180050062130408487050802153460d81e7010e15941a280cf01b606fc00341e783ce24da092c00109822b8a081c00109f6106c08188c9016a11842264103824a117400084c109f61c1420d8497020614f2092c0c30002130427d87050836125c22e853d024a14f4576817c8347100434c4189800a00c400084c10212068c0c441ef929a249a0d1c0010982068c53541e7800624920d1c005126e00c41ef8139047e2b84492419988d6117a000c005006200040cc8109099a009c49241998002068c1df8617157a06620d1c0010786189c0098199800a062649b8141924e253449240138a2e2f22000c2030002004c0a0859f11ed05060008593006205043638199043e06241e14141802600c48068000811f165c2cf890080273cec1ec4001811e185c18088dd03ce068c1ec8005126e23240c48f9f05ea0c0446e86170e062f242e987130cde23dc49389230dae004c37d8899113624844ef84870002185c7cf892d08e20dbc1b4847f0282001a000c6d711362adc4ef85471396374c0008de707a1068e047818902f2023c1808f9f0c2e0efc0d184610802140c5b486970cb6012401c886a8347023c18088dd03ce068c16280d102f20c0430b87031792001420084750a9a011c4b68a970391068e00289370c2e0bd40d189211152248a0f3c08f0c2e00c40f383d9120d079e07b86170e062f240e68f9f08fe02420c4c40107c5023e1018005126e00c479d81e703123e7c585810905ea0c041b78371078624b446e8923078a0ff459981ef0df614fc34b88c909ca18f436b8899114a226c52b87c313be2adc39c80151a720ca41958a6d090e023a0c4c1e71e760f0c1e284d107fa0c0446e81ef000a24dc46482f502d63e7c49186fb0dae226452b8189061e0da41b5882f0d2d062600289370dae22943e18765045a062415c819f03a608fc34b8239059108b66bd8e21047e3be20f7c4d105ad079e79d81a387b223da0c4c9210dae0c9c14588990fc205dc0f782e482d71ac435b8728800b00140b5862703ce08b40d187e515fa0622116c72702d700145b081a305ae068c116840102d61f942828b6915b623da0b5c401034609dc5c2816b000a2c2a116c401034609dc5c281cd0e022f24389822d046614b47d44233834600145b087e4845b068c2008277045a08ca13bc26f190108ce0248b8504ed08b60d18005008a2d844f841a38e02068c1cb8bc9046613441fe8b33045a306c1d7c8c9124e00d4492422d8cc208b434b43978c4e08ce0d1800508da0f0a0d1c235124906263808744811f119c49340058e0219643a087010c2e1964575850504661a5c332804900c60014296808f0c6217b41c98553075d023e28286590c2e08cc38084810e8606241cb40058cb2185c11986970a0a1c045b4848117922bbc35685ed0e86068c1cb8bb9000a2fa404742338a0a185c380852f080e2bbc02486ad04650ebe1f083ae8ae3248403f893487bf04144af43b987be0ee22b5cb6917e9159678b8bc88ac32a6449b455b884603dc2af80910a9f00140cd42b19f821e720b6c16d11b9006e00d82b08a9b150c7e18540884f008421345358b9a109a267cabf1f810a360a48f788367133c46e417382e62372077c601114a226c3e18ab7051a379469c8db301de06ca299c7a71245149e16788f68a3b0bb456943cf879e205a28cc59b04aa2ed203cc8a10f9e226c55b8078835f22944f38cb9049a169c0d7450b882a222a1e8c60d13b10a4637e884a830b09cc56d40a38086028a000c54711362adc4ae89df113227f44508dbb1b660a440d2840f17820f440c2800110ee184a27bc23b183513ce1458da6875b0e4c1d68377159d13be2f7853489930e24551857089770cd41e1449591aa00d44b841e789fa0f0a0e5c1cb03cd124e002829914a910c63d68f6d08110f8621883e08103) (ReplayFast.packedGroup 6 0x8e32b808d199616cc0008031006e189c390868f004a01b4057807700c2115c2178c8307620f0c79c8023008613fa030c0251996195c01b86270e421c9405783c30b06105c03040778786105c6418f3900ee01ec28584ff008604bc095802306ea0ed416d8587058102be01280370d1e1c84313865f0cae02346658f9f157e00e41e1886b082e0814024812f06ea034c28580ae80db009401b87250e42189c66585b300da06342378f18831b09ec17980bb84f602be2d8800080db195c1e185870b06105c50c80618d7e01ec64140258002009413d81fb004a00dc34787210c4e197c32b808d04423e7c2d9800100622dbc13f8061059e109a030c0af0785009601880370d1e1c84313865f0cae02341108ccb05ea16cc0008713078602ec0b5806d004a01847b683b080db010c55f90a5051a01b20b5c00102d6332a05dc0bb02d70e2c1c880f1924e12ac2db892881772dbc0578abf08ca16c462b82c506e902be024847b0836142405d8a4c806f197c32b808d0442332c7cf82f50b660004389822502d61a6c26e804906de0dcc0788037031a2dbc01288d908ca16c201bc5b31f3e332c0468657044a1374078869b06e60dbc32f804902d60bd40008713031a07dc01b8e33015e0ed42328024815f0e9401180af012107de2d880b71282001a0c6c3910b0e16e2078c6c90e521c1417383c3006e0fa2046c5b30e4e03c4137808c81e303c47cf82f5031a07dc0d389e4831b03c426284d70b660f0c32b81a7117206342c7800103f707ec10140f18002156c47482030abe16cc39387130cde03c413e84dd0b7a064c34983a107462324003865f059e133a2adc927125a332c2ad8f9e8b7b332c000814b0e4e126426e83eb0b5516e67c785b08b6f13ac72a45b1945a080a05dc0bb122116ae55686d48b4737bc399459d9192052c3d986d48abb142c2ae8af489bb16d45d942378b661372070c4c50e0a1b2417a892319961ca42f78221125a3e7c20b889b156e226452b87e101c2248413d859d030e08dc1ce459d800222643f08a570406043c49688a310aa226c55b88a50f9609ec237845711ee061c46489291a7200a4620814b0e7a0ca44784599a206080a0efc1df110d0f1628c83c51ef224d22c6c5a1169d0f9617483e48b1711941c945859abe169430082511ab60314673458189ca0254488457b8b6619422bbc4b717a515961a484ae8abb04d4280454d8c7a126a212c40d084900ce019806c8a6b100c036425d898e097457245178c0a2d8a28ac63d098d144e136888e8a230d64240450d887e12ba283c43f009114162008a6b0b9a14e409580a904da300417340f781ee2ee20bfc0f702fd137e07b84de89c303dc270417d81ee05f2048c0f7012100e607b8038806f03dc01b40f581ee03d2079c0f701e5058e0b188dc82e305c446e44d589aa2372269c4d311b9130e26188dc806700cc46e410b8216237226dc4db11b91406395851089ff1cac28944fd8e5619b227dc72b0cd513263958514898f1d0449b44af8e8624da24dc747126d125e28289368917198c49b434b869624da1a6c34d126d0d0e1a1893686830d0449b434f869e24da236c507126d117e286893688a3199c49b4339867224da19fc33f126d10fe3308936887b196449b44318cba24da216c73f126d0d261a48936881f1c2c49b43fb8e1224da1fac70d126d0f9622b8a4087330e64000420f841e041213fc27f0861022e04582028157119c05543e38d9613221f0c5a713690f462d38ba2878b05243c2413193d204c21dec5a511ed0ece2d1842c86b7168c21e40e788ea039a1a3c2c510850c4e2d68450843f1b1c10f430b8bea1dea074c6c901d10b8623a8b58854f11d460342a38b521e32147c553152503f638180fc83c70b144b641a78c2e252a0c3c0312019056604f82a281fb186c1a340e5800224c2054c4fd126d00ae07e81010056039203cc1e303a501ce07b830a804f062c211896f030d002636583bf051d000e0018927072e24d40138009056622944f3830f1b2235aa004c2b31146215460a874509ca29646b540038006248c49382b311421f3c44d89df114a1f2c4f38035119200244ce8255124201a447b85a700e6181c1f6868880e734d412a835d06263a0c5ce8a6d0bea01e2004c927056622944f3800312462e74013889b156e22644fc8397126a00d446486cf1262002424c849b094e069c49683bd02b201cc034892120aa0a2c18888fd16920a9c1488789015101ce49688f7201a35bc69c8a6c801324d44918c15006a23241ab800917720d6c1d9865900d21d0c47b830f0be5002615988a513ce2e7444d8ab70f861f2c44c803511921b3c2af83bd02a205641d9806911ee40341268cb91ade34e40ec83d3061e29b400488ed081e1bfc170807287670acc45188551136277c45289e7113227e4490905505160c4412183b2877b0acc45289e7006a23245ec90e105f7248403488f68007249c15988a310aa22944f38397126a305401a82fb11ba296427283bd000624dc6c8830f0e890ef649382b31146215417d88dd0956054429583eb114a279c1cb89350abe447c1b290e1047e095447b8931164a170434d42fb872e0bec49a439f81fe0ec21cbc92709521e0a1c3c59f049a1fea0a2c24d0b4e2ed203cc365028a2e4c6b787e714d901063bb80410ffe)) (q (ReplayFast.packedGroup 6 0xdb60d589f286770f5434943298e0a3bb2186c0a900c10bce29f80430d2d0bb631e801708610b362cd8645150a306414442c1a1ea193215dc09f0dae280c15442b788621a647f48407006d0a960ab82cb17ca27b4570821b062a17ec307901a84f70d3c15c41f983f20ae2047c461011d09de45885931fcd090654688f68347126c24b8b690346126c24b8b69024a173420085b30d2e17bc045422981f2249a0d4c1790a81043e56e892280b3226452b88a310aa26f402c402b87820efc2708277000a0bd449182a504f63e7c33784990ba624b42cc8899114a226c45187e114ae128c3d28ab710aa043c68f860d0056053c57c81eb03520ca432782410451076652b87e1021e167c1328af9049e053c0ec80550b550a961e083bf09c209dc30b8703087a0a36257810b06d2101434b4287867e12ba13dc3c1077e137c27086170f8109de1e083bf09c2185c26f87c107820efc27086170e2624940a882b3001a10f41cc42718296245201bc10b006e05aa137c461092e32da115c0351692085e40180db939a036c56741fd9c422e9c36c41fb892e2aea0d3c0670c69066e1748ae4831b062c43882b3114a279c0cd8bcd031a290c490419b833635ac0d3419b90e2069c15988a513ce07ec498800102ae0d7c0c6819a83f721c449182b3114a279c4ce819a83ef0acc45289e7149107161c6875e834f0acc49a88711246054c0cdca451241054e1018919061a054a0c6c3111245061e1408374830705ac257837508a20a1a0b5c431095d041e19f8374820b103423a82a70a86139424c8e57169900360068934820741f44648a15062e3de449140e1820a1b3c1ab830f063a040c49040c7820a24c436988a513ce226452b87e113f2248c18b8d5b1a96349c4fa835d0f7223247fe825b0f6a01a45548920802341f4464400d8022031c000893103de24b488f81050b421b4c45087cf114a279c21184e707b6163447b863d0b7609540068b79061e248414a88ad1f462652063c0011262031c4968ba11245031e0f7892d020a000449885a10da622944f38923062e031c4648d271ad5031e0008087000e041c1ae401183de041400888c902ae1b5449688a513ce031c82f8922818f041436a88a310aa22944f380e1223e041436a88a310aa22943b289e702ae1b24063849909ae131426d852b0aba0f0c7998413082227342e9805b0c1a3ad2063c4571cf20ddc0638095159e142a070c157125213ac2949063223e3de408283ff01c100460f7810502d641f40a8892d002224a401d86d512422294034818c802307bc082907d02a21b2421b81871516060c4528011031b279c89088f6830f157457a892b10e2085c247418383de0414490831d20fa05441b6416b925a07bc082816b0306061c369418383de248c18b88a513ce364483e416b80d2248483e81050076251c0a889f50b2e056c49441279b220d740008126825b360408240ed88ae056c50740e1882636444ba8243064209da06dc60d05d9035e03383d88177157c0ce408f85d2150203ccc5d16dd019e0578043805e080c2f78499193100be1018001005e10fc0218489097e039c033812d0929019e017843f0086122407384c3097e123410180010862100449280bb00c209c449389350bde126449489211192027c5e98445104a27e44188c3d0aea1fac154404398c600be1f3802f006e04da017c02f097e122424d89290406010c4938401093224945e985930d32019c11a8540808700bc24685610912126c20085ef01e20d0c5b486990b7e022a017c16b08020b340768699005e0a045b4810b092e126a017c3590bce080c00085ef005e010c03c89cd131101e6101859f011d010e2008699047e17941ac85e7040617bc24c800115f6131c257819f045614b424b830f0092018c021837700f216944c48959085632e203cc5ef0002035c03c898881af080c047c5ef093230e2017c2030bde1264000802f01c2242448083bd187100be2008699040617bc24c8001072600bc06b808f030500be0008401031a144c24b849b00ce1504233802f01b6165c61c418d811e30e448440ed8b66080c0b585ef01d9060e4848183120102ee5c28341017505ae1f38fd6826f0ba426340bb8a6202ec5c240938dae226444d89f913be024c0d58be1054904be145805c825b17bc24c8c4882170d0c1a0804881e317342008a7c81c316d426384af0a5e04dc5b340d3806e15841e140bb887e126a057c001126902360bc800118ae101c2a084890216138c2358179067e315c19e84070a820b8426440778dde2a1a036cc5706760da420384fd0d31018619f8ae4808710042d983b6806f103c1fd83c2800b00145de8431095e0d0c5b48341004708dc02440058b660bd47cf8023210a001401b85b311720f0c2ab81fd034d00de00083c311de16c2002c0231f3e0bd41e0803716d208dc02480050b6600042d883910b1e067c101892303362482002c1c511720cec00240378e0a008c0468ccb0b66000401b8135025a00943f786b9083616241c580f0806f010c0008061082e106c01b8c570b610186382808d025e018401b820301c21b5201bc023011a0bd42d980010e2605ac05d803680c3142448840378b62162435d87a90e0e0aea012c135056d008e04680230d1a0fe432b822119963e7c012854f012100963648b150e51) (q (ReplayFast.packedGroup 6 0xdf41e4911f01e500ce0008931177a04dc6b54025926a017c492820303be24b4021803302e2028430580c303ee0acc12a824304a62264452889b126220c44f38a09004a2f34106871912522e2434f81211461028606184d9014224c20b8c185040624b4021842300660acc44d81710b42165c4988467034d0616496803303a617bc2fe81851261074e1a782b280bf24d4101892503be24b4021803300fe017a0d3c401086215ec28981a7092e14e20b8c60b14121c643798be71dfe2adc1e7848280bf030c233822309b224c4139818f03a605c402f4223892a0aca0efc8c9124a00cc1a882a10ae224d449281df040624b40218033170224c4235842683bf41f402140f3878602a407987ee8143074c1ac81848087010c4968203014224940008931177a04de2d08a9f11421f3c5a7863d04aa077c69540a1806624944938035119201a40218001126224944968927040600d446480a1153e0ba45de813715ca08ec31e8437113227f4153804904de0e2c3af80fe814324840218d6b124a249c021892d000224c410189290b421b4444c840d1136277c25a88a513ce1f8485a8c73223e248c145831113fe0a444fa8a6d01421bfc3d14043924a249c01a88c900862494019821380d215c20f9ce851885010e4968033008624920c7c40108562b6a021c1cf124e01a4021412b8bfa30e2021c203126a010c25b89a91262063c2cb812a831f26a44988273187217bc56d404382da07cc498818f0b2e01e402180ee831f24840c780b283e717f41a78a9e837320c404f884c81e71334235808701e504ce0dc827a80f310c4239403391ee00cc496892500f204ca0e9c4670802268c054830500bd066631e848e826704cc464893505660004452893113ce37e2099c2030d9e169416e813303a624c43698899114a226c49089fd13ce28240cc8349052a123c15c863d1a8210c20e9c1d3040504ce10185a503e61b4c0fc88a51136279c504890f094a3cdc4648a6d06322f3203cc92d040624940998079042602be057893084271694211825b186e139c45087cf126a2ef45e485ef1b3a1a04054851483ff35bc53641f98972182461c4133924a080c03c8033125a074c498892d0b4a1b4c45289e7113628240cc813312420f6c247843107260f9a0ccc92313fe3cdc252890f124635bc56e84b914d904ce2d286d31136282479b88a513ce243c3c982ed02a6248c1fa81f9048e066400b813303e704f418d89f483330fd42b081f306960f0c265819883f30d740efc30f095d074e2d286d31136282479b84a5114a279c48787c303422efc8228d7f134d01e64928927006a01e4464412b880210c42d9857b0d3217bc021823f14d204e4077411789b224c203cc92d124a00cc03c82e908c204ac1018935177a039408b813715ca1344260823b0786306c24581df03fd04ae174892d124e12dc10185a5187213642f7860b025624c203cc925124e24b401981d304061b3c49a8929177a000407286d51ffa22944508d2b13ce1f3c18784af15ca18f4272887308920fac1c58bbf027211d4000854316c201e42e8848a83a7249c25b84750406074c2d2860b1871074e49384b7040616944948a91187213641bb85ef126204ac200816309ca1204224843f071619da0bec3f5091e0d240fc82ee81cf039c21f8222825710040b180e7087e120202fca6b080204ac0be80a900be071c21e83c305ce0cd41f4402585d20f9420a845515fe074c1e1840f097e009429e8aed02f9074e1fd843d026d071e28883cd078505c621e84970a5e14420b1c04707f1045e5de82e9026e14f427b8ae481df11d4482403391ee24b40b1820303a202bc492803302c6080c4648035125a169449882b30c02045c400808b01dd00562d28fed110e0a2430589cd137e1b6479a8899114a226c07789f90eca1f0c6ea801503a637946d38aab0425058e0198203124a35ac1de8935125a071c49381b30b4a1b6444d8a09164e248c4e885ef14d610040b181710a0e12021decd6b126a24b410185a5126217f436c834f913628244e880b2813316944e68db30131088e1a7849a806723dc01980af0446080c1de84d5125a05b4498892505f2221c1d983eb046a150a1dec0331269088e0198d6b126907fe1748541026e0fac31e88728067030c4968203124a00cc1de88f7049a088c43188b703fd00ce58788f702da123423a84010a8615040338497088e120421f90a50066012224ac1530165123e1fa8564891b05b41018925126211d449685fd04b616944e689bf1fda126444386810d1218f41f5853b09ca0ba4494840d0daa11247968f35139222641c5819f0b22289a217c38f1cf90d2e1fa834b0a190b4e2d982371fd200da13bc5ef07b105a62008499097e31ac13b8c64817f0cfc16180d102d22e140dc8acb05720b4c14c806105d202fa215c0430a71109e0c28021008614145ef441b88a2306a209c2c50ad601cc0588b048823132c4824405858a2fd2134c269088e0fe624b80e687cf100423a83f506921594572843f087a125c05482e70ced0f6e05a83e487ab06cc53543bf82e60cfc161837504fa2aec24b8ae509361adc1fd899f131d0ed61748c7e874b09f42da82b682cf41f400140f38a7a059c07943a38d9210542ae8705140a001a0edc30f1a02076a1d0c5e50bc623d21cccfc10121) (ReplayFast.packedGroup 6 0xbe0128015177a00cc0218063009600bc496406380c207ec083402f977a01ac17a830f02160da410186cf005e0ba4049404b808600cc00a8025119203440bc806308d61334025853c80c700940218015119200cc0bc8bbd00c601ae1ba8abb092e2b92031c015004a2324665806305d21184634809080c700940198043068623240bc80d103e5012e621849705d23a12021c01500022ef40128f9f0096066c021806109ca018c04c88c880c7009400a8bbd0086018424b8287006605e4083822f009201ac0478033008600940bc8107002a2ef40308497050e08bc024806300d6012c4938137177a066c494852d01be0254082408f88d613342a1406588a212ba021c043004a00540008bbd0096066c7cf809909ca2b92021c0250066012c00a88c902f20dd411f8001125a2ef47cf8043124203cc47b89311f5a2fea025c015004a0bd44918f9f00660004187833f0686042c1b5804b0406437c03286d7113222944fc87c311ee248449887bb09e50196464806505d20a9a032c8c9011e11ac26680870a86030403280de811f232409b8499030a249a021c06b004a05ec464808f119200940bd803308ea010a019c01500022ef4012892d006624c416782c3119202ec1b383710336035c5e484cd0406437c49089290dae226444d8ab701c6139424d853f0bc60ee2071c6010371035e0128015177a0d9c0cd82f5125a00cc491836f059e232416182d1000200bc10190df0dae226444d89211252249c41889df05160c9404f840d169a0a44071402f926600bc4918921025e24a2019c01500022ef40128033067e0b14030819b1192139405d8099925a080c47b8931013224a2019c03300620b6a019c01503922ef45728921125a005401281c9177a12bc24b80bb006605f42288b61026e012205dc0151f3e0092019c0e51c36149a00ac015126900be2d080331261005606b8015004a045c498827d038e02ec00a81171262035c0128371004a09f449683a500661b5c44c89fd005e0ba4572849b0d6a18f43af838b162100be012827d03062b6c200802f0a7d060e0128183092e00941d283930092077c233827e83bf0e941c98c1c838f060c1644117834e02ea06bc117004a042c0bd8015038e101c06b853e838f02ec49881a789b224b208bc0250672069c039842d015202ec012892d022e0d0c0858407038d069e01280bb067224b40d38dcc83930d9c01241a78c16068e5f28922830710fc07840bb804a00540f6893280370b3c00d40998b4a1b5c44d8ab7114a1f0c44c88310c021eec7bd86a30131005649a801511ed00ce2c98597056d005649680330c1602ec10180250306005424d81a70345005610180bb006624b401280150c16125c4988b69139616cc15b41a7939610c20d1c0151261060e00a860b0686042c0bd8183139624c4203843116d20bca0c1c343067e0ce418780150b4a0ba40c18b6912a224fc097897683070cfc174842d061e00542d2860b13961b5c79a889913f20b4c49f881112ed00567f6888706b618f400a84af0dda2fda00ac60b1fda22c44e8825106ae0ce419f8939002a2002019c03311ed024e22e8b18806702ec101818301260094019806107f6103c19f849b125a169449883c3087e0ff45c2853f0a821b5c24c84cb1136249c22e89df01eb31644944093804a080c05d8183006624b424b82e91b9a03d45c28537126224a41a5843f1246024c24086f509dd03d66e682e90152169436b889b13be24c44948445124e024c21e87c50785024e493833f034500ce49680c30d9e00940198093093603d45c281a708c503d631e843f08a2005c49f409381861b3c24b80a90896118c5c28537012624fc21f84810a2212ea049c5a51b9a0ba4494820d0aee249a019c92d0b4a009418783430216112c0bd803301ea24fc20381c905e6150429f8431093209bc493845d0125072620380a9085a071a07ac10b02f6012c1a1844b06720c3c2d2835701ea1b5c44c88a513f21f0c0ef81c912a1077e176840705e503d618785a50dae226445289f910621f0c07a81c98516354c5d682631af6369a0c1c203125a169401285fd03061b6207ac4e505d239b44a440bb925a02ec07a802503be23244a18179067e0b141ba82750896099c10280b18162078c0e482970f51077e07a88c90406009449681df044608ee490823b126109be49f843d16a108ee0cb8404844717f40bc8921058a02f4083892304ea112c37a885911b2125c35b806083bf0cfc49040f5833a03d449a417d87f6122c25740f591ee24b4012820301ea077c0be820d92620bb40d1417d8686042c225817b02f9077e61b85fd0307226c50489d1022903d647b820300660094496818301e9069e0cb893081eb03d449385a5096e24c4176849b05d206165e9892881eb02f407a4183804a0ce41a1810b089605ec07a817d92620bb420383cd0a220bcc0b8c0a9078504de20185dc81eb30dc44d89271eba248a056c179058a0cfc1ba841300e608441fa8295160a05f418680ad01e903ce08581828143038c64e404380c60ac2019cdcd004b24b44928043040600945de8001179224c42f780330142095407981f7119103ce0008931099a11ac12a85a1153e0ffc45081390f9e33642a140a1977a2f241e4837d00be23241e1814901520acc45289e719660d7a02fcbbd1792))))) (q (q (q (ReplayFast.packedGroup 6 0x142cb86d3113227e41f78ff3033e2862021c203002a010c49680978c16276a02acbe500d5010e00a800d0d4e24d2020c4a70c1a010a011c27d002a24b4002859700021b44451885511362adc44c89fd139a34e42f7860d0466173434d869307d618f42908e290ebd006e209833700e50066207846d15c9005602a80150082080c496801921be24c4258812a8033008c00c801500820154101892d0036165c5b68114812710fc349408f867e2eba032c55709162bea02ac0551269016e244825c80ab00647cf8022808300646e68022803710c40cb82d28033015449682030032008c00a801b0b4a01042d28bbd000a24c430082f9110e0f8431e828712421b4c402889b09560b1a00dc0550406006400a892d11ee006c49a860b09621c7c4588a53125a008c54f805b1261006e47b8055040600640118015125a001449890df0c02006c464814b0b7601944938ba9012a020c490833f058627ea041c095013e142c49440658db2228c42a88a50eca226c0a584ab0bb243d45e580cd07d603fc041401b800a24c447b8527153e226c00289310c020194493846f003501964ef84ab17960ddc48e80f480ab080c011892d00aa019403585a5126a182c5d140658406015449a892d004623dc0328931153e022644d8a0902dd019600c802300b710c413e82d2809f23ec068893a80372ef4010815b0036042c0328ae5157e0d140244019925a080c02d8203125a165c0278547004600545de8019039a23244e390e51262022c44c88a5113617bc30685f913fa1d944ef8ccb029638840478921050e18f421e857d034a022449380e906520f0a044c4ab1662285a00cc203125a006480889308033008c4968015009e080c66588f71192052c5de85970dae226445289fd0eca006419f82c3050e18f43b98d37057d006600a8203009e24b40118ccb1192248404490310bde165c36b88a310aa226c4ef88a50eca22644fc88f704fa2ef46a98019124e03a42e680788033052c2558e4b1536121c066837b15720062044c92d139a080a03cc693065210f41e1406b90f6248a031cbbd00d60a1a027c92d04064044011804f00c6080c044809300f224c2035c43f00d5024e4968597004600544988921011e010649a860b0081023e1768bbd139a17bc1464089809e23da03cc06b087e0d2c1438bbd00e501ae162833f157e061c058804880c7080c496805500b72dfc49a40559996008a00dc0d102ea006a027c92d009e24c48088202809f0b9401140198ed6211400c84f900aa148a011c023124901062588c38806b117c572402f876e162c1d840259672072a011c041004a00bc00a892d0406013c4988023042600d2027c5a104aa2f5a011cbbd002a080c4968041004a05444988023119207dc15980f70486094c45282df13ce1d94093830f02d609e4044822a804700bc4988bbd0082009407b804f086205ac1a5834d04da008a027c203005e0d4400a892d008200940a8859713ea1fec18c831b04a61de454588a50f4a05444e682011572127c0804041924a080c00a805b125a013c01280030846018c49890df0c020954464815705661a2c45288a107e20fb44f387650f9e0d8c2c68227050622943b2804080c7000c2118bbd1ef223244918157056622944f387651ae20d941af8b49061e085c0b5405b924a080c0b38014809f00940178015125a080c02d8931124a013c01ac93516fe00d4464405b925a080c01280150b42013c49290531191013e012802f04262492026c19f0559009601781cd002a24b40128bbd124a0134498832300f235ac0a882030006165c54586c9223e2294394892313ce12644fa87fb13fe086c4dd805b0b5501364928025005e00544968063009e080c1a885a102a2232415988a51136228c4f38ab710aa269488f87fb18e60d7c491824b062a1d6c2f8881b093e0132031c925002a0094496804f02a2447c4918311040616844fa404f9ad60092021c3791795009649a8925004a00540ab802f125a010c498820304320acc44c88a5113627f44f38765141200d42a38597164e248c77e8f371daa35c478d8fdd14da012e02980cc806b086401a89270b6a10c44c880d48087249400a892d004a17f4101821903a5009649a8925005e00544968043004a012c10188c90b2e164c83e8351126210c413981cd009e17bc34a83eb096205442d5404f819230ac45b89e70f4a3644720821b1376054435e404b804a232410181cd20fa0d440a8836113ce0d946c8821b0f4a12c4720804f1375010e4928015125a080c464800320fa12c44d4402f805e23da019c5a515ce0de4255814b0db2229444d88a30eca277c55b8855028e34d469c8a5e80571b245de893106460ca4394802b1ad500be0ce8033005e249c3648925177a00546b58203008624c419183290e5200ae26b802b0785010e49685a5002a096c5eb402f884600ba019c8f7126a00cc4928043002a086410140438066249400a892d0406169436c88a5113628244f381d1164e248c6e28ed51e6e3f746b881fe806723dc49a8925005e232400a892d0406169436988a51136279c3d28a0920fa12c40a88d91094a13d41b28b931fba091c5368119112d00be00a8925004b000c1014015804a00545de8001008624c4025802f02722e1405f836b0336019449685950406248449480970dad) (ReplayFast.packedGroup 6 0x540068960811b1b5444c8a570bde23dc00a8033124e00a400584730c7a07847c684e515ea24a2045c029095a127436a889914ae205441c8803011624b436a889b156e22943b280330a39022e014801502aa146c05f405393b60052027c175158100ce2118033005300a4101403f858a226c4ef889910620b8449480a3040900a600a803f03de24940098029007e249a014c92d0116013c0148053126212dc00a8c9904ee23da029c92d0b42014a045c5a50052013c00586d31136282405e80758f56248a014c029009d014e00a879b1259013e00a8141007f005402982f1011641f4496803f011601d4046842311921694369889b141222944f3889914ae002c5938f37009e248a046c0531249022e03a803f00a6005449685a5124a1b4c79381f9114a226c2fb89e71412376c48784a5125a169400a8a6d041e04f44fa40758192014e101808d00ea002c045846b02f20a84498823b0822014a046c015005200fc49685a50da6226444d892114ae282481c800b011611ac0bc80150a7a02f427285328117080c0148075002624c4464803f125a169400a86d31136282445287651132295c0058197028e02f449184a51a6207e479b816914da29ac10a8b8480eb00a401f892d0bfa00542d28f26807f005404582f1007e24b403a80150182022e1018029034e00fa03acf29002900fe01f88f680a7315c0468572809f005449689d1062e01d46938c310c120c044fa403f801600fc0758a80807f24c42e684670802005402788c900620f7c005803f011602ac36a80a5097a248c59380150daa12f449188a50eca279c0058149179a406418f80e1064226ec04a8053019502ae0278924814b0eb4496408b925a26dc2cb84370b9a119c2008015001609cc49282b31132226c4fe8a57141240e40458b27002a24b42cb8b53094a3cdc0fc85ef102a1a54404863d0389022e491805d014a01d202ec9250ade248a027c931001609cc00a803f0dde119c1ec80f1031e17bc31e84e51d2500fe49880011212002c20085cd036900ce019820321920052019c01503de2494014c93500163e7a009cdcd0017004c005866f0406437c0194013802a003401f8935124a004c0058251125a0054101866f21be180466582f51246439444c88a5113622843f08a570f962adc3e78d5b07a600a47bd83b307e61a9440e811b0eed004e00a800d124a24d401f800b040619bc86f892d0c0223dc027892705ea248c02e892100260b0c368889914ae076c066826b131e25fc521405d924a24d417a89230df6133423388f705160c9c04588c900ba2a2449480ff0155022e19382a10a4e00840bc85dd01be14f41f581350526056c0f9404f91ee00540068925126a002c101866f21be24b4300804f12420b0c17a892319962a7c44c889b114220c452b89df156e038c0ed848708520de440a8809019a09ac0de838f125219ec15f404f802a003449a803f009e23240668203001600544968a9f11362adc44c8a57106223dc33790df0c02272479a85630a8a152c045892900ba0aec04f832d036230f2045c45d036e33fc51e404f91ee24940058015040619bc86f8527004211d40bc82f501be248c04a83270162056c494840d0da202ec44c4013801619bc00a804f08d60344162817905c224242668013026e14f41818c57099201061088374807f002c00a892d01ae314449a803f1242010449380c5011624a2062c92d0406002c00a8c510cde437c30084eb153e272444c889b11420cbc4188a57156e1f3c3248b2301b63dea020c00b04a224b400a82030cde437c30080c521ca2264452889b1146228452b87cb156e010442a87cf0b0a36cc69c856907760f8453083b306f61f1c3248ead19aa07c409f8206807f24b40058203007e200206bc0d70192005447b893512420bd449186fb002a080c00586d511362adc44c866f21be24b430089cd0ac616ec13585450d460d5449440e38016005449685490615036e53086a30876044467140d7802a080c01d82a1007e249c47b892901da03360058203202224b201fc203125a002c300866f21be0054368889b156e031445087cf14c2010444c8a57139217c42ff8d59007e3d92064c0150183003449240bf9b2e3082058c015064e02c205dc9f90fc220c47a98177023e11040f581b0816324b400585950a8e0a2c00a86fb0c0234040f28307117a23040d687af0f9a08c204cc0210731025e47a83a105d608e427d408b88ae233c1d1404382e60f52019c0150a3e24b2011c39114ae27e419387a7168206242c0400b802a24b4101800b1262000404b893480170054101892d012e080c4968015001a24944988935000a165c02186d31136228c55b8855001623240a58f33004623dc04580331a7207f43068d25159d008e4968015001a249449a80050b2e1b4c451885502963ccc4968015001a249449a80050b2e1b4c44d8ab7114a1d944e68d390046036c3068c74801724b41018015001a24944988935000a165c369889b156e151c02180991242034447b82f51a3e34e44918acf0c1a1b4c44c8a571abe22943e18265114621540ec849f09563494536800b1aa10266061892d040600540068925126224d400285970da622943e1889913fa00ec04c88f7035633745ca8acf03aa0e34127800b1fa9026600a8203125a00344928931126a)) (q (ReplayFast.packedGroup 6 0x1b5444c8a2d01ea107444f812f053a248a098c005124d04ae0958005124e000c864896082570014098812b0df224d2098c965219208f2095c92312421b540118898820b249c49a89210f3e248a013c0bb000d00260138130800b0024002803308de03b407c8105073a0f0a07bc0f501da064205fc1bb01ed01160768064804f02a425f853c800b00c41018177004e002446480050256028c05f8168800b047c0ad800511ee0a1c2d3863d0db222843e781450255009e0048027001201140ba41698786105c097818d124901160bb800902d203d409581830bde032406582510b4e11f402286d9124622644508a570f9e356c6af8ce68307047c0ad88f6804f04ac0658417004e04ba0bbc0090256032c20b812f031621c414f4005800a24c20bac12b023203e40b7c0bf078505a60a1812a82cf01cc16f8330801708a4005400d801a0b02098c13100150496092800a81fb03f4005415b88d2002a0aac3e30015054e41f800a82a32a8c00541458886002a0a1c2ff00150506238800a827f0ea40054137905a002a09ac29b001504be2b6800a82572bdc005411f93d2002a08dc485001504664c2800a822f0c4c00541118546002a084c2bd00150416147800a82031f8c00540f9918e002a07bc96b001503d62a8800a81e7087c00540f1801a1932076c5ad001503ae788800a81c717ac00540e18ede002a06fd06f001503760ca800a81b737dc00540d78442002a066cc350015032e688800a8193003459240c5801a29fa060c615001502fe30d800a8177064c00540b18b7e002a055c00d06fd0296311800a814718b400540978aaa002a046c5530015022e1c4800a80d3188400540538d8e002a01dc383001500ce1c2800a802b171c00540118d96002a004c0110846080c49a8033124a002403488f7002a00ec02981451261014e00585a9086222b4540403b8016249403488f70406108c0a289310756049200ac011006624d400580f90013002c101892508460acc44d8a09002a00244988605035e1c6447b86ed08d1005600a8925056600ec49888a513ce23244108012806724d400882af11ee080c00489310b4e1b6444d88a114121f3c019805304a2213c14481991245014e1578203001224c447b85a70db2226c50480bd1246014c00a4083881e0c32029cc05007b002c0ca80d480670abc1018009126223dc2d386d911421f3c01e8251051218f4019403d807a0052022c00b0d96105c0f3403d84061bbc1578009126223dc2d386d911421f3c44d8a091132295c10581dd0016080c2d385510d962bdc01e85ef089e24a441e841703ce13ac7fc8923065620aa004c00b0b52154400482030d960e1457b8b730bde0f0c5f28417021100ee23c800a802324d400888c9007615c4021403b808600ec00582030aa2012c47b80451262094461b85a7114a22843e187cf0b5a0a2431e8bc480772484377804b11ee00ec0058203024a2bdc49885ef0b4e271201dc00b04061bbc2a8803b1252105422d907d180622ac52b85ad1215012e55a800a808703e4005403d8016154457b85ad08f2025a008c9350022002c2a886cb124a24842b8818d0566054c491803d07ea1afc20c8fa0807b249449088e5056500a6546800a8023080c01480108067002c2a885ad219a2bea014c0330052010c4984029801607340148044806707340198931007a30da021c00b124230dc44c88310b4e07342a88af70b5a020c2f78987071603fc220869f138900ce49080450daa22640198042808b002c2a885a9001210c401b8afb008a33da019c00b0aa216a400486cb007624a444f89230e1e0f0c388887113ad004610180110066012c029800b0aa21b2c49088f71f321b5444c889b106228244e8892307ea0ce4438819b15ca1afc49484e50816326a029c00b11ee1b541c0889a8097002c47b8f9913b500ce0198010807b226c50480dc80671b5444d8a0902de004a00ac00b130a113c57b40118406002c49885510af200240088015001624c4014d01f0249004600589310aa215e40048921002200562188037050208da009c241001500460058931024a287c005855d038641ba006c55f0017080c0058029002a004480f800c801724940058f9f126a004401484b118620052008c01500260bc40058d6b00a6004c05180ab007a02ac00882a105f6004c05180330156005437788c90daa226452b8f73125a00a400a86d511362824452876513ce055c77e90d500963f6a019c0ab0026028c496808d0b4a1b4c452889b13ce28240148015125a376c5c98032807b005449685a50da62294014889b1412279c6ed8aa5006743547ed4011801635ac008892d014a165c00a8013014600a40198927011600f4464408b814a004405580130146005436a8c991132295c490831d0116192c5534011925a029400980a30bee1824008892521ca226449089fd002a00a4496831d19ba38a44ad40118066249c008892d0026028c2fb85fd014a0054377802900161b5444c88a51146295c4f3885501563dcc490831d0116050c1ae8813137502ae0098924814b005400980a3125a02942d28925074e004c051892d0c1217dc2fe80a5002a00a42d286d3114a279c44c8a57124a1bbc490831d06ba168c4bc8de2807b00f463e40a5811a014e00980530145023600980a3125a17f404689308147) (q (ReplayFast.packedGroup 6 0x1442cf847505ae100405881a900ce1a44272863d065d01561f585dc80a33734028805480db0224542405185ae100426187f711ed003e1018935000a00ec0078dcd0b3e05cc36b889b114228243e780511262049443d89230dea0f5a028c0050b3e09443028051059a0a240cc81a280d700141c98851125101460e6805080cb004401984670366037481b8434801f001401d817306ae23dc6e6800f124e019415083bf0dde01ac498859b0c0a0b3404d8a89150a31f412b824502420cc452984a1096607d4536406b800a0b0c00a83d904fa0304036837480cb00ec47b8dcd00ca0156498860500a90196007817307b2100403380c1014a14fc1e181050151007616280b5104e00745228b1a80a321ec0114049802a2842022cb690126012201dc87b0076080c49a89810dea248a01fc6b30d56033201dc927126a080c06a809701ba015401bc5ef0c0a04044984023800a248447b80511245007e00289f91242232447b89290b3e01440d58017013e05647f1902109da089c5c3401b811a0f0a007c0bb01a90016101803b006e007c007801b01f20014084892511ee000c3918235049a008c1e1803f1a5500ee01b801f001e00ec00d403f861e05f201dc10901da03e406e8a45000e04bc20f83c3000a249c49288f7000600040728ffd09e2169c0324037803e003c00d8037021200147cf847f0121003e00281cf124a006c00f80f9001e0cfc0be803b01060f0a01dc037001e04c42558070801f007c00d80371f3e001446482af001e249c17a88f7005b1b5444c88a51136228452b87650f96277c3e7814701ca248c12885a71ab6121c6988777103a00b454e8cf8801f00dc07680051192052c36a859d1136228c00789df10aa249c54d85d9095612441bb83eb073d00de665801b806e007c01d801b000a249c49a8925072e034c498810911ee169c002839701a63ff408b8929186e2264452889b1062279c50487fb06ba3abc07d815d0226205406c8809085d00de0ba801b8076007c01f801b126a001449384b701a223dc01b81871261006e01f801f007601140688005124e24d447b84b700ee006c035893080ef001449380d111ee03b405e8169124624c42d382fc808b007c01d80d1000a249c49a88f7008a12a4035c5a700ed00fe01d801f00d624d401b80d1000a249c47b89310b4e3734368803f095224c43028fee80d724d401d801f01a2001449388f700d605ac01f8c37126101ae01d801f01a223dc00289270dde01142d38c7b0c0a3732022c005124e12a437780ed01ea24c40df822d125100ee00283af126a0114035801f067e001449384b700f6020c069893102fa0f0c0028927003e03b4157803b07ee23dc58685a7030901ee0028927096e01c6464814b000a249c00f8037055e24c447b85a717a61b641388ba91252226c272809513be2e3c488406b803e011419f82af026201ac041817d02e6001447b83c309a621ec0af406b855e00dc46488f71262169c36c88a5113622843e189df14121f3c6e685a7095218143dd87d10e2e0fb437880ab00f901160388005039e2494022801f02e60abc43d8131000a24d447b86ef0daa057c44c889b0932295c4ef8c5901da03d449480ff11ea250431e800718661cc2022c005129d009e05484c30a79007e00f82028047047c26080a90a7a106c263401f80f601ac011801f004e00e4071830f000224c447b8d8f1249009e01c811f017e01140718353092e131c24583c30982033c20f8026808b24840598f79000224c40148005124e047c492892904aa103436a8d2b15c222641878319029a20c457284e5055500e608f805301461d2a00fc07b00d6008c00f80ed01f2038c085834102f6100c67b80e301ea011457d83c3085a058200fcccb1f3e047c2dd80bf01e62e14071834302162aec01c801f0a69038e08f8ae502fa05c2059c1b70165008e002807b00d600040118927126213c4492402380f601ac01188c902f203e423a892105ea1b5444c892314ae1f8414583270df6194c3d382e30c7a13940f4853d01fa26ca011c6d5113224844fc82f51246278401140d388621004071811101a501ae035807b124224d407b811b11ee05dc4928571131a060c498417782ee001449384b7030f169c61b82fd1136248c5048ec10179046e07b8935124201ac0c389250ae2046c49887150da9061e03d83a51262001449384b7189600a207bc06b00e324d40028df1124d01ae07b807100f624d447b806b0ae2249449081831262125461b41838862022c2bd406b91ee37340358177806e24c2035c60507a201aa082c87b020903de07b8175800a28fa0b5c0ed05ae100417b811109a60f0a07bc0ed10f603da0b4c401032e022c34d411b8862046a07bc0f51242248c36a889f113101c607b807081670ba41c88cff162101c64928571124224d436a8071016503de07b8037126a21ec4988dcd0c0a068a07bc0f70ae200a207bc87b000a04140144023804624a203dc07b04050196866806480f701ec002812a80fb12a461f8ac280f703dc6658005012201ec03e812e82b7392c078403788620b4c0718281006d03de07b8005124e24d425486d5113628240ad883512460fd419c816b0a2e24c2055c803015502fe22880be82b7373405e892304b224d2095c003124903de516812b01ee16ec05d80071242) (ReplayFast.packedGroup 6 0xc946f4804d0091011e00283c100b5009600285ef019611f4537823f048a00946628c1f06e900ee002803b009e00b45428899114a228c45088550f9e00143228a5709d2166c4fe8a2d124e248421b8465095607046c98123065a1d5c404838d086608743038a6c807f0014322803e805b24c400582f500460014058800b00d20b3c010827d0676286200bc00d0016012c007c2f50045003610180050016003401a801701ca166c0078055124e047c1868053019640a4494400f801a232400b800500163e7c665803501ca166c3228927150a226c4ef88a10f9e011c44c89fd114a1d9452b811f00a60bd401688f7058643a4544809b001e0c3c5e98bc7093210e43948ba90bde04e45068680808f360c5174017800a002c00688c9006a000402389310b361b5c44c88a51136294c418876513be249c02a8921000a332c7cf813b05ea248c49481f5002d0156005811f08ba0ba40cd8b190215011e00280e50b361b4c44c8a5705ea248400286450ca6248a01ac00b0072047c08c816f1791006e0428686801b080c4648005008e002c00d8ccb023e052c006806109ca015449880d7016200d424484df072611ec62e4055800a2a1445188550a4a12ac493400d8016006c6658047001a24c406b8035093224a4493809d12410036002859b124e003449040358016047c03480b10069011e10188c90016006c66580191262047c02a843700ae0a1c03084e5000a18f42cd811f00a61b6413888a109321f3c39481451332011c6898acb11ed015e00280550016332c00c89310b361b64452876508ed0156002800b19960064498859b02961b644518929082a037c22b8ea4807f021412886868037006c01f404f9f3e002a01fcad90077332c005401b8016006401d801b040600fc498401b823e014c20a80df098a135c00d82848077006401d89310406015c00240198066002c0588018807700cc0058015003224c401d8933007f0bd400289290302248a01dc15313ca037a00cc11f00d203a407583290035005e20680a08017002c49a400f800a166c5448d3d050635944238d4e801700ec01f8203000a002c00c859b002e003c369889b1412013c06880ad00b1013e5048019001e013c49384b71d8202f4011404f802e05e423a800f059e026200cc0050032013a005c005002e0494498859b0da6108c028800b11421f3c44d8a09002e3b043e8849900a9014602588f6807f00ec101800f007e01440028a85113628247a58059817a01d4493405791ee015c4904051800a00fc00b8a85113628247a580dd18d6126481b813e807f001400b8045007e013e1c98931002e11d400782d7080202c462e81a90912138a01fc01708ea24c416b8401007d01160928930807f140c03380448033005c22e82e91632042c00c819b07f60f0c01f89308077003c01d8ad8808b2da40a0403b802e049401d80450932001410189311e06226c5048add1d820452022c017008a003a01dc017024a24c40078045093200ea022c13f0832320a01dc005040623dc2cd8a8f1871005e0188016806f001427586fb03021b44197889b1146192c4ef885500b210941e38e5c802f24d400b8202803f00cc0224017803e003c00b8037000a167c44e8926806f0544002859f0962097c61c86f5006e045200bc01f002e034447b4017801e00ec002859f16da12c41ab8921000a06ac00b859f0da6226c50488a50f8622644fc8c6b16762e6c1548227023a0c245c3403b91ee003c00f802900420054258803b145a312c0288930807700ec49a40458162055201dc203003e003c01d800f00e2013c002843706ae23dc781889b1412300c0028f031136282444c89fd13f2167c5b684b10e362cec34e8921000a06ac5cd82a90afe2acc08e838d06661fb44074035844a042c01a804480e3001400784b1002a008401490f700a224c42cd86051871014600282cf01a209f4039834b039500ee01d804f858a007405a8a45009d00ee20a804b00760044540802307ea04d201dc005096223dc4e08f02803f24d401d800f00a2080c1ab86d504b2228c42a801f11922874494892309ca13ac1fa8060803f1b544528765113228b400f4051800a003c01d8393040601c4493847b00a20b0c03b88d10c7622745a1808f0b361bd449888cb183a3e9415a40778962052c4948c59092210344148ae910a6248c50e83f509ca0182028c9270daa22944648051124101c600280bb0066005400784b100760e4c03882a1058600a46258931081201dc4688007053201ec09980b680f712c41ab86ef18d61d9c27588ab14ca1e5c52b8d63029e059a03bc005072624a42b3833f058602ec019827d08120dd4003817f008e02da038c6d5114a228c3b2885511920014019814b0f9224a449083eb013e288c104403b807624d2028c76502b500ee21b800f00a20a8401d8071000a12c410188c9124e23dc0a5859f1e0607f45d488991136228c4fe89df10aa2cc40404071807601444998927058602ec00382d521920cfa036c01105aa02e419e833f16021402028c00f086e00ec10188c9124e03c4490402788ae1054013403b88ae105400780278962080c464814b0daa3894451400f840624d401d800f1b9a0014028817308ea009c038806d126101c616b84010162058c581405180a201c4002893104a20b32038c0050dde)))) (q (q (ReplayFast.packedGroup 5 0x24d400a801109b6035c49888c9056622944f38d42802723240058011002a080c007815705960acc03f8ae1054a229412182530ab100460088013126a00e40a18abc8027232400a8203007a05241598ae1114a226c4f3876514122f3410d801305061aa2009c045002300f400a8011126a232415988a513ce004c0148df911ed004e007802b00250046101803d002a0864464400f801e232400880171262005412a81f6802f003c498800b000a0044464801502920bc41598899114a226c52b89e71412352c0538923223e24d4354832116c9004600583af00160014178800f1262166c00888c90846005436c889914ae352c1e289228023002c1d780050016003c17889310b3600a4369889911421f3c032800b000a0bc449886450b3624947fe801b11ed003e00583af1192005c49a8001002a055c15988a513ce003c47b90e1056622944f38d6b1a4e16ba007c8c9002e24d400080150566228c42a88a513ce226452b8157001e00a4008892909d614a483183eb21aa0d9411f825304c218f4070401191920acc45289e700521d940ab811f00220a8421b8415020604dc0fb81270486094c190800700de0b6200bc125000a002c17888c9002e00a400a8157043223dc2cf8b2700b9005e1d58014801f002c1d7800f126a0004464801512420c740968a14801f049400582f1001e28b200ac00b1249003e00780270079003e00587130ae100262358008801b0c3c2a6400b8062080c007800d02f211d40058f9f002a034417a80e5003223dc4918251002d0066002800d001e0b140688179006a002c665811f067e0a1c083822f0926024200bc0050b361bec322809b150a139445085410f9e32a200ac0050016003c7cf80e50b36248436b88a50f860db4007800b001a05e423a80351996149c04c88f6801f080c002800d0016047c029800f01a20b1400a866f002e3e7c19f828700c218f4272801d003200842878c27150a0f0439488a31142267c66585ef10aa1f3c1ba83e10272333447d4021858a02d41a38239057d00660058053006611bc58080190a1d00760b2804080330b1408f8053082a01b409b8006802f0054006800f0016001406888f70b362a147cf889911421f3c01f4015800a003400780d1001600540318930802b001400a82c501a2002c498892711ee03240628225199612ac2cf82f518ae248c01b8929003a02d455f8373057e08e43494015803224c2007c00d0016005c0078005001600ec17a8021059e00540168ccb0b3619bc7cf811f00a6249c490892309562a1444c88a31142294c4fc88550f9e07d402480250e52011c26f8af107ba00ba024c28b021a) (ReplayFast.packedGroup 4 0x1c0068005002a000c0b6800109e20ba4230859b0da6226c5048b270a76008c49180b500322744226839b072a17bc06d400b8016003400a821300510006003800b1262005c0958000802f005400e80170035007600585710037001c00a800312621c8c00d4017800e001439180031262005c2cf824d0ff604e40068009080211d405880e701de0ba424c806a803700340458269028100660068461076900264938007840600140068019000e133400a801f003a167c83e8c3700422264450838713fa295c3e78139027a0534004800d000a096c00c846b0c8a1cb4343868107d60f2c29d8e771a7d001e0068087000e007400a801f0846006c06e4021801a0064000911f018e017a00fc0190089006e61b81af126900661018005003a167c00c801b003e09445eb8014803f010c0064019800a007400a801921da006a00ec0510019006e83e800c802f002c006801712490066006801f1261005e10988f68027030c00640118226114a007c0050d3a1bd45598b88801b002c1d78017000a004c0088203002a003c49a811f056602bc5e488a51142166c12a85ef0196279c3e7835d0d0202a40064017800a005410180110026108c28c8044802700440098935002e232400a800f03ee08fc126825511ee24c406490bd01ae135c03c40178026)) (q (ReplayFast.packedGroup 3 0x19bc49189ff005223dc7fe8d6f06ba1d6c18784af104618f467c4003800e000a004c4f1001100365e98008800b166c002400b800e001400980150002166c36988a10f9e22944f380030cde24d400588f71ffa003c0068605070e004465c400d802a00043378ffd11ee00344948b27000e00240098005002a00042cd86d311421f3c44d8a09114a1f0c4f384f10006248c0ae80fb03423abc5df8d6f04920c5422c8449130604a40eb400f800a002400588f7126a0054000859b0da6226c50488a513ce22644fe84f1131a28ac822842118e62efc09e800e801b0014000859b0da6226c504800d09322c9c087400d8012) (q (ReplayFast.packedGroup 1 0xc3c0cd805311421f3c494800f0e521264006400f8bde032c34080a90a99001e0008015000a1b4c45289e70016000c6b5800918e6447c08f88a10f9e) (ReplayFast.packedGroup 0 0x2030002005400480030016047c0038255000a1b4c45289e706ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h44 h58 h59 h64 h74 h82 h94 h100 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1092,(R u100 Z2054 100),Z2766⟩,⟨⟨(R u65 Z427 65),Z3825,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1228,(R u37 Z2284 37),(R Z2881 u64 64)⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z3993,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,(R u94 Z1542 94),Z2414,(R u121 Z3132 121)⟩,⟨⟨Z808,Z4152,Z808,Z808⟩,(R u100 Z1749 100),(R Z2619 u59 59),Z3390⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3691,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1145 7),(R Z2112 u97 97),Z2790⟩,⟨⟨Z505,Z3862,Z505,Z505⟩,Z1341,Z2335,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z725 7),(R (R Z4017 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1563,(R (R Z2456 u44 44) u64 64),(R u94 Z3193 94)⟩,⟨Z918,(R u100 Z1855 100),Z2658,Z3452⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3746,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1183,(R (R Z2194 u44 44) u59 59),Z2808⟩,⟨⟨(R Z545 u67 67),Z3884,(R Z545 u67 67),(R Z545 u67 67)⟩,(R Z1393 u123 123),Z2358,(R u121 Z2973 121)⟩,⟨⟨Z764,Z4047,Z764,Z764⟩,Z1588,(R Z2486 u128 128),(R (R Z3258 u123 123) u128 128)⟩,⟨Z956,(R u101 Z1901 101),Z2686,Z3512⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3780,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1205,Z2256,Z2841⟩,⟨⟨Z599,Z3964,Z599,Z599⟩,Z1458,Z2379,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z785,Z4077,Z785,Z785⟩,(R (R Z1630 u30 30) u64 64),(R Z2562 u58 58),Z3335⟩,⟨Z1004,(R u101 Z1936 101),Z2722,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1102 u18 18) u30 30),(R Z2061 u103 103),Z2770⟩,⟨⟨(R u74 Z473 74),Z3829,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1235,(R u101 Z2304 101),(R Z2885 u64 64)⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z3997,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,(R u94 (R Z1549 u90 90) 94),Z2421,(R u121 Z3142 121)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4156,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R (R Z1763 u66 66) u97 97),(R Z2641 u123 123),Z3425⟩⟩,⟨⟨⟨Z261,Z3710,Z261,Z261⟩,Z1151,(R (R (R Z2141 u10 10) u44 44) u58 58),Z2794⟩,⟨⟨(R Z515 u3 3),Z3868,(R Z515 u3 3),(R Z515 u3 3)⟩,(R (R Z1365 u28 28) u59 59),Z2341,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z739 71),(R (R Z4026 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1568,(R (R Z2460 u44 44) u64 64),(R Z3205 u128 128)⟩,⟨Z924,(R u100 Z1861 100),Z2674,Z3469⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3754,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1189,Z2214,Z2815⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z3942 u26 26) u90 90),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1428,Z2365,(R u121 Z2978 121)⟩,⟨⟨Z770,Z4057,Z770,Z770⟩,Z1592,(R u57 Z2493 57),(R Z3263 u123 123)⟩,⟨(R Z966 u67 67),(R u37 Z1907 37),(R u100 Z2690 100),Z3528⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3787,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,Z2261,(R Z2855 u103 103)⟩,⟨⟨Z612,Z3974,Z612,Z612⟩,(R Z1472 u30 30),Z2385,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z794,Z4134,Z794,Z794⟩,(R u94 Z1634 94),(R (R Z2567 u18 18) u58 58),Z3351⟩,⟨Z1023,Z1957,(R u101 Z2738 101),Z3608⟩⟩⟩,⟨⟨⟨⟨Z153,Z3661,Z153,Z153⟩,(R u94 (R u82 Z1119 82) 94),(R u57 Z2074 57),Z2776⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z3835,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R u57 Z1253 57),(R u101 Z2316 101),(R Z2906 u128 128)⟩,⟨⟨(R u7 Z710 7),Z4001,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1554,(R Z2432 u103 103),(R u121 Z3150 121)⟩,⟨⟨(R u82 Z891 82),Z4160,(R u82 Z891 82),(R u82 Z891 82)⟩,(R u100 Z1799 100),(R Z2646 u123 123),Z3433⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3716,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1167 71),(R u74 Z2161 74),Z2798⟩,⟨⟨Z525,Z3876,Z525,Z525⟩,Z1372,Z2345,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z746 71),(R (R Z4030 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1574,Z2465,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z940 u3 3),(R u100 Z1867 100),Z2678,Z3483⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3759,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1195,(R Z2221 u123 123),(R Z2829 u39 39)⟩,⟨⟨(R u74 Z574 74),Z3952,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1438,Z2369,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z774,Z4061,Z774,Z774⟩,Z1598,(R u121 Z2516 121),Z3321⟩,⟨Z977,(R u37 Z1911 37),Z2695,Z3545⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1220,Z2265,Z2860⟩,⟨⟨Z635,Z3978,Z635,Z635⟩,(R u94 Z1528 94),Z2394,(R u57 Z3110 57)⟩,⟨⟨Z799,Z4138,Z799,Z799⟩,(R u94 Z1644 94),Z2588,Z3372⟩,⟨(R Z1049 u5 5),Z2031,Z2754,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3668,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R u7 Z1135 7),(R u121 Z2100 121),Z2783⟩,⟨⟨Z497,Z3858,Z497,Z497⟩,(R u121 Z1277 121),Z2329,(R Z2910 u128 128)⟩,⟨⟨(R u7 Z719 7),Z4011,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1558,Z2437,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z4165,(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,(R u100 Z1849 100),Z2651,Z3439⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3722,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u71 Z1174 71),Z2188,Z2804⟩,⟨⟨Z535,Z3880,Z535,Z535⟩,(R Z1389 u123 123),Z2349,(R u121 Z2942 121)⟩,⟨⟨Z758,Z4034,Z758,Z758⟩,Z1583,(R Z2482 u128 128),(R Z3237 u59 59)⟩,⟨Z948,(R u37 Z1885 37),Z2682,Z3505⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3764,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1199,Z2252,Z2834⟩,⟨⟨(R u74 Z583 74),Z3960,(R u74 Z583 74),(R u74 Z583 74)⟩,(R Z1442 u90 90),Z2373,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z778,Z4073,Z778,Z778⟩,Z1614,(R u121 Z2529 121),Z3327⟩,⟨(R (R Z996 u18 18) u28 28),(R u37 Z1915 37),(R u37 Z2710 37),Z3575⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z3820,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1224,(R u100 Z2269 100),Z2869⟩,⟨⟨Z656,Z3983,Z656,Z656⟩,(R u94 Z1535 94),(R Z2408 u39 39),(R u57 Z3117 57)⟩,⟨⟨Z803,Z4144,Z803,Z803⟩,Z1729,Z2613,Z3384⟩,⟨(R Z1072 u69 69),(R u100 Z2049 100),Z2760,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3635,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R Z1097 u18 18) u30 30),(R u100 Z2055 100),Z2767⟩,⟨⟨(R u65 Z431 65),Z3826,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1229,(R u37 Z2285 37),Z2882⟩,⟨⟨(R u94 Z681 94),Z3994,(R u94 Z681 94),(R u94 Z681 94)⟩,(R u94 Z1546 94),Z2415,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z823 1),Z4153,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z1750 100),Z2632,Z3395⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3696,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u7 Z1146 7),Z2117,Z2791⟩,⟨⟨Z509,Z3863,Z509,Z509⟩,Z1353,Z2336,(R u57 Z2926 57)⟩,⟨⟨Z728,(R (R Z4018 u26 26) u90 90),Z728,Z728⟩,Z1564,(R Z2457 u44 44),(R u94 Z3194 94)⟩,⟨Z919,(R u100 Z1857 100),Z2660,Z3456⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3750,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,(R (R Z2195 u44 44) u59 59),Z2810⟩,⟨⟨Z546,Z3886,Z546,Z546⟩,Z1425,Z2359,(R u121 Z2974 121)⟩,⟨⟨Z765,Z4048,Z765,Z765⟩,Z1589,(R Z2487 u128 128),(R (R Z3259 u123 123) u128 128)⟩,⟨Z958,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u100 Z2687 100),Z3515⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3783,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1206,(R u100 Z2257 100),Z2843⟩,⟨⟨Z602,Z3965,Z602,Z602⟩,(R Z1469 u30 30),Z2380,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z788,Z4078,Z788,Z788⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2563 u18 18) u58 58),Z3337⟩,⟨Z1005,(R u101 Z1937 101),(R u101 Z2729 101),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 Z1104 94),Z2064,Z2771⟩,⟨⟨(R u74 Z479 74),Z3830,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u57 Z1248 57),(R u101 Z2307 101),Z2886⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z3998,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,(R u94 (R Z1551 u90 90) 94),Z2424,(R u121 Z3143 121)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4157,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z1765,(R Z2642 u123 123),Z3427⟩⟩,⟨⟨⟨Z264,Z3712,Z264,Z264⟩,(R u71 Z1161 71),(R (R Z2142 u10 10) u58 58),Z2795⟩,⟨⟨(R Z519 u3 3),Z3873,(R Z519 u3 3),(R Z519 u3 3)⟩,(R (R Z1366 u28 28) u59 59),Z2342,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z740 71),(R (R Z4027 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1569,(R (R Z2461 u44 44) u64 64),Z3211⟩,⟨Z926,(R u100 Z1863 100),Z2675,Z3470⟩⟩,⟨⟨⟨Z334,Z3756,Z334,Z334⟩,Z1191,(R Z2217 u123 123),Z2817⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3944,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1429,Z2366,(R u121 Z2980 121)⟩,⟨⟨Z771,Z4058,Z771,Z771⟩,Z1594,(R u57 Z2497 57),Z3317⟩,⟨(R Z969 u67 67),(R u37 Z1908 37),Z2691,Z3534⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3789,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,Z2262,(R Z2856 u103 103)⟩,⟨⟨Z618,Z3975,Z618,Z618⟩,Z1473,Z2388,(R Z3104 u128 128)⟩,⟨⟨Z795,Z4135,Z795,Z795⟩,(R u94 Z1635 94),(R u82 Z2577 82),Z3352⟩,⟨Z1025,Z2011,(R u101 Z2742 101),Z3610⟩⟩⟩,⟨⟨⟨⟨Z155,Z3663,Z155,Z155⟩,(R u94 (R u82 Z1120 82) 94),(R u57 Z2076 57),Z2777⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z3837,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R u57 Z1254 57),(R u101 Z2317 101),(R Z2907 u128 128)⟩,⟨⟨(R u7 Z713 7),Z4008,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1555,(R Z2433 u103 103),Z3158⟩,⟨⟨(R u82 Z894 82),Z4162,(R u82 Z894 82),(R u82 Z894 82)⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2647,Z3434⟩⟩,⟨⟨⟨Z287,Z3718,Z287,Z287⟩,(R u71 Z1169 71),(R u74 Z2163 74),Z2799⟩,⟨⟨Z526,Z3877,Z526,Z526⟩,Z1373,Z2346,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z748 71),(R (R Z4031 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1577,Z2466,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z943 u3 3),(R u100 Z1868 100),(R u100 Z2679 100),Z3498⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3760,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,(R Z2222 u123 123),(R Z2830 u39 39)⟩,⟨⟨(R u74 Z575 74),Z3954,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1439,Z2370,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z775,Z4063,Z775,Z775⟩,Z1600,(R u121 Z2519 121),Z3322⟩,⟨(R (R Z992 u18 18) u28 28),(R u37 Z1912 37),Z2700,Z3550⟩⟩,⟨⟨⟨(R u1 Z401 1),Z3805,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1221,(R u100 Z2266 100),Z2862⟩,⟨⟨(R Z646 u69 69),Z3979,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1529 94),Z2401,(R u57 Z3111 57)⟩,⟨⟨Z800,Z4139,Z800,Z800⟩,(R u94 Z1646 94),Z2594,Z3373⟩,⟨Z1058,(R (R Z2033 u36 36) u39 39),Z2755,Z3615⟩⟩⟩,⟨⟨⟨⟨Z184,Z3670,Z184,Z184⟩,(R u7 Z1137 7),(R u121 Z2102 121),Z2784⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,(R u121 Z1279 121),Z2330,(R Z2911 u128 128)⟩,⟨⟨(R u7 Z720 7),Z4012,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1559,Z2439,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u100 Z1850 100),Z2652,Z3443⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3724,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),(R (R Z2191 u44 44) u59 59),Z2805⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,(R Z1390 u123 123),Z2351,(R u121 Z2943 121)⟩,⟨⟨Z759,Z4041,Z759,Z759⟩,Z1584,Z2483,Z3251⟩,⟨Z950,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u100 Z2683 100),Z3506⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3775,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,Z2253,Z2836⟩,⟨⟨(R u74 Z584 74),Z3961,(R u74 Z584 74),(R u74 Z584 74)⟩,(R Z1444 u90 90),Z2374,Z3093⟩,⟨⟨Z779,Z4074,Z779,Z779⟩,(R (R Z1627 u28 28) u30 30),(R u121 Z2532 121),Z3328⟩,⟨(R u82 Z997 82),(R u101 Z1932 101),(R u37 Z2712 37),Z3577⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z3821,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1225,Z2272,Z2872⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z3990,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,(R u94 Z1536 94),Z2409,(R u57 Z3118 57)⟩,⟨⟨Z804,Z4145,Z804,Z804⟩,Z1732,(R Z2615 u59 59),Z3385⟩,⟨(R Z1074 u69 69),(R u100 Z2050 100),Z2762,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1098 u18 18) u30 30),(R u100 Z2056 100),Z2768⟩,⟨⟨(R u74 Z467 74),Z3827,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1230,(R u37 Z2291 37),(R Z2883 u64 64)⟩,⟨⟨(R u94 (R u74 Z684 74) 94),Z3995,(R u94 (R u74 Z684 74) 94),(R u94 (R u74 Z684 74) 94)⟩,(R u94 (R Z1547 u90 90) 94),Z2418,(R u121 Z3137 121)⟩,⟨⟨(R Z833 u18 18),Z4154,(R Z833 u18 18),(R Z833 u18 18)⟩,(R u100 Z1752 100),Z2633,Z3401⟩⟩,⟨⟨⟨Z247,Z3707,Z247,Z247⟩,(R u7 Z1148 7),(R (R Z2138 u44 44) u58 58),Z2792⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,(R (R Z1363 u28 28) u59 59),Z2339,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z733 71),(R (R Z4019 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1565,(R (R Z2458 u44 44) u64 64),(R u94 Z3202 94)⟩,⟨Z921,(R u100 Z1859 100),Z2662,Z3458⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3752,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1186,Z2205,Z2811⟩,⟨⟨Z551,Z3939,Z551,Z551⟩,Z1426,Z2361,(R u121 Z2975 121)⟩,⟨⟨Z768,Z4050,Z768,Z768⟩,Z1590,Z2488,(R (R Z3260 u123 123) u128 128)⟩,⟨Z961,Z1905,Z2688,Z3519⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3784,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,(R u100 Z2258 100),Z2847⟩,⟨⟨Z605,Z3971,Z605,Z605⟩,(R Z1470 u30 30),Z2382,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨Z790,Z4132,Z790,Z790⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2565 u18 18) u58 58),Z3339⟩,⟨(R u82 Z1007 82),(R u101 Z1938 101),(R u101 Z2732 101),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 (R u82 Z1107 82) 94),(R u57 Z2067 57),Z2772⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z3832,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R u57 Z1250 57),(R u101 Z2310 101),Z2888⟩,⟨⟨Z705,(R (R Z3999 u26 26) u90 90),Z705,Z705⟩,(R u94 (R Z1552 u90 90) 94),Z2427,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z849 65),Z4158,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R Z2644 u123 123),Z3430⟩⟩,⟨⟨⟨Z267,Z3713,Z267,Z267⟩,(R u71 Z1163 71),(R (R (R Z2143 u10 10) u44 44) u58 58),Z2796⟩,⟨⟨Z522,Z3874,Z522,Z522⟩,(R Z1367 u59 59),Z2343,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z742 71),(R (R Z4028 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1571,Z2462,Z3225⟩,⟨Z932,(R u100 Z1865 100),(R u100 Z2676 100),Z3477⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3757,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1193,(R Z2219 u123 123),Z2821⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z3945,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1430,Z2367,(R Z2998 u90 90)⟩,⟨⟨Z772,Z4059,Z772,Z772⟩,Z1595,(R u57 Z2499 57),Z3318⟩,⟨Z970,(R u37 Z1909 37),(R u100 Z2692 100),Z3536⟩⟩,⟨⟨⟨Z386,Z3791,Z386,Z386⟩,Z1215,(R u100 Z2263 100),(R Z2858 u103 103)⟩,⟨⟨(R Z621 u5 5),Z3976,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1475 94),Z2389,Z3105⟩,⟨⟨Z797,Z4136,Z797,Z797⟩,Z1637,(R u82 Z2586 82),Z3353⟩,⟨Z1028,Z2025,Z2748,Z3612⟩⟩⟩,⟨⟨⟨⟨Z158,Z3665,Z158,Z158⟩,Z1129,(R u121 Z2093 121),Z2780⟩,⟨⟨Z493,Z3841,Z493,Z493⟩,(R u121 Z1274 121),(R u101 Z2320 101),Z2908⟩,⟨⟨(R u7 Z714 7),Z4009,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1556,(R Z2434 u103 103),Z3166⟩,⟨⟨(R u82 Z897 82),Z4163,(R u82 Z897 82),(R u82 Z897 82)⟩,(R u100 Z1845 100),Z2648,Z3436⟩⟩,⟨⟨⟨Z288,Z3719,Z288,Z288⟩,(R u71 Z1171 71),Z2164,Z2801⟩,⟨⟨Z529,Z3878,Z529,Z529⟩,Z1384,Z2347,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z749 71),(R (R Z4032 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1579,Z2468,(R (R Z3234 u59 59) u64 64)⟩,⟨Z945,(R u100 Z1869 100),Z2680,Z3501⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3762,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1197,Z2250,(R Z2832 u39 39)⟩,⟨⟨(R u74 Z576 74),Z3958,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1440,Z2371,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z776,Z4070,Z776,Z776⟩,Z1603,(R u121 Z2523 121),Z3324⟩,⟨(R (R Z994 u18 18) u28 28),(R u37 Z1913 37),(R u37 Z2703 37),Z3572⟩⟩,⟨⟨⟨(R Z410 u10 10),Z3806,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1222,(R u100 Z2267 100),Z2863⟩,⟨⟨(R Z647 u69 69),Z3980,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1530 94),(R Z2404 u39 39),(R u57 Z3112 57)⟩,⟨⟨Z801,Z4141,Z801,Z801⟩,(R Z1657 u128 128),Z2604,Z3375⟩,⟨Z1062,(R (R Z2034 u36 36) u39 39),Z2757,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z3689,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u7 Z1139 7),(R u121 Z2106 121),Z2786⟩,⟨⟨Z500,Z3860,Z500,Z500⟩,(R u121 Z1280 121),Z2332,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z722 7),Z4013,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1560,Z2444,(R (R Z3183 u30 30) u58 58)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u100 Z1853 100),Z2654,Z3446⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3733,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1177,(R Z2192 u44 44),Z2806⟩,⟨⟨(R Z540 u67 67),Z3882,(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1391 u123 123),Z2353,(R u121 Z2944 121)⟩,⟨⟨Z761,Z4042,Z761,Z761⟩,Z1585,(R Z2484 u128 128),Z3253⟩,⟨Z952,(R u101 Z1891 101),Z2684,Z3509⟩⟩,⟨⟨⟨Z360,Z3776,Z360,Z360⟩,Z1201,(R u100 Z2254 100),Z2837⟩,⟨⟨(R u74 Z588 74),(R (R Z3962 u26 26) u90 90),(R u74 Z588 74),(R u74 Z588 74)⟩,(R Z1446 u90 90),Z2375,Z3094⟩,⟨⟨Z780,Z4075,Z780,Z780⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2537 u97 97),Z3331⟩,⟨(R u82 Z999 82),(R u101 Z1933 101),(R u37 Z2716 37),Z3578⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z3823,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1226,Z2276,Z2875⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z3991,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,(R u94 Z1540 94),Z2411,(R u57 Z3123 57)⟩,⟨⟨Z805,Z4146,Z805,Z805⟩,(R (R Z1734 u33 33) u36 36),(R Z2616 u59 59),Z3386⟩,⟨Z1076,Z2051,Z2764,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3644,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R Z1099 u18 18),Z2057,Z2769⟩,⟨⟨(R u74 Z470 74),Z3828,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1231,Z2299,(R Z2884 u64 64)⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z3996,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,(R u94 (R Z1548 u90 90) 94),Z2420,(R u121 Z3138 121)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4155,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z1755,Z2639,Z3424⟩⟩,⟨⟨⟨Z258,Z3708,Z258,Z258⟩,(R u7 Z1149 7),(R (R (R Z2140 u10 10) u44 44) u58 58),Z2793⟩,⟨⟨(R Z514 u3 3),Z3866,(R Z514 u3 3),(R Z514 u3 3)⟩,(R (R Z1364 u28 28) u59 59),Z2340,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z736 71),(R (R Z4025 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1566,(R Z2459 u64 64),(R u94 Z3204 94)⟩,⟨Z922,(R u100 Z1860 100),Z2665,Z3467⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3753,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1187,Z2207,Z2813⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z3940,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1427,Z2362,(R u121 Z2977 121)⟩,⟨⟨Z769,Z4056,Z769,Z769⟩,Z1591,(R u57 Z2490 57),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z964 u67 67),(R u37 Z1906 37),(R u100 Z2689 100),Z3524⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3786,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,(R u100 Z2260 100),Z2850⟩,⟨⟨Z609,Z3972,Z609,Z609⟩,(R Z1471 u30 30),Z2383,(R Z3102 u123 123)⟩,⟨⟨Z791,Z4133,Z791,Z791⟩,(R u94 Z1633 94),(R (R Z2566 u18 18) u58 58),Z3341⟩,⟨Z1021,(R u101 Z1939 101),(R u101 Z2734 101),Z3596⟩⟩⟩,⟨⟨⟨⟨Z141,Z3651,Z141,Z141⟩,(R u94 (R u82 Z1113 82) 94),(R u57 Z2070 57),Z2773⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z3833,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,(R u57 Z1251 57),(R u101 Z2313 101),Z2889⟩,⟨⟨(R u7 Z707 7),Z4000,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1553,(R Z2430 u103 103),(R u121 Z3149 121)⟩,⟨⟨(R u65 Z853 65),Z4159,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R Z2645 u123 123),Z3432⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3715,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1165 71),(R u74 Z2158 74),Z2797⟩,⟨⟨Z523,Z3875,Z523,Z523⟩,Z1368,Z2344,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z745 71),(R (R Z4029 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1572,Z2463,Z3231⟩,⟨Z935,(R u100 Z1866 100),Z2677,Z3481⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3758,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1194,(R Z2220 u123 123),Z2824⟩,⟨⟨(R u74 Z573 74),Z3951,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1437,Z2368,Z3052⟩,⟨⟨Z773,Z4060,Z773,Z773⟩,Z1597,(R u57 Z2503 57),Z3319⟩,⟨Z976,(R u37 Z1910 37),(R u100 Z2693 100),Z3543⟩⟩,⟨⟨⟨Z387,Z3792,Z387,Z387⟩,Z1217,(R u100 Z2264 100),Z2859⟩,⟨⟨(R Z625 u5 5),Z3977,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1499,Z2392,(R u57 Z3106 57)⟩,⟨⟨Z798,Z4137,Z798,Z798⟩,(R u94 Z1643 94),(R u82 Z2587 82),Z3359⟩,⟨Z1032,Z2026,Z2753,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3666,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R u7 Z1132 7),(R u121 Z2096 121),Z2781⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,(R u121 Z1276 121),Z2325,(R Z2909 u128 128)⟩,⟨⟨(R u7 Z716 7),Z4010,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1557,Z2435,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u82 Z903 82),Z4164,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u100 Z1846 100),Z2649,Z3437⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3721,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u71 Z1172 71),Z2170,Z2802⟩,⟨⟨Z531,Z3879,Z531,Z531⟩,Z1388,Z2348,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z751 71),(R (R Z4033 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1580,Z2470,(R (R Z3236 u59 59) u64 64)⟩,⟨Z947,(R u100 Z1870 100),(R u100 Z2681 100),Z3503⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3763,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1198,(R u100 Z2251 100),Z2833⟩,⟨⟨Z579,Z3959,Z579,Z579⟩,(R Z1441 u90 90),Z2372,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z777,Z4071,Z777,Z777⟩,Z1606,(R u121 Z2525 121),Z3325⟩,⟨(R Z995 u28 28),(R u37 Z1914 37),(R u37 Z2706 37),Z3574⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z3816,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1223,Z2268,Z2866⟩,⟨⟨Z652,(R (R Z3981 u26 26) u90 90),Z652,Z652⟩,(R u94 Z1534 94),(R Z2406 u39 39),(R u57 Z3116 57)⟩,⟨⟨Z802,Z4143,Z802,Z802⟩,Z1712,Z2606,Z3382⟩,⟨(R Z1070 u69 69),(R u100 Z2048 100),Z2758,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z3690,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u7 Z1143 7),(R u121 Z2109 121),Z2788⟩,⟨⟨Z503,Z3861,Z503,Z503⟩,(R Z1282 u90 90),Z2333,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z723 7),Z4016,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1562,Z2450,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z917,(R u100 Z1854 100),Z2656,Z3449⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3742,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1182,(R (R Z2193 u44 44) u59 59),Z2807⟩,⟨⟨(R Z541 u67 67),Z3883,(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1392 u123 123),Z2356,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z762,Z4046,Z762,Z762⟩,Z1586,(R Z2485 u128 128),Z3257⟩,⟨Z954,(R u101 Z1892 101),(R u100 Z2685 100),Z3510⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3778,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1202,Z2255,Z2839⟩,⟨⟨Z597,Z3963,Z597,Z597⟩,Z1447,Z2377,Z3098⟩,⟨⟨Z782,Z4076,Z782,Z782⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2541,Z3333⟩,⟨Z1001,(R u101 Z1934 101),(R u37 Z2719 37),Z3579⟩⟩,⟨⟨⟨(R u65 Z424 65),Z3824,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1227,(R u37 Z2278 37),(R Z2880 u64 64)⟩,⟨⟨(R (R Z677 u10 10) u30 30),Z3992,(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,(R u94 Z1541 94),Z2412,(R u57 Z3124 57)⟩,⟨⟨Z806,Z4151,Z806,Z806⟩,(R (R Z1735 u33 33) u36 36),(R Z2618 u59 59),Z3388⟩,⟨Z1080,Z2053,Z2765,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
