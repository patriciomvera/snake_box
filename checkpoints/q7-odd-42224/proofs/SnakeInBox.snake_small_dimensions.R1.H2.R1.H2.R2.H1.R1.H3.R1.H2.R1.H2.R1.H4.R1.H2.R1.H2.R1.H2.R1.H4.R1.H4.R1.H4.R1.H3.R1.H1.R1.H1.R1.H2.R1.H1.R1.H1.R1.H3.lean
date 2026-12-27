import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2483662 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 53328528744465) (lf 116561655005256) (lf 53328528744465) (lf 53328528744465)) (lf 35738289045536) (lf 140202699612319)) (node (node (lf 95117487743109) (lf 3342673) (lf 95117487743109) (lf 95117487743109)) (lf 15637815463) (lf 7969930299079227113608) (lf 57731273498697)) (node (node (lf 46730922074131) (lf 100065759117336) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 132505178579089) (lf 130307497500845)) (node (node (lf 120409073885339) (lf 17047126142) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637226) (lf 6376087579) (lf 138553767657652))) (node (node (node (lf 1409359877) (lf 3277077) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 15435874383) (lf 123705863905425) (lf 123705863905425)) (lf 680003) (lf 141302345490653)) (node (node (lf 647199) (lf 3211631) (lf 647199) (lf 647199)) (lf 129204361732267) (lf 1925327) (lf 16175145161)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (lf 11879702701) (lf 51132995625029) (lf 110620845065368920025317422)) (node (node (lf 414347110381682700) (lf 105565599039546) (lf 414347110381682700) (lf 414347110381682700)) (lf 139101174472885) (lf 68725987057741) (lf 8389492828))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93469629776035) (lf 125358687682646) (lf 93469629776035) (lf 93469629776035)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 5435957257) (lf 12214255623) (lf 5435957257) (lf 5435957257)) (lf 216197523944275980) (lf 14027432077) (lf 62129722712165)) (node (node (lf 84023517546408279781031942) (lf 138548935098396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959873587) (lf 51682885648406) (lf 62129856946225)) (node (node (lf 4228128799) (lf 12885549120) (lf 4228128799) (lf 4228128799)) (lf 69823350956087) (lf 123709890928845) (lf 141304358756543))) (node (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (node (lf 15369281669) (lf 139653412798566) (lf 15369281669) (lf 15369281669)) (lf 8486430125394151096454) (lf 61029808365639)) (node (node (lf 1204243) (lf 14362001415) (lf 1204243) (lf 1204243)) (lf 8707709976289488486540) (lf 1958095) (lf 110016382146554406048989228)) (node (node (lf 13745371906056) (lf 139649520484396) (lf 13745371906056) (lf 13745371906056)) (lf 12282405017) (lf 119311441666201) (lf 9445818464107209818288)) (node (node (lf 12819095703) (lf 14228676692) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 53332690001951) (lf 141303419248833)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326217) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87046200935750735069642768) (lf 126457259802696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738289045536) (lf 9371950412022486253726)) (node (node (lf 95118293049477) (lf 3195229) (lf 95118293049477) (lf 95118293049477)) (lf 1908901) (lf 8560262142083443753096) (lf 7584161893)) (node (node (lf 46730922074117) (lf 13087473688) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715651750) (lf 132506252353681) (lf 9298226494919463764140)) (node (node (lf 120409073868947) (lf 13087719478) (lf 120409073868947) (lf 120409073868947)) (lf 104466155389082) (lf 14967070875) (lf 8389615675))) (node (node (node (lf 2483134469) (lf 3326231) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 16912449615) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1613893) (lf 123709890961617)) (node (node (lf 1302673) (lf 3342703) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 1053962173398220994) (lf 7315742819)) (node (node (lf 7822230218758660702340) (lf 105563585773596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16174686383) (lf 50583239802948) (lf 140203907735787)) (node (node (lf 121506572230797) (lf 12482895930) (lf 121506572230797) (lf 121506572230797)) (lf 103915996946589) (lf 51132995575837) (lf 16980484285))) (node (node (node (lf 319495) (lf 3195179) (lf 319495) (lf 319495)) (node (lf 1315075282931302404) (lf 139652339056726) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 125908377182341) (lf 59930162520133)) (node (node (lf 2951695242168969035784) (lf 12885426183) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 486413501586505740) (lf 15906611405) (lf 59930565189677)) (node (node (lf 118209782161559) (lf 102266124582956) (lf 118209782161559) (lf 118209782161559)) (lf 3959840787) (lf 122609976533143) (lf 508967238281003088)) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 123709890863261) (lf 140754602934462))) (node (node (node (lf 110511187370117) (lf 3211591) (lf 110511187370117) (lf 110511187370117)) (lf 56628540137507) (lf 40136939708425) (lf 468430992672604198)) (node (node (lf 5570207763) (lf 15301640199) (lf 5570207763) (lf 5570207763)) (lf 3288719403) (lf 53331750395921) (lf 139104396091627)) (node (node (lf 7969714099905612644488) (lf 1474627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953493657) (lf 123709622395033) (lf 1007699)) (node (node (lf 18144022470681) (lf 15033983072) (lf 18144022470681) (lf 18144022470681)) (lf 105015911309487) (lf 69825364418591) (lf 1157564758318907584)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 14227767375) (lf 123705863954589) (lf 123705863954589)) (lf 12953575585) (lf 53332689952801)) (node (node (lf 918820095555379332) (lf 3162463) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438747504683) (lf 876623) (lf 132506789404901)) (node (node (lf 86321931657363) (lf 116558433779736) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446959) (lf 5839167571) (lf 69826572574827)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (lf 103916399665325) (lf 68725987057755) (lf 8255266875))) (node (node (node (lf 4630814725) (lf 3326235) (lf 4630814725) (lf 4630814725)) (node (lf 3422855203) (lf 117661971955796) (lf 3422855203) (lf 3422855203)) (lf 55530236715013) (lf 9445746397716005191888)) (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 7315529805) (lf 8255299691)) (node (node (lf 47830433718291) (lf 10469629980) (lf 47830433718291) (lf 47830433718291)) (lf 16174686381) (lf 50583239688212) (lf 140203773485287)) (node (node (lf 8117288054694580748428) (lf 123157785346106) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298010295745849426076) (lf 105181121531399715726917660) (lf 69827243663455))) (node (node (node (lf 1368199) (lf 3178801) (lf 1368199) (lf 1368199)) (node (lf 12148056227) (lf 138553498501216) (lf 12148056227) (lf 12148056227)) (lf 8412670172895966150788) (lf 59930162274341)) (node (node (lf 14026940557) (lf 1105987) (lf 14026940557) (lf 14026940557)) (lf 130303739125925) (lf 1695823) (lf 62129722662957)) (node (node (lf 7895918115861830975622) (lf 11543371820) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30239992635415) (lf 118761685827734) (lf 508966138500743216)) (node (node (lf 3468267126628559306774) (lf 138551351017536) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 69823216672815) (lf 139103053652125) (lf 141304359002337))) (node (node (node (lf 13490069641) (lf 3162443) (lf 13490069641) (lf 13490069641)) (lf 10847144912193109417990) (lf 57729796874249) (lf 130857454854310)) (node (node (lf 5570256915) (lf 16107233392) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 62128917192721) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 1695924) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 1008925627771322520) (lf 679987)) (node (node (lf 53330676293663) (lf 16107044931) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866527) (lf 123710025195735) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 123705863938201) (lf 15033172047) (lf 123705863938201) (lf 123705863938201)) (lf 9445602264933595480224) (lf 53332622934048)) (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 1679555) (lf 15638257865)) (node (node (lf 117108525670547) (lf 126454038577176) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446929) (lf 5839151123) (lf 69826572574767)) (node (node (lf 144131132739452940) (lf 126456051843126) (lf 144131132739452940) (lf 144131132739452940)) (lf 139100906021037) (lf 68725718605853) (lf 68727664902236))) (node (node (node (lf 10000375941) (lf 3178789) (lf 10000375941) (lf 10000375941)) (node (lf 6644129827) (lf 131955623329876) (lf 6644129827) (lf 6644129827)) (lf 97926681079912863791333380) (lf 9445746397715736690848)) (node (node (lf 1187857) (lf 11543085063) (lf 1187857) (lf 1187857)) (lf 59926403964965) (lf 7315628109) (lf 15906726059)) (node (node (lf 30238650327059) (lf 123155772080156) (lf 30238650327059) (lf 30238650327059)) (lf 12953460881) (lf 52232641470535) (lf 9372026984762365821102)) (node (node (lf 8117414157133615890572) (lf 139650460008506) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356244511) (lf 123709890977949) (lf 69827176546366))) (node (node (node (lf 40133852209157) (lf 3326257) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185285) (lf 138553766936676) (lf 11611185285) (lf 11611185285)) (lf 98531217785703672605851654) (lf 486445941139210276)) (node (node (lf 11879587985) (lf 1105999) (lf 11879587985) (lf 11879587985)) (lf 130304812884109) (lf 909391) (lf 68726792429645)) (node (node (lf 13745439023113) (lf 123156845821996) (lf 13745439023113) (lf 13745439023113)) (lf 30239925518358) (lf 119311441764553) (lf 132507057660081)) (node (node (lf 14966595743) (lf 1695811) (lf 14966595743) (lf 14966595743)) (lf 106115691405487) (lf 53332690034775) (lf 141304358772929))) (node (node (node (lf 24740957888517) (lf 3293515) (lf 24740957888517) (lf 24740957888517)) (lf 15503581351) (lf 468418346611163144) (lf 130857387475110)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 102815008792731) (lf 15302295652) (lf 102815008792731) (lf 102815008792731)) (lf 549471593488007194) (lf 8255152219) (lf 2072757)) (node (node (lf 35736342732817) (lf 17046683715) (lf 35736342732817) (lf 35736342732817)) (lf 9371810785588483047582) (lf 123710025162911) (lf 3260675))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 117661166649416) (lf 53330676293657) (lf 53330676293657)) (lf 4362584112) (lf 140202699579551)) (node (node (lf 95118293082253) (lf 3227987) (lf 95118293082253) (lf 95118293082253)) (lf 1368201) (lf 8560226109437932765320) (lf 7584161895)) (node (node (lf 46731190509587) (lf 102264782405656) (lf 46731190509587) (lf 46731190509587)) (lf 12819226791) (lf 132506252353737) (lf 139104127393965)) (node (node (lf 102815008776339) (lf 102266795671606) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637210) (lf 4501428942933745877018) (lf 8523849851))) (node (node (node (lf 2483101701) (lf 3211543) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 15436734566) (lf 123708011454617) (lf 123708011454617)) (lf 811075) (lf 123710025212065)) (node (node (lf 647215) (lf 3244399) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 1794243) (lf 1080992019110461640)) (node (node (lf 117108525670533) (lf 12080873500) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783085) (lf 51132995624981) (lf 110621361578709332567638062)) (node (node (lf 414348759850450956) (lf 12482797626) (lf 414348759850450956) (lf 414348759850450956)) (lf 106115557073053) (lf 53332555702301) (lf 17249050861))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 117111478853765) (lf 7181492323)) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (lf 486415151055323172) (lf 14832738501) (lf 68727060930667)) (node (node (lf 87421443301523) (lf 139648446742556) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 47834259308566) (lf 62129856913457)) (node (node (lf 6375612447) (lf 13893107776) (lf 6375612447) (lf 6375612447)) (lf 69823350956079) (lf 139103322218709) (lf 140203773386943))) (node (node (node (lf 9731907717) (lf 3178821) (lf 9731907717) (lf 9731907717)) (node (lf 99517413499013) (lf 138554572243056) (lf 99517413499013) (lf 99517413499013)) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 1543675923) (lf 14362402902) (lf 1543675923) (lf 1543675923)) (lf 8707709974640019669132) (lf 1712209) (lf 110016824881924623630434348)) (node (node (lf 17593863946248) (lf 12215287862) (lf 17593863946248) (lf 17593863946248)) (lf 1581239) (lf 123709622493385) (lf 9445818464106941382832)) (node (node (lf 14966579351) (lf 14362001475) (lf 14966579351) (lf 14966579351)) (lf 140200686117047) (lf 69825498701855) (lf 1157564759124345056)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 131954818023496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362469408) (lf 1843297)) (node (node (lf 112710479093893) (lf 3244381) (lf 112710479093893) (lf 112710479093893)) (lf 1908873) (lf 647245) (lf 62129454227529)) (node (node (lf 46731190509573) (lf 109961363914776) (lf 46731190509573) (lf 46731190509573)) (lf 1450033) (lf 8265082710607389065360) (lf 9298240007367613317292)) (node (node (lf 981871590655615122) (lf 109963377180726) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187757) (lf 122060556427418) (lf 8523833451))) (node (node (node (lf 4630618117) (lf 3195163) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 16913129596) (lf 1335331) (lf 1335331)) (lf 55530505183301) (lf 141302345474265)) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 1679437) (lf 8255283307)) (node (node (lf 7822230220957885309060) (lf 10469531676) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132504104607919) (lf 50583239802900) (lf 140203907735783)) (node (node (lf 121506840682637) (lf 13893058618) (lf 121506840682637) (lf 121506840682637)) (lf 139100905971885) (lf 68725718556701) (lf 139104127525053))) (node (node (node (lf 581639) (lf 3260715) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 125359358771296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8412670172896167502018) (lf 59930162520101)) (node (node (lf 9731940489) (lf 12886007872) (lf 9731940489) (lf 9731940489)) (lf 486415151055273996) (lf 14832738445) (lf 68726792478765)) (node (node (lf 118209782145171) (lf 105564659515436) (lf 118209782145171) (lf 118209782145171)) (lf 11289668611578869858322) (lf 122060287959238) (lf 508967238281003056)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 139103322218653) (lf 1153061708313116862))) (node (node (node (lf 13490004101) (lf 3227975) (lf 13490004101) (lf 13490004101)) (lf 56628540203047) (lf 57729796874309) (lf 495452590436827174)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 1269787) (lf 1597620) (lf 1269787) (lf 1269787)) (lf 1482905) (lf 1008925627905638600) (lf 1007667)) (node (node (lf 35736342749213) (lf 15301640259) (lf 35736342749213) (lf 35736342749213)) (lf 105015911309471) (lf 105784551419033653416149022) (lf 1157563658807279808)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 14228774996) (lf 123705863954585) (lf 123705863954585)) (lf 17248559295) (lf 53332555735073)) (node (node (lf 918828891648401540) (lf 3211615) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438613270563) (lf 876635) (lf 15638257893)) (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 6107603027) (lf 62129856929839)) (node (node (lf 18143888236565) (lf 117659958689846) (lf 18143888236565) (lf 18143888236565)) (lf 103916399665309) (lf 53332555816989) (lf 8255135803))) (node (node (node (lf 2508919334607006007301) (lf 3178785) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (lf 55531042086981) (lf 8302034753247350751392)) (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 6241755205) (lf 7449960491)) (node (node (lf 30238650343447) (lf 13892812828) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766673) (lf 14832804037) (lf 140203773485231)) (node (node (lf 8117414157133615939732) (lf 125356808634426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 105181121517887267174711324) (lf 69827243663423))) (node (node (node (lf 1630343) (lf 3211569) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 139653010145376) (lf 15369281699) (lf 15369281699)) (lf 1630279) (lf 486445941139456068)) (node (node (lf 10805715081) (lf 13422362631) (lf 10805715081) (lf 10805715081)) (lf 103915460059277) (lf 663631) (lf 68727060930637)) (node (node (lf 7896026205551489900678) (lf 13892943916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307581975) (lf 999917878962077846) (lf 132507192107217)) (node (node (lf 10805829787) (lf 139650862661696) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 9298167940976811344076) (lf 141304359002305))) (node (node (node (lf 13490135177) (lf 3195211) (lf 13490135177) (lf 13490135177)) (lf 11745419427) (lf 468418346611163204) (lf 1071984270166769830)) (node (node (lf 3025491222364862709779) (lf 16912449543) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243499) (lf 101553310987325458780586000) (lf 139104396091621)) (node (node (lf 10404224882845128286226) (lf 14228553812) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638576115755) (lf 1794139) (lf 67076786634802)) (node (node (lf 18143888220177) (lf 16107724912) (lf 18143888220177) (lf 18143888220177)) (lf 140200551833775) (lf 140202833862875) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 106113677893777) (lf 15034081376) (lf 106113677893777) (lf 106113677893777)) (lf 1597507) (lf 53332622835744)) (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (lf 10994736881380318609451) (lf 1794253) (lf 132506789388489)) (node (node (lf 86321931657349) (lf 131951596797976) (lf 86321931657349) (lf 86321931657349)) (lf 11215908654132681342992) (lf 6107586579) (lf 69826438324327)) (node (node (lf 3394345040695296950284) (lf 131953610063926) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 139100906021021) (lf 53332555767885) (lf 8389607532))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 3615787041520735256611) (lf 138552693194836) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 117111747322053) (lf 9445746396616225063072)) (node (node (lf 2214731789) (lf 11543830572) (lf 2214731789) (lf 2214731789)) (lf 26941055082509) (lf 6241755149) (lf 16040943787)) (node (node (lf 47832446984211) (lf 125354795368476) (lf 47832446984211) (lf 47832446984211)) (lf 16174817457) (lf 47834326425623) (lf 9372022478413690945710)) (node (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 139103053766869) (lf 69827176415294))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369347237) (lf 139653278580836) (lf 15369347237) (lf 15369347237)) (lf 98531217821735768159698950) (lf 1062977070777794724)) (node (node (lf 14027071633) (lf 1695879) (lf 14027071633) (lf 14027071633)) (lf 6936768500368374268044) (lf 1712335) (lf 68726792429613)) (node (node (lf 18143619768329) (lf 125355869110316) (lf 18143619768329) (lf 18143619768329)) (lf 34088551759894) (lf 119311441764505) (lf 9445818464107210014928)) (node (node (lf 10671579287) (lf 1597519) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 69825498701915) (lf 141304224686305))) (node (node (node (lf 9887797112474236461060) (lf 3342667) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15503646887) (lf 468418346611146760) (lf 1908841)) (node (node (lf 84672462880915) (lf 85772107743256) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 114912724066449) (lf 139104396091565)) (node (node (lf 120407194837147) (lf 15436513382) (lf 120407194837147) (lf 120407194837147)) (lf 4501284809600976371738) (lf 6241869851) (lf 1876181)) (node (node (lf 53328528777233) (lf 17047249022) (lf 53328528777233) (lf 53328528777233)) (lf 9371806279240076607646) (lf 140202833862815) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 123158724870216) (lf 53330676293649) (lf 53330676293649)) (lf 4362584096) (lf 8265145767599913156766)) (node (node (lf 112710479126669) (lf 3277139) (lf 112710479126669) (lf 112710479126669)) (lf 1908903) (lf 8560262138234951729288) (lf 62129454243913)) (node (node (lf 15944596496389) (lf 105563317338136) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 123709085524113) (lf 9298240007368016167084)) (node (node (lf 120407194820755) (lf 105565330604086) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844155546) (lf 14967087323) (lf 8389615723))) (node (node (node (lf 4630585349) (lf 3227927) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 16107044943) (lf 123708011454609) (lf 123708011454609)) (lf 1614019) (lf 123710025113761)) (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 1925315) (lf 1925227)) (node (node (lf 117110136348821) (lf 100066027552796) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849709) (lf 46734814781461) (lf 110621361574202983892762670)) (node (node (lf 88521223397517) (lf 13087752250) (lf 88521223397517) (lf 88521223397517)) (lf 139101174472877) (lf 68725987057693) (lf 17249050845))) (node (node (node (lf 73735) (lf 3309863) (lf 73735) (lf 73735)) (node (lf 55528357404707) (lf 131955757547606) (lf 55528357404707) (lf 55528357404707)) (lf 125907571875973) (lf 6913024035)) (node (node (lf 5436088337) (lf 12482723847) (lf 5436088337) (lf 5436088337)) (lf 3984712917445207425036) (lf 15906480325) (lf 62129722712109)) (node (node (lf 118207768879251) (lf 12081004588) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 51682885550102) (lf 62129856716849)) (node (node (lf 2080595991) (lf 116561118134336) (lf 2080595991) (lf 2080595991)) (lf 69823350956063) (lf 123709890928797) (lf 140754603065566))) (node (node (node (lf 110510650499205) (lf 3195205) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (lf 1646665) (lf 495453140528414790)) (node (node (lf 1812111379) (lf 15033171975) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 53331750395977) (lf 110016824868412175078228012)) (node (node (lf 17593863929864) (lf 12483723322) (lf 17593863929864) (lf 17593863929864)) (lf 1499289) (lf 123709622493337) (lf 9445818463007429755056)) (node (node (lf 14966841503) (lf 14362894422) (lf 14966841503) (lf 14966841503)) (lf 140200686117039) (lf 69825364451415) (lf 1157564759124345024)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 138551887888456) (lf 88521357631641) (lf 88521357631641)) (lf 12953575613) (lf 53332690051153)) (node (node (lf 112711552835717) (lf 3277149) (lf 112711552835717) (lf 112711552835717)) (lf 1044931881714614408) (lf 745549) (lf 7047258185)) (node (node (lf 10182728842672787832836) (lf 10201194520) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416622125) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 981886983952629915) (lf 12214460470) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187741) (lf 1810525) (lf 8523833435))) (node (node (node (lf 2483200005) (lf 3244315) (lf 2483200005) (lf 2483200005)) (node (lf 2617548835) (lf 17046683727) (lf 2617548835) (lf 2617548835)) (lf 55531042054213) (lf 123709622460577)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 5436448837) (lf 7315742763)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 12953460909) (lf 46734747664404) (lf 132507192058031)) (node (node (lf 121506572181645) (lf 116560715481146) (lf 121506572181645) (lf 121506572181645)) (lf 139100905971869) (lf 68725718491165) (lf 1153060608667254972))) (node (node (node (lf 1122439) (lf 3309867) (lf 1122439) (lf 1122439)) (node (lf 1315106069726666756) (lf 126458870415456) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 7822338331541218279556) (lf 55531981545509)) (node (node (lf 10805715085) (lf 548871) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 15906480269) (lf 68727060930661)) (node (node (lf 118209782210711) (lf 11543273516) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 999917878962077846) (lf 508967238280806448)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (lf 69823216705583) (lf 139103053717709) (lf 140203706269886))) (node (node (node (lf 10268844169) (lf 3293511) (lf 10268844169) (lf 10268844169)) (lf 10846928735012479320070) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 3422740499) (lf 15435874311) (lf 3422740499) (lf 3422740499)) (lf 4228259887) (lf 53331750363153) (lf 139104127639781)) (node (node (lf 32437673631771) (lf 13423247432) (lf 32437673631771) (lf 32437673631771)) (lf 1581209) (lf 1008925627905638552) (lf 811091)) (node (node (lf 35736342749209) (lf 15302418532) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866551) (lf 105785658228184424664121374) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 123708011454623) (lf 14362001487) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744801) (lf 53332622934096)) (node (node (lf 139271) (lf 3244383) (lf 139271) (lf 139271)) (lf 58827831877675) (lf 12175328519692063703106) (lf 132506789404873)) (node (node (lf 117108257235091) (lf 123155503644696) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 5704933395) (lf 69826572574823)) (node (node (lf 51129505521691) (lf 123157516910646) (lf 51129505521691) (lf 51129505521691)) (lf 139100906021045) (lf 68725718605909) (lf 2072701))) (node (node (node (lf 10000343173) (lf 3211553) (lf 10000343173) (lf 10000343173)) (node (lf 3422871587) (lf 125358553464916) (lf 3422871587) (lf 3422871587)) (lf 55531042021381) (lf 9445746397716005191840)) (node (node (lf 1695903) (lf 10469212167) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 7315497029) (lf 4501501009324950700074)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607917) (lf 990910679573102740) (lf 140203773452463)) (node (node (lf 8117414157133615939724) (lf 131953878499386) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356244535) (lf 123709890978005) (lf 69826438225983))) (node (node (node (lf 1122313) (lf 3260721) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 126459138850916) (lf 99517413499043) (lf 99517413499043)) (lf 56630687899719) (lf 486445941139456036)) (node (node (lf 11879456905) (lf 13422878792) (lf 11879456905) (lf 11879456905)) (lf 130304812884139) (lf 647239) (lf 68727060930605)) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (lf 34088551858214) (lf 122060220711062) (lf 141303419347177)) (node (node (lf 10805829783) (lf 13422362691) (lf 10805829783) (lf 10805829783)) (lf 96114251527134608856825886) (lf 8265136760400524181660) (lf 141304358904033))) (node (node (node (lf 7379382255801213173892) (lf 3244363) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15503515811) (lf 360328107062231048) (lf 127558852591782)) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 101553901283135817486237712) (lf 132507057823949)) (node (node (lf 10404368998033204142098) (lf 14362771542) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 549473243359494186) (lf 6376104027) (lf 2072805)) (node (node (lf 35736342732825) (lf 16912449603) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833759) (lf 123710025195679) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938193) (lf 15301640271) (lf 123705863938193) (lf 123705863938193)) (lf 565315) (lf 53332488618016)) (node (node (lf 253959) (lf 3178861) (lf 253959) (lf 253959)) (lf 10994736881380318601250) (lf 1925325) (lf 16175145189)) (node (node (lf 99516339658901) (lf 138548666662936) (lf 99516339658901) (lf 99516339658901)) (lf 11216124835161333678124) (lf 102157552558725185994768402) (lf 69826438324271)) (node (node (lf 414348759850500116) (lf 138550679928886) (lf 414348759850500116) (lf 414348759850500116)) (lf 106115557138605) (lf 68725987057749) (lf 8389607516))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 139652204838996) (lf 11476967587) (lf 11476967587)) (lf 125907840344261) (lf 6913040483)) (node (node (lf 2214731785) (lf 1474567) (lf 2214731785) (lf 2214731785)) (lf 59926672416805) (lf 14832771277) (lf 130857723322538)) (node (node (lf 47832447049751) (lf 126454307012636) (lf 47832447049751) (lf 47832447049751)) (lf 16174686353) (lf 52232641372183) (lf 1974385)) (node (node (lf 2214846491) (lf 13087801408) (lf 2214846491) (lf 2214846491)) (lf 35738356211759) (lf 121510733455517) (lf 69826371108926))) (node (node (node (lf 9739988966106397196292) (lf 3211583) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 131956831289446) (lf 12148056197) (lf 12148056197)) (lf 127008023060679) (lf 1892455)) (node (node (lf 14027202705) (lf 14227767303) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486564) (lf 1695943) (lf 59930162339885)) (node (node (lf 18143619751945) (lf 131952938975276) (lf 18143619751945) (lf 18143619751945)) (lf 104465886920854) (lf 123709622509769) (lf 9445818464107210014896)) (node (node (lf 12819095707) (lf 1695939) (lf 12819095707) (lf 12819095707)) (lf 140200686117051) (lf 53332690034719) (lf 141304224686273))) (node (node (node (lf 9887797121270329483268) (lf 3178833) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486322024707295297670) (lf 128107668906183) (lf 62129454243941)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 132506252353741) (lf 132507057627309)) (node (node (lf 102814874558611) (lf 16107602032) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 6376087635) (lf 1876149)) (node (node (lf 53330676293661) (lf 13422420040) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 140202699612375) (lf 3293443))))) (node (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 125357748158536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738289045536) (lf 9371954918371161129118)) (node (node (lf 112711552868493) (lf 3178845) (lf 112711552868493) (lf 112711552868493)) (lf 1351817) (lf 8560262142083443769480) (lf 7047274569)) (node (node (lf 46731190542357) (lf 10201096216) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 132505178546321) (lf 8855504637150434525356)) (node (node (lf 120409073901723) (lf 12214362166) (lf 120409073901723) (lf 120409073901723)) (lf 103366643761306) (lf 14832853147) (lf 8389615707))) (node (node (node (lf 1409392645) (lf 3277079) (lf 1409392645) (lf 1409392645)) (node (lf 7084274890716363292816) (lf 16107823216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1630403) (lf 141302345490593)) (node (node (lf 1187975) (lf 3309935) (lf 1187975) (lf 1187975)) (lf 129205167038635) (lf 1925339) (lf 7449976939)) (node (node (lf 7822230220957885309074) (lf 102265050841116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460911) (lf 51132995510293) (lf 132507192090855)) (node (node (lf 86322065875085) (lf 109963645616186) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472861) (lf 68725718556749) (lf 16980484317))) (node (node (node (lf 188423) (lf 3326247) (lf 188423) (lf 188423)) (node (lf 55528357404677) (lf 138552827412566) (lf 55528357404677) (lf 55528357404677)) (lf 117111747289221) (lf 1876069)) (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (lf 486415151055323148) (lf 13758931085) (lf 68726792478821)) (node (node (lf 118208171548823) (lf 100067101294636) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 122610110881943) (lf 62129722499121)) (node (node (lf 4228112411) (lf 117660629778496) (lf 4228112411) (lf 4228112411)) (lf 34638576148527) (lf 139103322218701) (lf 140754603065534))) (node (node (node (lf 10268778629) (lf 3227973) (lf 10268778629) (lf 10268778629)) (node (lf 30239724199971) (lf 139654889193596) (lf 30239724199971) (lf 30239724199971)) (lf 44535120453701) (lf 495453140528414758)) (node (node (lf 3422724115) (lf 15033491552) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 14563942553) (lf 12886376512) (lf 14563942553) (lf 14563942553)) (lf 1581237) (lf 119311307448473) (lf 1007715)) (node (node (lf 1318945) (lf 15033172035) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 52232909938719) (lf 1157564759124213952)))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 139651399532616) (lf 106113677910173) (lf 106113677910173)) (lf 12953575601) (lf 53332690051105)) (node (node (lf 112711552966797) (lf 3342685) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 745551) (lf 7584161865)) (node (node (lf 10182981046450943836164) (lf 13892780056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 62125695688749) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 981886983952621714) (lf 13893025846) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472891) (lf 53332555817045) (lf 8523833403))) (node (node (node (lf 4630683653) (lf 3277083) (lf 4630683653) (lf 4630683653)) (node (lf 2885984291) (lf 17047347326) (lf 2885984291) (lf 2885984291)) (lf 46734143692805) (lf 141302345441441)) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (lf 837765199746654370) (lf 6241787981) (lf 7449960547)) (node (node (lf 30238247673875) (lf 109961632350236) (lf 30238247673875) (lf 30238247673875)) (lf 11879686289) (lf 414377900465750036) (lf 140203907735727)) (node (node (lf 6936696433977169445004) (lf 117660227125306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905906333) (lf 105180088500219139439820828) (lf 2089087))) (node (node (node (lf 1237127) (lf 3326251) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 131956428636256) (lf 11611185315) (lf 11611185315)) (lf 8412634141899923931268) (lf 57731139018789)) (node (node (lf 11879456909) (lf 1597447) (lf 11879456909) (lf 11879456909)) (lf 130304007577771) (lf 8707854109071898083468) (lf 62129722662989)) (node (node (lf 6715326495144419672198) (lf 13087637548) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307680279) (lf 122060287959190) (lf 508967238012370992)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (lf 69823216705567) (lf 121510330736797) (lf 141304359002353))) (node (node (node (lf 110511187435657) (lf 3342663) (lf 110511187435657) (lf 110511187435657)) (lf 10847144907794593103878) (lf 57729259970569) (lf 130857454854342)) (node (node (lf 5570224147) (lf 16107044871) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 62127843385361) (lf 130307900350637)) (node (node (lf 32437539397651) (lf 1474639) (lf 32437539397651) (lf 32437539397651)) (lf 105565331554456) (lf 977398781112287384) (lf 811059)) (node (node (lf 53328528793625) (lf 15435874371) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866543) (lf 105785658223678075989245982) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 14362992726) (lf 88521223381137) (lf 88521223381137)) (lf 12953559201) (lf 436900847076114464)) (node (node (lf 253969) (lf 3277151) (lf 253969) (lf 253969)) (lf 10994520702001000833058) (lf 1695949) (lf 16175145191)) (node (node (lf 99516339626131) (lf 125354526933016) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672337) (lf 6107619411) (lf 62129856897071)) (node (node (lf 51129505521685) (lf 125356540198966) (lf 51129505521685) (lf 51129505521685)) (lf 103916399599773) (lf 51133398294557) (lf 68727732019293))) (node (node (node (lf 13221568645) (lf 3277089) (lf 13221568645) (lf 13221568645)) (node (lf 6644097059) (lf 126458065109076) (lf 6644097059) (lf 6644097059)) (lf 97926090784102505085681668) (lf 9445746397716005126304)) (node (node (lf 927837191354318982) (lf 10470088732) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926672416811) (lf 5167947789) (lf 16040960235)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833297) (lf 1761367) (lf 8855513644349823500462)) (node (node (lf 8117414155484147122316) (lf 138550948364346) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356244527) (lf 139103322218715) (lf 69827176546398))) (node (node (node (lf 13745036271621) (lf 3309873) (lf 13745036271621) (lf 13745036271621)) (node (lf 12148121765) (lf 131956697071716) (lf 12148121765) (lf 12148121765)) (lf 98530627489893313900199942) (lf 468429893160960036)) (node (node (lf 14026940553) (lf 1695751) (lf 14026940553) (lf 14026940553)) (lf 130303739125901) (lf 778319) (lf 62129722466349)) (node (node (lf 18143619768341) (lf 117659287601196) (lf 18143619768341) (lf 18143619768341)) (lf 34088551858198) (lf 123709622509781) (lf 132507057856721)) (node (node (lf 12819112095) (lf 13423370312) (lf 12819112095) (lf 12819112095)) (lf 96114251522628260181950494) (lf 1826911) (lf 141304358904001))) (node (node (node (lf 1155085) (lf 3260747) (lf 1155085) (lf 1155085)) (lf 12282355879) (lf 468414498119122952) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 17046683655) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 101553901350691461298487312) (lf 132507057823917)) (node (node (lf 10404369013426501148690) (lf 15033860192) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 549473243359494170) (lf 6241869907) (lf 2072789)) (node (node (lf 53328528777241) (lf 16913031292) (lf 53328528777241) (lf 53328528777241)) (lf 7084410014100092207262) (lf 140202833862871) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 123708011454621) (lf 15302516836) (lf 123708011454621) (lf 123708011454621)) (lf 581699) (lf 123710025212113)) (node (node (lf 385055) (lf 3309933) (lf 385055) (lf 385055)) (lf 102816082665643) (lf 1794255) (lf 15638241481)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (lf 11216124826914795126800) (lf 1744981) (lf 69826438291503)) (node (node (lf 414348759850500108) (lf 139650191573046) (lf 414348759850500108) (lf 414348759850500108)) (lf 106115557138589) (lf 53332555767837) (lf 68727664902236))) (node (node (node (lf 13221798021) (lf 3326245) (lf 13221798021) (lf 13221798021)) (node (lf 11476983971) (lf 123159664394326) (lf 11476983971) (lf 11476983971)) (lf 112713432342661) (lf 7181475939)) (node (node (lf 3288473609) (lf 1474695) (lf 3288473609) (lf 3288473609)) (lf 59926672416781) (lf 15906513101) (lf 1941613)) (node (node (lf 84023517438318590189256710) (lf 131951865233436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607889) (lf 51682885648454) (lf 62129856946257)) (node (node (lf 2214846487) (lf 109964048269376) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 139103053766813) (lf 141304358887615))) (node (node (node (lf 9740205138888510980100) (lf 3277119) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 138553901154406) (lf 15369412773) (lf 15369412773)) (lf 7896134315035445444742) (lf 61029942616135)) (node (node (lf 7674638256168252833928) (lf 14228185172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 1827023) (lf 68726792233005)) (node (node (lf 17593863946260) (lf 138550008840236) (lf 17593863946260) (lf 17593863946260)) (lf 1499317) (lf 123709622509721) (lf 8892402629997261095088)) (node (node (lf 14966579355) (lf 14227767363) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 69825498701911) (lf 141304224555201))) (node (node (node (lf 86321394720901) (lf 3211601) (lf 86321394720901) (lf 86321394720901)) (lf 1450151) (lf 8560262142083443769540) (lf 7047274597)) (node (node (lf 15944596496403) (lf 12080840728) (lf 15944596496403) (lf 15944596496403)) (lf 12819226795) (lf 123709085556881) (lf 139104127590605)) (node (node (lf 120407060603027) (lf 16912908412) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 8255168603) (lf 1745077)) (node (node (lf 35736342700049) (lf 13893173320) (lf 35736342700049) (lf 35736342700049)) (lf 35738356162593) (lf 122610245099679) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154a1eac3d51692029240bc8a5102d2ffe121828c97fb177c5d74bfb8992174a5fcc4530905161e2c3838297ef020c0d74bdb8dfa1d825ebcbd717b51146212845094130ecc20c49a5934a28244934bf58d2a1cac3b14bf380e2037a5f8c12d06b12fbe22e854a97db1b343d04beb83c203ea5f4c7690f3114963b685250cad2f9e0a2854e97cb096c32d4be38e1a1d8a5f0c58d17812f7e26184c90cb52f7627084dd0ced2f6e3b1876509921adc2544bd98b0a152a545c4c3097a11fa1f0c70d15150f7e1f083df016d2f5e212842708fd2b5e19c8ad697ab0fcc1fa80b697a701b406f4bd189c2136c3b14bcf8f3a2f363b48528979714442a14bc98db61b5452b4bc7894e174a5e2c4eb0ea12f0e36a87a097831e0c3ce48c7918e02da5dfc12d177b175c2a74bbb8d760ac25dcc24f05460b6a5dbc24f04ea0a8c1204bb582fa06ca5d9c2790e5a19c25d8c5170bb214fa5d7c7830f751fb645687ed0011219e4558866975b1b345d5c59d0f412ea61d98354974f0bac1aa4ba5826e05825d1c12f02c1201e455880697431cac3374b9f9732299a5cec789173716943ce4b998ef2260243dc87b09292e5e3be8a5a972b1adc3b14b9389da11e2574c78915d12e4635d875e890b01cc2424b8f88ba19ba5c6c7690a552e2e099812f0fed2db62168b6c971313ac23d4b87826e0d5a5c2c4550cd12e0e1998323016d2a0618d8a8101492e060fb861c96ff0c542054813902602925bec45516f718f43324b7983be063a5bbc1fd08152dd6288852a96e713ac30e487590ea12525b8c1f508092dbe288852896db18f43294b6b885a1a2c32c4b698406057a568cad10cad2d9e2168ad496cb167c5b1c42d0a612d8607e81b896bf023c0dc4b5d86761d9243bc88d0ff712543fd887696b7023c1724b5985fa08fc1594b578f3e2d563b3865496a70e6415382e296a31b545474b4f808e01241ac4b4d8caa1d9c3cd4b4b814a0f5c5a4c817114a217a5a3c6cd0f352d160ec8b4381b202da5a0c6e90eb52cfe393866e967b079c2024b3b8782100a59cc329016d2cde3508764966b0cfc19580b690e3141c05b47ef8fde21c424a4b338c7a1952598c35706aa04ec13582690fed2cbe45787f0965b0c64595c4f10ea12ca6231869908bd2c9e3c1879a964b02fc05e840896471a9c3578652964314442a04b1f88ee03042394b1d8f1e0dd258dc76b0f752c661e58356962f1dac3ce4b15960a02dc589c17907d60e0a582c29f16092c4638a8748961f11742aa4b0d82fa03ea585c87309292c261a083b506ed2c1e1c88382960b0fa41c04b0387de0fc405b4b018fa22bfe2fb87c895bb0f6456e4afd8bbe1eea57dc1d315e30e0c1c381d715e12be628185690c752bde1f283e7016d2bd615182dc95e70ecc1c14af185fe02da577c72b0f8d2bb622e855095d71e0c574c6db0f352b9e3c4879c95cb167c0d14ae38c7a19fc32b4ae1803a1094213848495bf0b6c16e84cd01212b761ed80b695b70bec0eb80b695b3136c26e848695af0c9c05b4ad58a2214b2569c45d0ce920ae457882a95a31db42964acf959e0cb419889ce959f252c19d895c959b167c2984849915e2122565c36b15930db44b349e193c20072563c8df142602da562c9a5118e0072425c82f114a212a561c33b0eb92b063bc8abf8efe28ea55ec33b0ec52aee1e587ba95731c5c3878ab7814a12544098ab5915e21ca559c59f156307f430c4aa78d2619c254fc1db01f2053a54ec1f508152a2e2eb87b6950f07742c54a098b9216e425440d781ae1f143958a090cfe281c3be896c931716ac3ce40d792da2a5c50687c5153e262c06b87c8934f14443f9c5ab0a55097e052805f102222b440140d781ae0d9c4df40d78e5e1cac50483b31516269c1aa826904d609941ab873d11aa27f44ea88d3080a100c54381bf0616030c05288130fe61fc412f828d01ae0dac4858075025e007c004425f8486097c503863d154d035e146836b01ae242c3b28a9d155f1afc54cc58d0f41269e46a89ff134d2a2e386872b14121cbc39e88d513fe1a74503863d0cca199c1358a8b134f1dac1a089a707e22a6405b4aa181060b9254cc79d15422a62545c3b313fa27544698357155e2a2c202840308ae06fc061881b90de2006052880110352abe1d989fd11a62a1e1ab8405037e2a1a556c5a50c312aae11f827c955309941464a9f952e28343e2872f153e1f22553c6db0ca92a9617282e1047a0aca551c20308092a862c688d513fe16742d58a05125e29ec54d4a9f87c626fc1f689a70f1227fc46a83f5016e25b41d9879d0b1a2a741b0890a953b10140f38203140a2a6e284863695331dfc5004a978ef225b254ac1fd08091fde00480a50fe222bc40947f580121fdc3fa4a93815202ac1fb4a91801212543fa88ab10e92a3e3c4879a951b142419e876295171b6c31e867f0caa194c3cd87a1048e09143b587850f0e12cc1ab8495027621ec3ffc00910021ffa544c3310eb92a1e1aa8403080a09ac542c0c31507029418f8a81902222b44284a7f872e0dfc1704a7d8faa1f2253dc21d042202da53cc72f0f8d29de2168528894b129400e4a758ede0d52539c1370a8529c613587170ccd29be09e85e1077e29b62a0877106ad168e27385a30c3929ae5358a550d06295a535c6890cfe2972534c3150805) (ReplayFast.packedGroup 6 0x330e65d85ea9983108420e852c997f07b41dc8404997b07b40e6815e9977144c2ba852a9973144c2c785db0b052cbe2888515165e050265bc1c103861eea105c833041532d626c84d70f6d32ce21084230ee50f3e3c785e3079d31de3a8874b09ce31da1e6c78f079a32c638c87b8995f14b421a87f0995b327c32c843310f132ae386867099531b3c43a4ca787761eea604c6bf1811329638a87b6994703dc0944ca18c361d143de4c9f8d8218fc32a4c9d8a26163c2954c9b8e221b043a543cf879e1eea64cc429099d253e008894e992f0eec5b84c958bae1502649c5970a553246132812d06b9317e4e18c5e915700444554c8f808e01140b04c8d88a61c343374c8b87860f143fe4c8989ea1fbc43e4c6192e23182643c6b70e6d321610181f51271320e4c7801b002200644654c81820e167c2954c7f885a195a63ec7ff18f7163c2cd887a98f313b42728c6898ef1c4443c4c758ffa31ce435845898e318f43344ac580222b12637c1dd03ca162a636c3a518d71bec3d64c698bb6178c55b4c678a2a04bc0794c6580322292631c5150a55318600d8019002222ba62fc01b0032004445d4c5d8b0205d2425c17510960a6262dc6d116d5316605288a70e41315e09081b898ab139c55b4ac58036006456248ab80360064455494f8036253a629c5d70f9120b6416817498a310bc298481b89aa206c22d4c4f862a1d42626c39701060b6a625c9e7143223943fb4b298a121f5431d4b0b86221b0c55b4afb8a121f543b24aa1872e2a82555c783175e1014201879d038615d42f580c313f7200444d49f78e621af24f9cc01003127b607b838285a30b5c168804093d326241c149e587da0e024ebc06301bd0c8e1c583230666275a4f0c63f0ee527762ed85df10f61fec40a87ff13b719043b941438286060c07d49d795ba02dc0bc8384937b1e843cd85990b5a1e1443a49898312128a4b5ca1305460a9c008894f803222da496c29f054612a405b424b8fda1fd441c88750db2092a484c9c3054e00444e182a3054e006445d48f1815e2bea00ec8f1003923e6473896a91bf23d44a748cf91662422465c8c3125922ee46588ce915f22fc45748b791be2782456c8e3115922ae45b88aa914b23ac452489991f22262448c8bb1121222646a888891b71374594488391b2220a430c04310c1109e02984268837234420d488580a22aaa231c4dd08c5117e26e845e88c3137423044a991b6221222dc4d508b5116626a845888af135422b445b883e116a22cc41f08b1115e20f84568037006c2544011802212a200cc019095100764f9801c92d727a400e494f93ee0072484c909003924b64c4801c919f26f400e48af92d60072456c9e5003922ae496801c914b27b400e489993f60072448c94f003922264eb801c910b277400e488393b60072430c8cf0039128e251801c884f109c00e441b8836007224cc49900391096212801c90b3218442c484f90c2213a423c861108d20fe430883e90632184418482990c220a2407c861101d20264308808892b226424a40a591320292004c899001121b644c886c8ff322943fc451d91561472421c8ab108520ee455883a904b22ac412481f9156207a435c8ab10d521e64578b0a8fe322bc3f84865915e222242dc8af10c92076457881c901b22bc4064811915a204240cc8ad11211476441851c902b221428e449590f212521a5c85b0695029640c80a49023204405247fd902a0292004c7fd00111fe63fc800897af2f445eb4b8b808e2e2a42ac4d910a92bee05a8afa84bf011412f4be58d262f924d2c9ab13492d4e3788b52989319fc5994b29884e2ca258cc341163109b6024826c84df01241374271809209c228ec4210a391c8e26c872289eb134c27a4439883a10e2390c4d90e411c9626c87248bdf135c2f745eb89ae17aa2f6c4d70bd910de20e843680bf011402f405d808a017222dc04b08b51166025845888af012c22b44f389a613ca27bc4d309ed05060238140827f011c09f4bb38d2e2eca623c3ed0f992d1626f8b44889b10942264075809a01d2286c4db0a19142e26d850a8a1f136c2874151809e05420a7c04f029d054e027815295570bf4555473789c21cda13ec05104f9181e26f860688971094225444f884a113a39cc4e10e71182626f86088c0b137c3024463884e118a22fc42708bd1cee270873a88c3109c2304bbb86022eea54fc04f153d31165c6879c988717dc31a4c418a2204dc2a0448588ba121240bc81701492cbe0048b2f104530fe38687cc987b09e41844ab58bd6125455a8892987722bc01887f18fe2002261cc7150f7130de15282dc986b1c343334c338bae1f32618c59d0f312b6e216847281b3036456d4c2f8bee140c2ae8630985b05f41c14325866e0c9405b4c2b853e0e02614c2a30701309e1528240984b16745734873865e02da42ac4950e4221cc45788a0906f215445288369847175c2a54c21809e01441ae4c1f8e5e1d82463c9ab118d30761cb8c0098371f543e34c198e521f1a60bc7830f3d2c561cb8b1481ab03540204c158dee196a609c69d0ec930461ee87ca981f17a42f28ab6981b14942944c0b8bae1852604c70d0e9120ce41980a4840f02941038833902222b44194c078dee2f92602c0ab01520fea601c28b090130061538380969310a45b7455388ba)) (q (ReplayFast.packedGroup 6 0x39561d385d10f59394e1d289449c331a1438a8e1898e31a046384e518f061ee263fc6810c7a31fa727c4ed040a1872726c39702fa06da5c2c6810c7a2e126ddce131b75392e2158431152139262ef8afd0ed214fa723c7830f6d39161f687c69c870a5435a4e4187661f2271fc5b90b1538f62d287a09a7f34fc2a14e3b865e2a820a8c6d5164d03e607c81509c7311745c783e10a9538de1e1871f0f7138d635f8b269c671e0c61c47f3820e1fca718c4c508a138be4e2831512a938b642c887a9c570bfc1584e2987ca29e2713cce51026178c3dd4e258c7a19f432a4e2389c2137c3e24e21892e136c26e8b9b08fd387e62a87450d69387640b882f156e05d43c8837682a3076c0a84567823e159c29a4e1b8be61f225cdc03708a124ce3c18b9a915724cc4554e1988aa177c33287670f6d2d0e1e087ba83a7074c5a146778d32117433b430385fe0c0c1204e178032006c21388ad0bee15542a5855f029d30de3758c369c2b2e343cc4e138f0a1b1c3cd4e118a5a383e3b686529c1b1dbc32a45938b26176c30c4e0b89d6185269cc63f1a7137063e987c88b3316646e04e09885a2b423f6c7ed10c610da703c72b0ce1381642187fc9c070bbc17586669c031a5c5d04aef8f9e2bba6fbc21b1bed37fe3938b8e9bfb1c9c3384dfb88a6364a6fcc33116b537de10780b69beb15642a5487197ea37a44384df38ef225926f8c36712c937be05f80c10ea137b60ca815e8d231a445d04db59b6a1e6a6f5c5f70faa1f126e2cde11bd61e743d087850dbe37126f5c5910b4236e26f4c72b0f8a07943e34de7818202f430d4de582f6162a6f1c6a10ec52fa6038848296172fa42944851877a0efc400881110a22c2c2c885a11b6221ec18f8de18f0a1b2c3cd4b0b902221443ce87a10f0a1e1c5858ab70dbe0c7a6efc203081537763668b269bb7168455b4dd986322c2e3698b0a9baf224c2f64dd586b219a409684530aa1374e09b84550a861dc41ac4dd18b3a18626e7c7710a85373609b81629b9705846e4c10102121fc26e3c4ad156d37166e08db89b8716446e0c7870f3936fe2d08dbd8da61e826ddc79d0f3612e42c888749b73100c2058d79077a081455b4db78bc2176455b4d638bae358a6dac7670ca536966d286529b670f0c1e28ab69b5f1b0c6d74db186222c2c55b8daf8f0a1e6a6d6c7190e222ada6d5c1f7155936a6342845508f1369e33e871516f52df638a8b7c9b4b1d9c3cf4da38852194a6d0c72b0cf1367e26184509b3b18443a74d9b98721d9c3324d998e8a31543c587b89b2f2044405807a9b2b13ac30d4d8b8f16362a6c9c5110a7d364658d83549b1f0f0c188840899531b046544d8d8e2a30e43de878b18d1362e3c68ab69b131db43324d878f1a1eda62ac4f118a9361609b8b870ee215026c1c4530a893606368874a9aff177c30a412b820e2d92093c127001a04aa6beca71171535ee0fb815e9ac7358c3e24d79877e35de0f884049aeb0c0c18287c69ae30bf46b84d73985a30a446f4d71847e0ac259cc33d167135be22b8d6d90d621d26b5c76b0f7135a628b85191521179e43a85e70ff91fde09a81310fed359e1a183450fe12f6e21b885b10090cde19b850117b530663ea83ed1831359639987c69ac71c343324d618bbe1eda646c53f191a1eda6afc6530eda14a2356c37701d60dd41bb86ad02ea20c443d4d5d8b2a1e721d1c923074625126adc9250242232a6acc6af0ee52ae63a8874b09e2139c55c4d578b562f026aac3b30f95354e2ce879c9a4f28646934d51940a117451f4d4f810606e26a6c1bf039a18620dec3b9037a10126a5c121022e22da4edc34713b50d261a48d498a2a1dca6a3c789131506f60de83769a8b0bbc42a4d438c7e194a6a0c341026633ea69fc76d0cd134f639487c49a77045c09088829a7321d432087f49a6f22d44958ab6996321e46728cb1156d34d6099815e9a670d046974d3187961ee2697c3cb06f51b86370889f892a227a696c5130a511c7638e87b89a5723dc4fc8ab69a5323bc4f88ab69a4f23944f38ab69a4b07fc2054d2394ae292c3ea8a5a9a4307bc099816290ef1c443dc439f90ee16ba1cec39f073a248268fc1c506ed347649c8117024223e268dc5a71a331b4c3cc4d17818a1d4268ac4d309ae1852689c421083a14a2688cb4f1181343e26984d90e9134366478cc1156d342e4a888b9129a2ada684ca1d13d623a455b4d0780b60592682c1ff0ff9340e3b487910f26332443d4d0183da101267fc77d14b133f604784ce99f70f241ab4cad993e32b467cc6cf10f133de450872499eb28ac00d80110032237a679c5d70f75253e509894e98cb1bfc6324cf198be1be44e74cef89fa18da676c6fb0e0633b237fc6f30dfe33b6513801b0022006400e4c6594ae287c37c801b00223192675c97d0de625e2674c5030c6d339e4a287030de23182672c3d307a2204a671c1fb0c3931de3a88c7709e2204a670ccbb0a56337e66485b099bb32cc1a0898699b7163c30c4cd9808e01140b14cd78fa21f3c5274cd589a613643a74cd3895e12b42984cd190f61fbc3ff8863199f0d1c4ed8438999b134c26b861a9997139c2cd8614999314ac259852c8b631fec44685b0910f32ec4088817110e225c2f5851115aa14ac25985b0998f1fc44204cc58a2605c42cb8cbb0b05) (ReplayFast.packedGroup 6 0x12e42ba8cb701862ada5d4c1e70c6d2b660568a2709b6137c27087d50ec21f2c1858ad889532b7c5d484a89d13081440044a9944e19ec34e86970d42287c51189ff0952263c31e89d911ae13447098d791d1216442d08db910f621e47018893114220043918205018e199430d84550bdd3a266bc8e130c7a276446b84d10f421e7472786d90f0e2adc7018db89c4716746edc42d179d12a63aa879d0b3a12a25d4c60b15be1e541fe80ad144e136c27087af0fce1d8434e8331143e2bac4a94adf815a289c26d84e113860cec3b087d70fc21f745178a1b14561e0c37fcd530dfd26ae12c8e888dff3adc509462b8a7619a2167c55b0a9502d62168658815b289c315849f0dfe37e416786bf015a26ac4b88391016926ae4d5898f0dee287c75a8a230cfe18f415a86bf13b2134424f84a1092e31243cd876b0f121e1c3c281430ca61e8401884b30fde20e4124826917520e024d5c6bf0f361d5624f84a109be125c27087890f06050c6238a2e815b289c315849f0dfe37e435f80ad0f361e0c7118a2e89531dfc50940ad944e18ac24f86ff1bf20b3c4b887550dee0cc435f80ad016b2a3c4d540ad84ae127c05a80ad07220b6c2548adf001a062c6ed44a9943e1afc26e84db0efe02245098e311bb605f425482750506288c241868113fd376e1c8838691570c4c55b462b944e2f444a984a1092e1c24515862b13861afc24f84a109be125c2708b270f3628bc3c48143188e22ac4c74c1190f20c34189881297f71ebc1fc42cf859e2f463bc8970859f1afc51384a109be125c2708a2b1d660b3c4a987090c56270c4558ebf131d22ae34e89d911ae134426d84e111560c2c18683130ec62c9c3d0879b1bc228bc3c387d5143635e46ed48ab967628bc4558ad98766100a455c4df09c21f32315c62b0d3a0cec5e8462b8d7e1f5c3f08a2f14361e0c3bd8c3114250b563be8970859f3ae45138a2b0d7e0b3c6088bd105aa1f5c75e42d5859e2f4416a82d71d660a8c75b86f71426287c31e86bf09ba136c33f86810ca627fc2148ad9090601cc4b88a1314561afc24f84a1092e2fec3ea862f0c5628bc75d8c170b5622aa5fdc90f142628ac35f849f016a02b4250849714362fec1148c311d761da464088aa982328ac51386f7143e3acc75c86bf0eaa3b044c78c11138619ec31e82b5144e276426884df09c21a844ff865308561e6c5938e130ed61e1c517887b0f9621641d98355080a100c17580c3063d304635f87551d7a137c2708c109d870d1409783589d83137c2708ebf988e3af25eec69704f62f7275cca2b1446289c35f86971d723af65938a2e9d7706d40dc817d024212a275cc4dd17413ade3bf89709d673acc5154eb58d2e2f72751c3411d453ace4d587891d393ac62e885bf00353abe27587489d5b072c0af4eab8a2229ca754cda7194a114c6114bbf977e1eea181c397060630a2439c2e105b61afc12186548607005418182fb1d5207744394ea985460e5c1c34303854600541cb824f189a0e1c18181dd016d3a9e4be8c3912f53a960d981b7019a024a751c3cb06a92f1e24e8bc698c704046314ea187b20e1274fcd690cc93a7635f879a9d370ecc5d74e998e521d8274bc68d1d2b10b47084e93830206d2748c59d0a613a3e19d84189d1b1ba43d64e8b86ce258a744c08905c93a1e3dd82f90f6d3a1605288a69d030f647404e838efe258a740c2ab0701142e3b0875d0d42142a73fcbb5133939f6144875c9cf70a7c16d4e7983020e0a73bc6b9070139d603f81b8976b1de44b1411382260e4c10c8bb49ce7058c0b280e3028139c640b8827028139be52d83c1132d392e36c85a10f4138a63c18e13164e1e7436c8591156d388637a86e719e9387e404886e906720cc1044dff84aa098c46f4d759aea0d72655c265195537e637e86eb19e936de15386eb0e4e1af2659c1810b15277665989dc9b33134c6cc4ce1998233826b4c41f1ad12cbe2108b2e96db04045b649e9802627a2385c59d17811c16382849d0e15277626b89dc99a310746684db1863236c2658ccb5196133562698e1e910f135c4434ab999aa2ae2670c4d719c136b620e8e4a98f3135c63c4d7389b236b262ac4d318a935be26b8db68fef011c3fb45e789ae179a607c4d7181d33163c98cc498d3135c6344d6989ae35ba3f6c41d0fd935761cb8d729a6f10846b44b2f808e2cba695ca2d1a5534a65128d2896fb24c469b467d8cfa2df26a5c6fd1bf1319e3c38d5c96db0d1463346818d022db256cce2115b133b63eb8e2899731e3465c481b8096206a478c0a911e10e8e34a8dfe873b0e741d14c6d824a352a37fc6f119d91bb637686fe958b1f74636414393562b1208ac1150285236e02988da88c7014c231446180a61182715ca2f002238aa736c5850c1139ae15383869cd307f45b94d7b826e35ea733c3310ebd39962da85c10035398e400889b0bd938ae517801b0032226270cc96d1c3225d270fc7471c3d15261d786f10f59151e2a48547090108f61ec8387047a0ac24f4c189002e003425389e91c560e1a342c68508aa3622730c0c501861d326c4cd890a85395e13d8e5688fb155423e854e95a709ec34c8ad29adf177c2ed8d6e9cbf09ec34c86709cbb1b44187874a9ca71b343688e5312fd396e38686789cb31ddc4bf4e578d2619d222fc05308bd))) (q (q (ReplayFast.packedGroup 6 0x12e42c787670c7e190453a88750f720bdc421826e9c931c3413286729adb14dc7248f0315fa135422c878b0f1a35b4434859b10f1112e044844a98b32d0c58d87bd0f16344426c8c589eaf344c3f88d670a2a0d5c071852a9eab1dcc3d986669ea70f041dd89829ea320744114f4f84b222ba7a6c93312fd3d1e3508f469e970ecc54a4f49873225127a3c507090d3d160e585409e8714b42168f418eea25e279fc39112bd3c6e0bc8f1a9e7b031c30d4cdb8bb6336a79dc8a10e453ce611686689e6f1de45234e199c3225f279ac77914a13cce202840301860c344194f318c7a380a797c7f1108209b2796c77919fd3cae385897e9db7083476d4f0d82223c32794c7b91c6e1c6c6344ca78f1e329a793c3b308093c9613286689e47183c2024f21864a0b9278fc41f0842278c2ef853e9e3b362c3b94f1b841a06ba774c5bf1dd13c66023804b0a893c5e1cd8f109da301347684f15802605f45fb80b69e271be46304f1186ba08fc1c04f0f8b7e06ca786c11b115d3c2e34489789e1307ac0fc87fc90db21b44224f078c3227642c788789e0b0f146bb4f038bbe364a63ac4d518e9392620f8e4913c53c06023804b179623826b6c5df15fa39245b786150f161e3422c84ad1ad93bfe3c588749dfb022445b4c0d885a30345b14efb885e14a277cc1f10c313bde13d86970ce9347e74388550f6d112e0dc80410ba2112a356cd1f0d593bd62de85cf18c13bce13d872b11b52c360a28b0c9de311dc58f805c9dc73b8c3e44eef8ba23bb604281b89dbf004400d8ede9dd705e405b4ee98ba20042773c4290ebe138c2394ee58a0e2fd2771c603016d3b8619f876495131a5c5444edf8032233a76ec3bd0622100a76dc217016d229600880190036229276cc2a713ed3b5e0a383f695ef004457b4ed58b7233d206ec75b01ba1d7261fcc3f0e993b4e1d9870d0bae1f2a768c06f016d35163538d449d9f17c47154e3b9c76285a766c7d10f89236e33c88db0ce12c0e2da8b029d5f1a3c7574ecb865e1c0c5504ec9816e3b1e0bc8eb49c0f09ec7034ebf9d7e295c3468a0a9d8b12cc2394ec187da0d7275fc68f0d12281a75ec777148d3aee35f86529d7309dc05b4e078d2e381a75bc1b3036e075406682289d6b0e6c1c14b038b82155c58180110032109c2a54eb18aba18e2733c0110032006c4564e658032004400d88f89c2f13d430a4df78032006c2124dc58e5637aa5f7c55d17dd345e3e887d514c52b662fb8ad899e31cac34a875a99c71a545d04889803622225eec9cf0dd233c25eac6f909f21d6a029c04f00a615425e8ca2f0f921f1c3018ba98e5e02da5c1c1cb02c52ce644d85ee966b29cc2f74b158c3a15d42f740ad815a3ac256bc0ad15ad2c0e0568e64860702b418141d3815a074a57bc0ad1c2d21c6056887095e302b46fb4add815a2ce2008c0ad00210066056801893e702b44f94a7b815a2e0a191c0ad0645006e056801a87bf02b41ef40d9815a0362517c0ad17a928ae0568b02944f02b457b4325815a0c9250fc0ad1669286e0568af0942f02b458a4a13815a2b7205bc0ad016d00de0568a7a806b09641468037006a14d24ffc5b919651fa63f487ac93b31864257861a9387009412f40ad815a2f424c7c3b5080525c61018b7e92a70814487c31908151d562788ce289a31ffc4374497871e0e0a16aca9f0aa902b60568755145e134424b89c2815b02b43c48b4705aa287a3aac2d50ea9235e23486648eab1d5450f483d8d9a30c23aacddd01591bfe004883d0491134637f898f05aa287c05686cd13b2235c26886890f361dac3b387850f0e194c3aa87a109660ef41df8db1156e345c205488f86ee100c0de879d0af636c23aac0ad0d9a1bfc4c789d911ae13443448357080610146da87a1037e0c6418884b3156d1bfe4b88bdd0eaa2d1c05645af88aa14fa270c121011206da26fc4330ca51286369849f8b5a1e8224bc4a1093e125c0a184df09c20f743e6423d847a0e0a26ecdc9110d136e320823a895316345d440ad8dfe243c27084db015a289c254875f09ba286c75b830b1bbd137637f890f1d6a28ac27084db015a289c254875b0ebe0c2c4ec88d709a21f843ea89c3145e1e0c73389531b8a2f0420581f503fe07b42018b271bc20f0c36f8ab71002165444788a90c16284c2d784dd0ac6124c2bb8575142e27fc3db853f08aa1c82511cdc910251bfe75a8a2b09c2136c0568a2709521d6c3af86ff0fc21f544e18a2f1d7215942af8569142e27fc50984e109b602b4513875f06160cc4511895297bb1df450f4a238f06276446b84d11782102c2d38595196e100c59d8de10786263c55b80bd018a2f7451184550d0e11e275cca2b145e270c1858dc589b6137c5e0840b0b1a079c31946ff9d6a28ac27084db015a289c254875f0dfe263c7338dc51d6f0cec4e14dc592a6286c18589d911ae13446e24e67944e12a405684db09c2399a37fca2b0eaa1bfc50d4eb5895202b451384db09c21d7c3ad87dd0fb6286c4e1830b1d6a377c4874eb5944e138426d80ad0eb61f3c51787dd13861d7c185840307820d944c74eb38b960e6c3d644a989522f465e88a2a95bf0ed454a44a9895225c226ec4dd09be2b662ab854a89532b7c2548a1b06be263c4ec88d709a22b64517878307822cec3dd87b9164e2f0420286a705de) (ReplayFast.packedGroup 6 0x16343f487750d7e25e43448b2d0d6905061e283c10406363c30c861d18c62dcc2ef84f1191620940a0816302be008412f4b9188120c646504ad392ee3e3c101873d15a6248c083859f159a05940128f8695a725dc7c78203000231f44b686a1080a0ecc1e083bb078a0f0c4b18965185a0e0475a81810e761dd44bc8ad312ea15b407c85df1e063c5c30d8453115e138c035848695a72c4c4b6896f117e2b4c4bd8ae30a4e10d40af8165025a097c1ae80b91d711cee45f8b1315ba1a8430c861d0bbe138c4ba8b9118c22b4c37c875f06021cea5c8c6e9172131f64bb896f12d222f47c8877512f210b4346865715a2190431f8109020231f27c8c1391e813e3e0008f8d8ef223fa7c5c5d10df21eb270bc80118d2220470b4f8985ea199a7c3c5310c3a05940608cd308da13d402f8809110122ae6f088aa9f07379c0b14f7f9aae24e27bdc867086d3de6289851502e93dc637882a705b93a4e2df8e929edf10cc2984f5f8b36139c30e4ca19b1e10247ba85e319411ad66c58ab71ae618fc35a4f5d8e162472670c7690f1633827acc78d0bb61eea794c4b31eb930466bc8c111b713c8e6bc8de1115636e2000c00106d62602655ccab17953c76189840a995721a422c4001800232ac3bf89769957000465589c906ca26545198a510f060f044728a1902aa355c3dc8b3b080a030c1778cb71065366e38a8d9a9e1f093c13a828c9df31da46648d8a995700043bc8976800300043bf8cab12cd36463468b229adb0bdc6c54cab80021dfc1b28cab12fe3de44b14cab8eee000242bcf0f18c100061b2800110ae26444e28f791475316665587b8979b1df44cb48578002215a5dec77d12b52dee1e0840490af0dac79547b18d161b442758c4e800300042c9c795164900060008af4889706042df858a82cf19fc5bd41398d1a3032000c7791efe0f040b3879506ca05544b48bcd12ea04e415a844b0eea25e40008f23163500064ba896f12d222f41e0835506ae04b42c98c7b105220fc42b813f1eda001400080e3049214b4216896d177a175c3d88f70977b163c3de82f71eb1215e2c7809f0bc63d622c9c78b177a2d0a225c2b512de25a445e83c11df21dd44bc844b0ed60d1458d87b91ebe176c0fe885688970f047ab8ef906aa112c0fe8593081235b430e4bcd8782177c62c8d9082730f044a28e9f12de25a445e8155179a3dbc2cd877512f23ca41aa83571ef6038c28a81390a5a10a478e897b0d32121278ec63d04d63c727bdc12d0a6e25144b78969117a2bb44bd82691f0610d41238ae29e5325a445e83c10ed62c6c79485d71ee3396c4bd4f6f8a6e0f044a28e9f152a25a445e81551df2112c1a28f5f1e81112e1aa844b06ad3d7e3b883430a5614a421a8f5e9df3178c77c48578812187417788569adb0bac42b4c5987823e047b285df1ef635b45378f030f7a081422a82f71ee231627acc7bd1f0231ec7ac88591d121c542048f3d063d3d662cd87bd1f0231ec42a8e891edd3d5e10284091df7031c30e41678f2a059c592cac112e5059e0b38af58ef2259a0b3cf7f1f0e1de47bf83c11f023d947ab82b512d2059c49181fd0b3e2acc2048cdb15ea18720b3c56112da25a429b8f7f07823e047ab836502aa0ebc3ba8979085a3d6459289651ec2046c0b34b258d1a10b41e08f811eca1e3c75183cf16861ee411682f716463bec63c8c7b08f62c944004f6186063d844574f579efe3d5c7c3c56b08ca35b47c2c77912e935b61e085df1ada3c0c3de8b1b0cc60d527abcf7f0ac22f363ba8537078205545e687791f023d944b4894512da25e42168f59048a091c7c1851501c614b25e6c1550ef20f041ad83570ed61ee417b8b1b0bc6176c1a1876f1f023d944b4894512da25e45e6868d1df610b43298b230b360af46dc4bcd92da25e43468f5688973e04225852b0ed23db43dc882705ee205a225cf8101c604fc4118827103a205c08682f7005e2f320b3c25900ce059c2254f838ffe1fe43f88827027e027c04b8d4d1c4e1e2c63d4f8189b2135c3de4f0f87363c3a7acc68d1eb13dfe1b28bb49cf70c8473d4f7d8bbe382a2a6c3810a9a0e1a7bdc5df07822d0c3b587690f161e341aa8a6f0a7e1ef430d82f70cc613a662a872110aa22a427488008dc712c43714f798f060f045e08f2316851116222865a9eef1a2c56d4f759ae6362c3dc4f738f7a1eec3c68d729ee31ef43dd87191996362a7b7cca108113db62888515027d31ae1d78c6a8a9b07740c54147828e15327b5c6e9129d3da61d683af12893d861cd811102fa30b41c382a7053e3d840d781b3011e16fc00c4d9982fa39ac00c4af58bc6215c44fc2eb05de35ac1aa4857818e02946cc8857063d095612a8af48f6318f433f85db15c610b421987b10f7230e4794871b113e3a7e102831308111ec63c587b11d3d3d5e3b5876f06860d1470687b90cae1a9c6d64e5b88ba154c0968e5a9df73d947278f5710260d5c6b387711df53d9e17b83549cb70d6c1ab82650ed6396c3dc489f98922b8c21986e3913e1b8a586c11116193a260f88e88979b2f343dc4f65808e01241ad4f63807a113a7accae31eb1134626884589ec3075c1fc4f5f8ff220840864f579c9e353440987fd1eae2094000813e9ebb12e432c4f0f83023c3a7adc0c510653cf60618f3c9eb310b432c8c0d0cae)) (q (ReplayFast.packedGroup 6 0x1b8e26986e29a73108c69c4f15872e3c526c0c3971b0112162b08484965f0e5c5974e9387363a4a1ccc3991ee131d60258c749e8f01c47a34255872209526ccc3971b3113861d484e09e1b04747864df98df637e2710c6f31c413cfe2638f629df31de47a04395872a3d2203ec3c1003a01f45da4d3582d60e0a03ec01d06ca3e32015c51115aa33240cc802b00f932f6027814d016d068640b88971df2330c3db8cbd1ae616a40d08530997b144c2c1c5970b05328618c84b783f2102a0d0c4b703412a167d387bb197a3e8a00ec01d150a298c4bf835f133a23cc4fa8a2912fe2aac69a8ca1021239ba75cc5130bd539be2028edd0756055c6cdcd6706ad34d66ec80090c1607d40838b3b1b1e04dc0998817112e330c3dd8f730b522e32650cdd90012182c65081ed1a6932866508fa2967707d4083815e95570f0478b4a85803a25fc00e8a848a7b30e43de8d9b0ed61e341ab853d0bd52a161b5891c803b2cec4be8b3b13e22894477801d11571e0c3dc80090c1622ac20182ef155522ae5e085950b4e1e0c5d787b9080610142f482ef11562a1200ecb3b00120eec4da8d57127e0e4c00e895d15d63ae259dcb3b1e7d37660ff831908112cee59d8e6f12d222f43c18d1b196a0f145e08daf1bb2165420581ff1b653ebe6418079811201e2737c7830f5e2d1c1af877d1cdd3eb66d788b9129a342c6d88d2496772cec79fc7830f723cfc3cd4b3b87820f0c1e28fad16760d944584fab86be23fa59dc783168e2f042ca8daf0f06346c65a8fab16753eb6480836b12c53eae18c8db11a121df44b44b3b96760d947d4c77d11fd3e9e3c5878d18f93e8e3dc87bb0e32221a63ec76918f937663c1879b1bb216545e04f4392820e4c1818c011ada336c5afc5c916bd2c161818f42803b0ecc1dd83c1136a266c1818e7918022e446168b05003a002c0448fa296771e0c3cd8b3b0d9a3e964cb897906c2245a7d1c03716253e8638086ef18c13e7e420826e9f3b32cc0478c60875707b41d54b6b885a2dac23d86531c22016432081010dfd3e6e1e089629113006400888889f331c0c6414f978b960ebc3d64f95843a286a7bfc1c3106534160f68d049adb250408b8d6c9e8706cc0dc817d0112007279fc74108053bfe119826e9d6f261c43c4e77883a108c3294e0f860606e40d9808902fa22ba6c0c17d165e06ca66dce7919e9316644d85ea9897020c50d4b2f8b7217246cc4b13802201e62e481b8806701e41238059006514be707852e95cb0c546c04ad38eea25fa55ac6bf1891094612888de8e7716a421985288d6b107c21186648a1714442d743ad83f2303a1a5c6d5127d0ca61ca8f3e8283095c128825d1121002600481410f5e0ff44bb834b14a2000448a83ad0652142a1a5c00907fa1ebc000891512ee0504194834b12b2279c4728a191efe0e4c4d88bc10b4e16542018cbf0c9f0c344554329877626c41ca83930651142e64284048283050400489771e6a2bac114c77d1495050600489771e6a00243d783fd12ee000448a864f13ce239450c87830f7205044d88cbf17821e6c20184050b2a37640618ad2828300243d783fd12ee2564000864f0f061ee43868baf0bae1e543f38d571efe095c1818d1d0efa292c35a84090616142c60b858d1966050447c808909c206e417282db02f20dfc73b82291cca018c26280408a171afc3668aa116b6142c52746b580121ebc1fe897712b2000448a8d570c9e3dfc1818d1d06be26543be8a4b0f061ee45d789e71432079c0f681ff18961ad42c681b90282022447c46b59976305c5ba86d90d4e2ad2327c3c106be26521d5c1ff10250d2e1d583a906533dfc528419b98b23a8a0a0c17d1d6e03ea004c7af07fa000435a870b1f2a25fc47f820315460eec004896507320e6c205894512460aec0838ae480133e543d783fd000223fc101896f117e22f4385897f0d6a090c1d983bb07820f0c1e2896512c60e0c1c0816b0336248c5898ecb128a00240af816500aa008c3ba8979048a2cbc7a1852d12da097c327865101722cb405b897d06520bf4350828c80133e543d783fd0d6a090c385897f07660eec4b283c112c6000447f88bd12de0e0c0b5819b12463b2c4a2820319b625a408081090282166c291877512f2091469c87f500120d2c77f877282830424080824307660eec4b283c112c63b2c4a2838303020e04101896f12d222f43d7814112fa1cec4b68e4f19161fd41228f409d970e0c6008eca8337080c083859f03362b340158f969d9722fc0c08a171d9631827cacf991f2a2a8a7ccc70b0f5e0ff40008779123935b66b689409f2b1c2c7ca4f97840605047c34f9587823e427c9c779136d3e463bc8f169f1f00f422646b58f5e0ff428f86b49ce3011c7384f5d8dee1d92670c14b0a9d1ad600086b51e5633841e0870b1e2f0d7c4ce4eb98efa295a6b6c12111bd33865518f5c99bf0c045524ca18ed61da46708355199235b43de4c4b821204040ab835706b61dac1a187b905ee312a63eccdf17191ad63bc86b49723045c090801c88eb11d423d868708b52b4e1778a828fd3149c21a825f02c91ad67c7897704061ad4202840b077625941cd839912462514083859f159a068c18a802b1f0d1ad64bb8f8f0406336c4b78969117a2b4c4be8d8f1ebe2e441d983bb078a25941c0828f0282) (ReplayFast.packedGroup 6 0x20cc10488ab0002182c3c1802b1aae3ec2104c209022620ce3be897e841322ac3c18cb50002182c3c18d57178216542d38403080a3784189830d196e08244198835174f233443c48ab878222ac08983650efa258a57cc775022522ae7d48112913f10f472f4113822620de488836b12e50d865758a348227044c000860b00560d8441b899714ae227c49d8fb314b21f6c2e58c6b15f2256a44fc83712f220dc6ab877914b119de3ed89230cee251241bc89f1156044c000860b17ae00ac7b28f810806101406188371cb61dac5d3883297af227c45581130002182c57ccf651f02101472d8f32913f22ac089802b113e3eec7dc88ab02263c24000860b17ae2a5c3508af899a725ec22e897495f3140c2b487db15f12f5e01584031eca3e046694af98806101418581e715f216dc5eb4fbb9f763ee2669c405032e334a7ddc02b1f6d3ee645581131e1200047dc8fa51f67182c7d9483781861ee465b82ef106d3ece3c18f651f022ebc3dc8fb30805227e7c08f65080610140fc81eb113e2a0a7dccd571f4b0dac4bf48ab82260d845da899d130e23044c688aa9a5b16546964f0991fe1de47d2436186ca0d82669c1eb03f210b43468fb5061a3c2440d880708e63bc46ec810b19a5065e2168b67032e2dba7dbc77912f90d867c683609f6b1a0415e8c7e9f670bbc7b14fb18f72100c20282ef018632dc41bc31f106e08221b0c11306c225fc4b788bd12d222aa1b0c36102263e964588907121a2474455c02b1155044e08983c1176a0d947d24fab92fa248c3ed85cb07363acc73c8e8d1e253e967c681138002044c1e08fa517c226727d2c3650002044c5f0891c80031ebc1fe8001001224427b0c36512c5044e1e08fa502260f044b18f6106ca24427b0c113023a0eec7b0896512fe1e0c4c58945124608641818f0d1c1d3d8608988fe823b2bac4bf411387823ec47d5890113223d4c4ce89470722355c4928219023a044c1818f609f570d847d54fb187820d7c575899c9f4f26bc1c989369f470d541ab826b04d22e2a7cfc5a70dc136162ef8d849f2f24844918397128924861c9839112413dd602d84789eb71ae41c34f4f8aaa3ae654f858a9cbf1bd432d4d45964e2f0425c85751a89392636f86cb10f53766408887d09ed373e132835a9b1f2a3405b4d6b826e35aa5adce7919b637e45ad404b8096011423c4bbf8f1e2efc58c4d6b9b9e2e1a67ec5170a812dae2ba85170a7d2a1627e86fd19f9203609b8d4f1c920d6a3a2c30318d91d0e01f84248cef1bec7cb44df8efe244212ec6870cfe281a128c25d04a1071602580490cd101f636c8652805707140158f7500fa25a44b788bd12ca1e3c0048c390c1625ec1e687b90f76376464b870d150a137c0f681570756200458c8dc91136258c13d8aa712f2276c2888eb889bf01f426f8f75005607144b28c97150a04243c787b90e1a30e44bd88bd12d2102418a87410e8a1d0c3ba897916d625b472f89631ad63a8c4ba82650ced07160158f7507762592015cf7509be01f40158009038a2a147c080fd0202042449185cb101a251459e8e0e901b22f44b48dd9062a3ddc20481ed0eea25e43448ae50e321ff43fa82450c821952277c27b06b907161e083b30056137c7ba892312c60e6c61681c5128a0c0c1d7cf4f075d07167ba84df0056248c1cd83b30782258c3ba89790d120e0c45e896f12d20f0c1e2807d02aa0c547bb8ae50ea21c3438a897b04f60d7409680f91eb619dc4b68c5b09de0914511402b80fa00ac5b841a1838a03ac738402b9eea25bc1e283b300fa07d466c8d8f020e137c2058319062a204c1ca880d070605ac01581a082ef165c0bb4f758ef2137a7b8c9a30f1e33727b0c1b90112232a211c41d084627ac3448656950b01f46478cc100fa37647c080090c16137c3ca8a849eb7057c0b08e111d2a07fc4e145538aba154a6b5cf65026e2e1c6a7835b0686359c38c8f9e83430f1403e8107198207d466c8d8f0012182c18c81a09a9f35ac5c34cf98aba11824d9c0371a9d137e39e801c820b3b44240407d8e7a00743bc8f7f0e7a007403e80090c16137c0828f810eea3d6c04c809f06220f346c787190412268c4d987b90e9620d464d8cf89eb7002439e807d1eb6182c26f8f811eca100c20283191cb620ca7adc73d00fa00243058f7509be0414460898d13061e3c7b841058e7a01f47b08a690e7a002426f87af003a3dd4082821907fa1de47ad4f778da23be27b0c73d003a137c3bc892299f31e3467c4f5b924625142e58f610236383a72dc1bf196e1dac1ab41c98392071458d83568a7b25ec33b896c8a5f10cc367852e89bf3dd439e807d080610140f581050e7a0074188831900122ed43bc8f7f12d23d943ba89790a7a1eec3de8f730ece1d0426f453d9eca25a43058f5b0a7a1e343a287b88a7b175c3058f811eca200444d853d12f625a47ad85e512ea206c2af8e5b1eee25b27adcf811002226c7ad85eb0b5210cc5b7453d8e2a14f27bfc6891e813dd61b281049ee30f343dd8f63880a100c0618f7e820b1cf47c6801c8067041401943af8ef20eba25fc68d0169121634c8484897b12f425f87ac9c2f345470b4f5b9f023dd2598cf6516613b2e3c18fa6806710c401943af875e3b2a274c4d909d13c1e6668f06960b0e5c5824f4989a63d6a707c3971c1d)))) (q (q (q (ReplayFast.packedGroup 6 0x169c04a409d8dbe1e82015c23706b1001e15f840b000e002418a831308ea0dc46338de100561e743d087670dbe1b6c15e82b707ae2f3c04e81cb083a058c0af8c63092a21d4010823b108a229c433843904e21c8c23788d68057378463383710766169c1eb809d0396073c590802a809b1b6c5cb402b82be169c2ce8c67020204246f082b50a460e0402688750fea08ac5dd802b0f361b6c5cb86db0cd6306c114466b8efa2f22015c797005501364f389f913c601344f8402b90ea1fbc3fa880b00f600aa291c37107263e9c4a1893f009a24e2015c381051e0b24122802a87af0f5c5a58ba710b911d61d983bf19b2319c6f08475179e344c3d084b50c9d11d6189880111360c54004859d0b4e349c2f68d2b0c9e34a4620804d13c5001e003842393161da43f9431f87ae025442f4007800e0afe176840a8537319c70980eb156d0a4e36c87a0849b175c6204007800e3ab4003840b19b205946608c67017e2a0c01f8db08477319c58b823b15210256633879d0f422f3c6898785096a1fea003c007013a025c1df81090202025420541778efa290452d8d2315fe292a04ac02b012a03ae2d38433179d02560158c67012a03ac36685270f4103ae69c86cd0d12194a04ac31f10a600ac709835f1d6d01464b0895912ba255c026c7d515fd00ae3be835f132d001e015840b19b2319c408883902122a0c003803f8b4e36f2003cdb1000e1df4124842280570024205830b063202fc063816318ce02e401f8921009a2f3c68987a1096a00aa026c0b9007e24841d9859d0b4e00ac46889e713e224ac4a689f9160e1f540bc87c707020c0405b403f92420ecc70987850f361e7435f86a90a461dcc1a78b5b177900ae04a810902020dc41d9887910f6217444988a1109e1ffc1eb872305360d4c09b83430bde37440158bcf0f3a1e843b386e10ca208ea015c09510f61ffc115883f10f221a405c85270a4611d422b802b0f361d9c1c18381047619ac121824d0ca619ec01f829f01d605e405b804d00a20a32075c943127224fc49e8dc5126d00fe4b0895912ba255c5dd8dea80571b843cb8d390ee500260758aab0526100c20280c303da00243c18bc1164e00ac3dc85950b4e1a9c17788bd12d22ada004c293080a07b40fa8403018600fc0758aab0012182c47989b713ea1e3c3dc87bb05de05dc68283ab020204243fa882b068e31741bb402b852610140f68403018603ac555802b0f062f0459387b90b2a169c17786a7057e19de541831f119a38b2149c03f0776259401f835f1ea500fe075829312fe0a4c01f840503da07d40f38403018603ac555878317822c9c3dc858d0b2a169c17786a71a1a2a8445e8676852703ac01f840503ea0a4c4fa88f303da079c20180c315560074004860b1156257c1868177075604240ab8d9b1e2d22ae4a0839304ae0c0c6a58d6d1366360425386eb15f10a4e01f840503da07d40f38403018603ac555800900561e0c5e08b270f7216342ca85a70d7e0bbc3538d0d16fa03f41c981b302f205f414982bf95d60afa149c39306162a0c6858141008626ac45582dc807f0a4c64b8d57052600fc64bc0eb12fd00fe14983c501d62aac5e085950b4e00fc6f08c9703fe22f44b48db2992f2f042d3859501d62aac2058cd90cef25a4327403f964e1afc5e085a70b2a16343c1829307860f140758aab003a002433b81e703fe2a8468686a71f2e251401f8922954303f449188339c1e251233bcb270d7e0a4c0758aab0012102c33b830b01fa248c7cb8945060626ac41988ae85270f040758f1705260f0c1e28bc11bc22bac2ca85a7154207fc15f4aa19bc2102c18982bf8efa3422149c29301d60f0c1e283c1076600740048f97057e079c0ff8a2317822c9c2ca85a70d7e2a84685877d1c26256a550c25706622d6c5508c4b86be249215fc2931f2e03ac55583c3078a0f041d9801d0056102c66c830b150602e415f8b270d7e2d6c5ebc35f128d2d6e12b82dd06be2c1c14f892511863baa555ccb50f0628a2511cf4312bd215e69c86568cef102c0b280bf19b20f0c1e2802b15050afe7cb894112be30b460e8dff16b50a4e07581f51aae2aac20240eb8012182c015879501d61de4149896507761e3c65f8f81080610143dc88bd12d219dc06182ef17ae068451142938ef203ac64b896483430d1c1498b1c82ef3e046608bd681d700243bc8d9901d6068420184050186079c0f68177128a0c343ed8f810f2a182c45e896912462f5c2e5839b1d6603f474686f910ad06860758779001200ac1d98faa82ef00ac4be40eb8ef20dc40fa81071676312c202840b19b2059409683b307820f141e180bf1f3613bc15f80eb12de204c0d0882b02ee2dd215fc10703320afc15d877512f231244bd4d998ef2002401582b50cee312e01581f5020e10142058cd902ca0f141e180bf12de2a0a5ebcecb110e1eea139c27304812cbe2898ab693670c0c47a8d6d19ea16e40c089b295f30c0c67a8dff11be0a9c04482e2950b0ecc58349b3836e312c0d9492d9c9a023c6cc48ab853e26cc4964835801602241318f20807f0c0c45f83310f721edc1d985d7183a39e463085c9150a352c047803f05c222bc14f817d006e20d233bc67712f920d65978f9d036920ce45f817d165e3e547074209898e3e3a0cac195032614aa000caf90226) (ReplayFast.packedGroup 6 0x2adc541889710fa1b242f7861b09ea11c474a4423800e3cb2179cd1715fe02667c28a46800f00240038099130103e61a58b4a8133001c04c8977184a001c04c897712de03e41a682f2863f135c18f434b83823ab204cc00712d222f44b7860b01f200241a5897d0846319c6d7803f10f221fc4498475047636c42f683b7153a102c59089651246055c5ba8ad501321e5c27f44758396073c5904423800e0d2c4be8969117a25bc07c83b312ea17dc3e6870d0846102c6338daf007e21e41d58007081607d449182f5076e259427f85230d0611d2291c7670e96199c35f87970d9a1b544bd8bcf12f225142148be489ff22fc5a3879b12f21afc36a894504b638ea23ac6890d1e25ec4bc896d19a6395a211c00712fa22fc1d9830b05da0c544a28423124611d41dc89651f2e285c60083031cf230b410e808318c222bc27f89d688eb001c4b488bd12de08ea1a5c007117e0ecc3ea82711c362bfc3e487c7015214244ba85d70e561ca46c98b2112f631840e58455095625b423a840b153a079c1a5892288eb319c05c8969117a25bc18582ed0c9e0f5c4a286f70d362bea07cc00708ea258c1de83bf12de22f44b480f912ed11d60038963000e0ecc1de83bf12de22f44b4823b12fa1f5457f897508df04dc6298b2082ef1e1c3c2817688d73724015cd6700561dca1ebc96f117a25a414d897886e313f43ea87c70e5e1f242fd8aff04e200dc0428b29009a15ba03dc0370b922a6a003c007001201ec4dc83b506be267a1a5c08500990c7e26a8d9314290bce1018ddf05da0bcc0e78dd085e71674004831e80f70d7c03d42bf8f92175c2fd8b21016e04b46ba42718faa1f243e385fb175101ee03d8271076a30944ca427180f6001c46289a91346260c4d883bd077e03e6101859d0c3a377c633879d179e031c3c28dc680f7001c1d982bf1e0209c43c483b707720ed46a38c670f3a33744c689250b4e08ec4cd80f9128e0ea43ea87c90f8e386c2fd807a81f3378432780f884e30afc00383b3130626bc1388c410bae29f215fc3b315fe1f541388789076a266c5a38bcc84e3001c46289b51352268c4c183bd077e08ee01f8c671b5e05de6d880f99a4a2ada03dc8c30e5e1ca419280b71906020c37e8aa4809b2b745f94007800e0ecc02680519432080c666404d801228b426a84d71b262854248848f0916028c050809b09b2134c2fb8aff0f9a1f54512804d1a160144583893102d607d408385ab0339014646c83931cf230b41c1838102f20c0435d80b7006e30a40418d3b1626220a026c3150daa1d32021c037016e172477640298dfa20d2003c3b30012001c0f381f5040600a4490838100f60ecc004800703ce07d4101802912420e0c0ff81ed06e20554026804316960b9c028853701f2312c49083811cf230b40bb8c29054e0d7c4ca8d5b1f5e232a0bbc38302f230b41c08959128e30847608f11016e09c423a889080a3079c0fa820318962f5c4908e79185a0e0c0bc8c2907020a9c1af899515ee356c5af404392420e0402188b9116a23044728c29054e285c73c8c2d10c2020c0908b12809b00a4003820303fe07b41d98009069a0ef4633804d0a6e31047808e62809b00240f381f5040607fc0f6804d00a224ac45a829b0efa24ea028c92107020a9c1c18e7902f201442558af71cc90146490838302f230b473c8381054e30a4633805113ce2394693829b1b5e05da028cc6715ee172404781b901fa048468688ad1b5e2bfc3ea8b90809b319c0048051007e3eb2014c00707fe080c0ff81ed03ea0dc41d98009057e14dc7808c671bc20b0c11d8b4b05ce0bcc0148393189500a61618de118ce07fc0fa8009005227e4026402982aa14dc1c180f907020b0c6f08c67056a080c0ff81f507ae3214495892510f63c4440782b1005230641a543d782aa14dc1c180f907020ad40f387950a3e30b40bc83d711ce265405b8f1108d50f5e1c18179185a055429b80f907020ad40f383d718423c4405b8bbb0562311c3e3846f09490f5e1618de118ce261c43d880f00521b6c5e642bf800e0ffc10181ff03da07d41b883b300120afc1eb83930a4624ac45a86d516960bcc6338de1058618821ebc00707fe07fc0fa83b300120e0414783d713f2319c6f082c3009b21ec407804d00510f5e1d98381051e0afc00383ff040607fc0f681f503ce00241eb8c85125624dc57f87d5127e319c6f082c30daa188643d880f00510f5e1d9838107060ad41b88155185a05e41eb899311c228fc07c8c2116963c441738bbb115a02dc23acc470f8e11be090807f0c4206e21ebc3b307020a3c1eb89e718ce3784161887b101e00a436d822888d70ac468e88f9178e39d21ebc38302f239e41c0828f056a17dc57f87cd0faa0c0435d8bbb002a006c05b84ab0b9202140dc80fd1982319c6f0887b101e19ac01442bf856a001c10181ff03da07d40f383b300120d341de8c671bc20b0c6938b7d1a560f5c1c98e7907060e040bc82be87af278c4708ab68587169c04e42bf8bee1f3418086bb17762bdc00a84ab0b9202dc686808516c101ee5298961128630a41538e79185a38ac44c85c9011e315a014c2c7058600a403d42718d7635c204cc09905f21d343a5846b09e5001e2118006847700241df8c41026e17b45e58893083e21e211bc5ed1796224c44b841f10f2)) (q (ReplayFast.packedGroup 6 0x3e5a291c423000e00241d485230a6e3c04202840318ce07b40ff8471130e263402189468a470e4c2bd83a90aa61524291457b8846265417889b08a931f542a44553800e154c178894714d2266a2a9c94914d226d22a4caff0bee0ff40a18deb05e21ca439788c307ee00dc0ee83af1c7e320a291c8e1142a278c4c9846b1f4d137609b800716422e1c1ad840508060d0c17581ed03fe080c26e83aa89b71a84546447599d215bc31a44718a6e3c0409b8d6b18820d6c26a85ed05d627ea225c405080607b418042f18f12001c1a08cdd1eca0d5c1aa8d4106ee0dd4235840318ce1e6c09782f104661244225446f95fe17dc47a87c5060e1ca41fb803703ba0ebc71f8cf488d70d04003835706aa35042028403025e055c17581ff075620044158d0306ee05d47bc857b0a55112e15b884a8287001c1fe89b7135e268c46289a9084626c4202840303ce07b418089b50faa37ac0a18aff060e077454988c6828717dc3e289270e520ebc4d2858b0285108e0038aa2876f319c18a82c31bc20c3469443af8b9233ba1b9c037153616e403d83718e522bda180c03f18ce36c2142c40300870b0c633864e800f010c0048007173d01e63e78c6a80a313c430e40438012147c0aa80430a6e144403c877912de22f44b48051060225dc2b6820308ea102c17682850f9e25f411c8f5f1696204c7bf83710bb235bc3c8877512f218fc4ed86c1195a350c1a48c3a86e30bb423a85111b26186430d8d951e0e163c63a87910c861dcc1b98cd4850b258c1d987c90bae2c846c9861b025a114c271835d050a0a0c13d848712f60d1e285896c8603010c03c877900a2258c4b788bf0a220ecc0aa87d11c361f243e385d7057e248c2a0812d060225f4138872918c21be41ae828504fe2bea180c511020e3d140fa82391b262a74176816515aa11a44e142bf8eea25e42e587d10f8e1c343e485d7117e147c180897d0d122c8415f812d01562b9427789450a921cda180c5cb0fa21f1c70d88bf0e520dc46304297817e097a028c04300f21de409b83b3052e2c842eb87c916761f3c028897c852f1f442374051847214dc78084750a22001c00483bd026e01446208bcb1026200420f889b052e080c7af8b6902c635bc084846b04be1aac3588eae852f04dc28888870bda04242bf846a84a31aec180873680f3010c003807912fd08e60ff890e81f3204c40088871b92226c1a385ed0f2616043b9823906f101e60038079069a3c5a03cc00711ea0ecc1fe899d076a04dc4db877d14b203e439e86891642175c59d87c90f9a25043f5870d07262b941c0895f0d760c046148d5d19b600dc6b6807881f3001c4ce81370766298c2378d1714a2080c0af810901f22cec4a040f98406001c4ce83b5136e0efc1de8a2911e60ecc0c88393070605ac5b68250808703e47c2800901f2010c1da83b9076e0ecc580877912de22f44b4897704060ebc4a988011efe226c14b858f18f61dd42f789791b2a1b043f48d42852f2dcc30c8c630bde39c414b8c9c875f0ecc580897704060ed44b188bd12de22fc1dc83b712fa1f3c5778bd10f921f1c4bd80b90bae17f4394880118c22204255840b1566186c30c892309ea16346358775128a3ed44bc43298a2614aa14bc1630212097a07cc00712fe010c1da80071e2d010e07c800707660024021897f12de22f44ba8965160225dc14b896312a625c46ef8395128a0bb46148b4b03962cec4918c2d075d0a5e02183b3000e25fc4ba8b0112ee080c07c8965117a25bc00483bd077e102c185831506320e544a28c29052e041c4918c2d115e022412c89ab16a61c0c63082f38bfa112a021c00700863e4a14bc0a5109a205c44b87fd100e059464e82f30bde0a5c6ca800300bd010e0038f3701f21de402142f3902e225c64e8165198217bc30d8d9504be009429687690eda3352021c043000e2944179897106510bce0038a5104060ecc1c0873d14a223d41fe87eb0f921f1c20585d70bfa180c35d830106160c5467a80b70e6e257c04382571b2a186c1728a0d09c6131434c807108ba120a021c0071e6e0d7c00383b315fe1f44021832907260c5454e89408087001c1d98aff0fa223d42fb87cd07020e0c35d830105e603f4083894102f2010c66d42f3800e0ecc57f87d10bee05541c18a9f0e7a1f341c086bb06021cdc2a98a0d0d1e26741df83bd13ea28a4479877d0aaa2964229842d1d2a1b3c58f852d0d822cba07cc3b3000e0bcc21180f909b506762cf819c81f3001c04c8471000e0ecc07c810706be25fc49187cf073639e433587c681f30ecc0048c21000e0d341af897f12de22f44bb87cf04062f4405c840b05da03e2211c0070846136e7db8a628847001c23883b3000e02641798e7f0a46014421181070202042426d897f12461f3c1cd87c90f8e17f4335c7290c433e2c63044db80a2148c1df83bd000e0ecc79a82030ef209464fa8941072639e4616840b0702094467a86a50e520a9c3e6895f0bae0c4c783881284a3127414789f504a2352c3be895f14b20c4c3fe88130fea359c11582450562136c5d9826914bd148e472820319b1108e1d9800705e6108a238cdf3136d108e0038e7f19820efc1de8007084625fc4bb84711e81108e1df83bd000e3cd4211847188e213fe2cd8f6e88e3080c004840b02ca327405f88171022) (ReplayFast.packedGroup 6 0x19439e80070012147c0aa89f511ea26dc4a08835017201ec64a822982ae08a4701840080f723d401b87d51a7a11d403d8ed4845318f433f8511026a1fdc400881313b622a43c8879310f21c8c2198667045a2b8a04ac15b01321f5428880430cfe18f40a183ed009e3c0418f851f02aa2dd456a8b670b1a10d41148779117e25b44b28835017211bc0f3809488df330431e8511000e057c20081351c0620043fb8d0313b509c633f8cc10c7a108c288800716e219ac20187f31c06276c1a48523075508a633f8b750b1a2d9c0ad87d50a2218f40a183f3009e019428f815511ea283441a880f128200dc04ac4750f86136a032c4230a2200240aa866b03ce07b418f8f0118ce384c04a8b211b26055c20f8cc916ce0dc463988748087108c02182290d55010e027809906020c7c33581ed03ce108c0ad80090a3e05543ea80951642364c0ab845316ea163402180650d22338c475856f165220d2032ca550efa25ea021c099060219ac0aa8009009e108c0f381ed063e1f5404a8b2102ae010c032409598ce147c2eb85ed08ea225c2c680948087056c3ea800708060c2c0278f01063e19ac0f681e70e7a147c0aa8cc116ea010c2c6854908ea175c3e185530a16380c33d87630a12140c46a883480cb19743ea83010132013c33581e7101e056c28f815518421f2413885d70a122c840ab8b750b1a18ec2b7835f00c9026602788e1142a278c4ba80990efa2904237844b148911be02789e3142a23841b88a43084628fc471815b0e7a1f5441a872b0726142460d8a0319e20fb435f8a8f135d056e027815b0846001c4bb8a3f13ce286447289950ef21df409b8a51149619ac0f681ff05360d6c175840282b7013c0ad809908e21de445e896f12d211bc4b1447191e628a44fa899d08df203c26e43019df20bc667f897e82b7013c211800700121e54407866b060207b40ff877d063e3c042018c6702b611c44cb88c3130e0a6c225837105ce266c4cc87d50e5637a434b8d8e82b7001c201830b009e238c4f18a4108960dc414d8a4514860e4c17387d510e2280a0a1c7c90f8e175c38685411922199a027c0070286056c027897d12fe1dd44bc8689080a100c0f381f504060c5449189770b963da42fb87d10c6e3b343d684e3181108ee05b8a2b14f1013e02781430d55013e0ad81430bee1f546e28deb0f92202c39781e1025a013c05b897f1676248c01b85cb1535056e0a1879702861e54407830102b61aaa0a1c77902860d3478b82f10476108c52789e714322394225423b85e21df429b85f7076e11ac2378bef1d7e12a45a386cd0ece39dc329842d047512a64f88a250726282a237ca5d144223b44f7844a88d7001c31e867f0cd607b40e2840318ce11ac366803f1a1e39dc6d8446b8cfe18f40e289f1144a0dc21dbca5711d227ac50e844a85e31df429b873d05e2108c4f38a1911ca292c1b88a4d072628146a88ce28727108c003842d0d1a319c5e785a7080a384c0ff88750fde21ac43e845b09ee11ca1b8c0070c7a19fc33581ed03fe100c701829a85e3050c0adc5f71b8a202c3ea8aff07da37ac39785f71a7a32f4407866b03ce2a6c2c68ae71349050e3bc842302b6050c4f38a1911ca29442258a4e8287056c3be8779000e17dc0a1899d14c623cc51489f514b2203c2358689047219ac1c98941136e079c2018edd06160c541d5895f060635b46c088df003e26ac7378d671f461afc74a8a5f17de28320a1c5f702b61df429b800706e22fbc75f84050806319c0f681ff08de001c3be840503fe07b420183b703ce203c3bc893f1336295c505895d05e210b40a18bcf060616345c88b0486e3056c3be8a6b000e10142018c6703da07fc1b8846f9b5e00fc1888d09168e1b343b58d0f1cee34442254371800e100c4f888ef144a297452b8f310aa5056e39e877908461df429b837114a211bc34b872b174219c42298d5104ca056a1b8c0070ef21df46e2880f06e1056e003899514961a34216866b06b6056c23b446f8846214c00389e714322394525863d0cfe190c201437187fa1f542fb8deb15fe1cbc254894108de23d41b8807b145512a62548b3d0d9d12a639785f70faa14dc2308555009e078405b83730a1224ec497842d080a12a45e7485388462932427c107134d212e2838b36906b28bc138480b9016155223ec55508fa1182407c1f50cd5202e67c854e8fe71e443c98c7c8fd317f47a746ed8dda31943748a5683af075c1fb479792de22f44b4897d0897001c22543d78faa30ba032c73d000e25bc45e896912f6101420181e703da07fc18580430a9201943cd86bf0eca19ec34d8e0307ad01964a288bf12461e244b283ed1f2e0c0c50b8c2d115e020c03280de8d9f1f5428185f71d6108ee003840503da100c4fe88d314160c4411d46439c06154a2a4cc670ece18f4321879d1f3e1e6a180c6ab0a92001c20281ed06011aae21189768603001c2018963000e3d944b78969060225f22a4c60b000e00242a48975080a100c63381ed03fe11c44b1454992461f5429b85f70cd6079c1d7854906e317dc29b87d513fe2bfc6f583f106e119ae00384048af704dc1a083568aa7001c202840303da07fc0218a828a47372465743938a4625041c98a2911e626744fa846b136d148e0038523124a24ac45a8931080a0bc40f68927050a))) (q (q (ReplayFast.packedGroup 6 0x8ec3e481df070511c609b8d6b1b123b4c2a2446f8f122682235c7850d8e1e62225c5ab18891106283876288470eec210c783175e1ee42018b270e823512200c5df0a890ffe3bf88fe87b30f6461543f38f42168443a43d78b32100c20281eb1b610ede1cb8af1053e3a821d7c1071af50eae156838087271444590853f027613421c4c5410a7e04f463a42e98f6e1ef41768d8a85a70e24169838285971a747ae402182be058c010810f01d2039c3b942bf840616945e08ddf05da33645ce85990f421e746d5861d199a12c43b48785039e031c55b88171696107c44b8b34856f272c4e8894b15d22682142c6db169908e67098de112b5056e3c4888e82af1e243cd8375037a100c17482b7150503e622a86870cd102660e08b82806f02547418037050a02644ab813712a222e43d780f906e2182c3ea895d04723b746d78817112e055c3cd879d0da6056c6854099850a00dc04a87af0132182c3ea877f057d0a1604a828505950dce259865285971dfc4a24285812a00dc165877f072625dc66c8ccd12d20a1218fc4d91d0a1c8a165c7d50aae17dc3bf82cb03ce25f436a87a10b1a18cc2718a6907660ffc61f42cb96fe25f201bc095006e08a63bf897e806f025401b8e8281f3026411488b9129a25444ac80f9154508a604c88b912a2255c4ac813704060b2a04cc37100a6026418f822886e30efc680431f8406333466c8285083e108453989e28453279c4728a3f026e08a204cc1ff1e3900de01b831f06e20dcc04c897686e30dc41b9c37312b10dc61b88aa312ed0dc639e83b30f8e1f24386872b0bae0dc41c9c20312ed0dc61df805319b2102c1b8831312ee33344ec861b10a2204435a887d0d0e13d21b9c951129a22e45518ddf076621446298f3c86e329344f78a21050900de01b831f12fd00de04a8037063e0dcc4a242bf86e20afa1b9c9630c161ebc1b9837183da07fc4ba813706e2014c45e822886e7182c3d78975026e102c189830d080a33641df8371045308a426a84d70a890dc620f84210a850c7e3bf8094857f014c2058405062a0c4c1df88ef13e2289415f8a448597058c2058405017e0ef41df8a82857f04dc114c8171002225c0ab879d0f3639240adc5170aea15020abc7690f0e17b42a04053877a0c34201403782ae1dfc4a2815507fa1dfc2ab85f700a625f436a87a10b1a08a40ad8aff0f8a0c1c01b415b8aae17dc2a782290c6207540ad41578bee2b6469e8b0307ae37142304095800e28ec0ab8095052f26441af8972812b001c4aa89df11ba28441fe828514661f5404a8a3882af001c0ab897284e31bd43b2415786be001c4b98007147625544ef88dd14220ff44c8828502ae02567178b5116fe07b453483bd0756212404a4157800e28cc4c881551472055c4d68341076a2e1c51885f71b8a34f45b88405126a079c1d786cf129e11842dc87e882af001c51c8a33132228ec4aa815504e228c409b8de1052e079c3be81570f421e6c2c68769192a11d214bc007146204dc51c89df11ba28443d7840b080a057c0b18313061a0efc010881310020a5c6b388a908ca0d64391845f04ca368451b84550d0e3622142c20308160c4c4288aa284e314dc00385f715fe37ac1d983ef07e22b1c053837316e224d211bc6cd146908be22987e88453155c62141778d42096c2208c1482b7036c113415794761b6c51a4143895e0e7a07ccddf12a6214204cc97112f902566f086d50f421e6c0bb84bb058e0b2c117829c80f71dfc51c40658c023792031c32f1899013e3688e96808706dc06681b28013018c12c8040800f00240218b990012010c4fc8a2d11ee299c003844b14c9001e021800914ce2604021800913f228b447b80070efa296c335804f03da07fc0ab829b08060bac1af835b133d013e00480430efa296c4fc8a2d11ee0dc4530873d101e250c2118a53009e19ac4b081ed04ae0ea46a58c671c2601ec5248393141e2fbc1d18ece809f002402189f9145a23dc003866b03da0a12021c15b009e0264211804300ca08a40a18977009e056c04c804300ca08a40a1866b03ea248c0f3897f117e147c0aa80f9012a1f4413d88db057e172c3e18a2f0c6e18d4282856e82870d347c840f9809e0264021815b00ca08a42118511069a001c00481550cfe18f418f8f010286041c7c8896912fe25f44918239057e19ac20183ed03da055c701896501f22c820a1c099009e056c02180650cfe3c0418f863d0452144411b897f0fa2050c13883ed12c908de04c804f02b6010c0328f01063e08a4003877914c619ac138840303ce07d44db831507da288a114c423001211ac33581ed063e319c709807b02ae08dc590407b8a2233245b38cc110ea21e4435889308b217b46c9406586021e5c3be83b68087108c0ad804f008601944bb89e7143223943bc8a5106e23bcc5264065808602640ad804f0a3e05543ea806500f6025439587c50f8e175c1f98229020e0d7c45f897f124620d42e58037165215bc6fd8ce284531f5439587c50bae0d7c6c98b6708a6338c4b6409594be1de44bd407b8faa010c39e80990a22056c02780070012147c0aa867f0c7a050c18f8f0107e60fb404a8107021201ec3bc88bf12d2259449188350b9600dc05c84750bae08a4590407b8212041c0ad87d50a2219fc31e814307da0fcc0278f01063e) (ReplayFast.packedGroup 6 0xba238ec1f70e392456366898280930124797404d815201320a2c561028919763eb865c8fc71a74603460b8c161f8a3f3c60b0fcd15ae305856a8ae3182c2b8456d8c1615b22eac60b0ba9174e30585d28fd7182c3f5450f8c16143a303c60b0c0d181630586048c7318e448a46338c66245231bc637122918d631a89148c6318c448a463b8c762452110c2211229089611289148423084448a42138426245210ac215122917c62f889148b7316e448a45b78b6e24522dac5b51229088e11189148aaf155c48a462f8c5e24522afc55f122915762ae89148ad315a448a46298c522452316c62d1229142628489148c4b189448a45058a0a2452281c5031229188e31189148c3f187c48a45f98bf22452313c627122917ee2fd89148beb17d448a45f38be624522fbc5f7122913f627e89148b83170448a45c98b9224522e3c5c712291f563ea89148b8b171448a42198432245210ec21d1229172e2e589148fc31f8448a45658aca24522e1c5c312291f6e3ed89148fa31f4448a47d98fb2245210fc21f12291f7e3ef89148ac7158c48a49958e4e2d024c9c45d0ce926363468ada9317167468a498989aa136433249879c5e28e246bc6f111ad0fce70983f283370f2c0cd4321865e0c8405b48d590962ad446a484999da21221ecc38b07b1010e021890f036525ee15386ef05c5256636d895892ef152c3e580af08c125662d58e14922b25dc4ac897712f6245400383671391260e344879b0ece194c32a87a1094226f401885ab1ef513461a084d092f70dac4bb49618b5a0272461c69911851ab63c183410796355c58c8b2718ce0b0c356495f8f122d1a4aec2f90e45256e15580b6876f33b405b432388c21f1a166c32312620b340bc83b692b31dfc519414588ba05124abc4610f89254e18883bd08110d6e09b83c11ad6353c1ad84530e1a099433187378d2e19ca2acc5590e6d254639386bc929b1a5c3ee833b0dd21c9c3ae49499d462c64137812f198d251e39e8cd701b9250e1dc81eb0809037623086970f8e1f143ae80dd03ca249c17d892b07ed07860a781e103aa10624a0c8f9070524fe05c80b6927b04dc58c454d80b62e4a139c2a904e5005e00b82a306061532382c2b50e0921462c68c168017002c4284849801621221dbc00b076d08ee005823a89bb002c26e493b80163b6a3a1c00b0e850136005804c83a7002c0e9493980162b7249bc00b131124c60058a7a884b002c21244a38016128a497c00b15c1129600584a48647002c1914499801612621efc00b07bd036600580d89257002c5174927801628aa492c00b144d0c9600583249243002c50f491980162d12487c00b143523e60058a12816f002c05b48f780162b5a11bc237147123d6745898491db178c65b861891d71de445748e9800e22dc3bf88ae901f1a842838be88cbb1cbc1f287ca84a3197412846438c86203a473ce01101d2396703880e91c71974643447d8cba11f20cdc19b101d238659f880e901b203440744ef89de203a46fcf0f101d236e77b880e91b32a9c40748d79db2203a46acee5101d2346544880e890b121440748cd9b6e203a465cb0f101d231e32e8ea6918b2edc40748c39c72203a460cb8f101d0e8e1d1880e917f37f440748b99bd2203a45acc8d101d22ce4fb880e91572ecc40748a9987a203a44ccbe5101d22165fa880e91072e84407473795da203a13cc279101d19b6336880e84eb09d4407445d88ba203a396c72d101d1cd639a880e8e631cc440747278e4e203a13dc27b101d1a5e34b880e8d271a4c40746998d32203a34ac695101d1cae32e88848d47197439b427d8cba09f233cc679101d19ce339880e8ce319c440746758cea203a337c66f101d118e32e8a6a88c31cac40743298cba118a058c65d0d4502be32e8460814f0cec609400b801622fa00ac32d0831004e2ca83288017029c05880af11060054009800b06ce22ec003836b11651306260850c90db1164436826e912308047c1488f989200c43294887826607bc0af48838efe2b1a000c007000121c600d82b28a4703dc2914863877e3d22430c28b01bd217e1f18dc090bb02f423c4853901636bc59387a10b4221e467b42e99ae60ba43a5485194263b22424ca271dc520d62888a76901f203c4bd48198d9a3852407c367139a1dfc51b800706d62462405c7870b221e623fbc78f15751fce39088a90bb6178c27488550b42187410088008f2f1ed438886190c361644274434b8266057c1a581c314d907a609981e902bd1d066b98e5c8e3b167c083816502be2b3464e8b8d0c321d0423680c102660094256843910c6206440887ef0bde0f4438e47418b3e2e02367c6db1b691ad62148658857f0afc54a46ab8db61e82348c6db1c7906f63c483b50682263c202835506ea06f417580c31c0a3bfa1dbc397076e06d20a1c6d51b5e1e6c3d087510f0e184c0a1466b8a26324a238c68708aa11c2321c6950e4e1d722f6c5cf0876159a2a9cde10586319c43a44458d3e1112291c58916f1131e01e84c708a105160a2855080fb146428b8d371b5a01f2013c02701c61fd20e5c35906aa072c09f44f7980611fa1ebcedd094212dc1df83d6896f36bc2cc84a1156e36c425b44dd888610ec6fb44db87962efa26bc78f1a6113463c487728953016c100816288eb0424628423b9456)) (q (ReplayFast.packedGroup 6 0x2a0629485310a261454085852514fb091450e4a7b90f23cea53cc77f147929de34384550cc9028605089728287050c2014a73843a02da04ac55d012929ae2c6863694bb14243b141418be6255a050c77d00c5025628185f709aa1974050863880c7050452e836b1222018c3bc809494cf0da44e24a6585f63592530c0b91431297e2eb8ab10bed297651e8a3500c625545758b2494b7091c2188656949b115433f863d0db6194c3cd8e130ed21e1c4f78a4b8276150a0b7c16f02e22872513c4a70ba9018e0318ac0846f0ee46bb421586622cda031c35f1322085411b873d00c626b446e83670186271211bc77d046d130e66f82e0842b0854560426392be26b210ac0631495062e2ae863080c7018c0a0c3671389018e5608063147a1df40898141126a055e5b883c109a505065f080d280c7018c3e4814107660f744e28157126a10140fa836b1221055e493808301a60f744e283f10722095c1b58157149a24420a0c06307220ad43e483b307e20fbc49383dd138a062c49a830301061d14202840303ce0c2c2618f1506fe050416d418b9472018c3e48ac111ba277c1ee83ed138a0f5c4c840638722018c1318a5b042a17cc00b8b07124e130c49a818b1c8a26441b38ac1150a289c4e24a5b8bae018c5608a85175e28f2131c367138a079c0318262842b2b041b389c500c608540f382639e4e2c1a10ac06306ce08544e2839104c60e1c58382a30766249c2618a95126929561928760898731b45fb4263938a28f430385850efa034c08982bf126908561c881e50705035610a8225016d018e131818b04ae018c49380d484c72b042eb8a3d1d36077c2c486071582175c1c88263016e130c4e28a3d0f060d7c5a18990898724c4112841884c70e44615418b8f86095c06ac391070616241c082a7129e077c14f80b7010e30a452a818b116e034c63682630986035252ac391070616240ef8381054e253c14f80b7010e055c51c8ac106ce271446e89df02fa294e49a83d709a70d7c4c8415782ae134a131c39101a630b426488b704c60b92031c7c71c8a26442c483911582005c1d983dd06fe27140318935144f23744ef83d714722a545138157134d018e0be88b704c6018a528c3b31545293e37c8f6a949b0ecc55185b894972a3c4d64a458d421d72521c6db1891002e1c78e8d0baa3a040054a3f8a06121a51bc5090c71269e284876082af1bf4375894e81870d041da898f080a030c0ab492d8d42269a270c5f70f911316038828c83a724e43b140d386060e5c6368043146e24b445b826309c202240bc8a3f03a60b9416d84c5053e0b4406980b683a7036461581d2947f0e5c4a7896b183a036416d4a37860606cc0dc817d1df91b8625c86a70dc1010e0c0804293071f84112821513050e8e22e8df50d2a0e8a519c225067e1062517c437145b219c43a4a2b97b6017a514c2a50de20b72513c7d506160c9420185fb1aa928962fb87d51a79050e20581c10daa1d2c0a182f9096d17863788f9887e71df44b9420b88aa13ac6d485430a8a016428c85e10fea1ff205ec0bd0415026e04d83f2922b026c48a46ad81361ab23f9c09b0fe50f5e04d83d690a7026c429471d81361c720dec09b0379050e04d814280fb026c03e45538136154a511c09b1951288604d8c8882af026c0ab44b7813612da2d8c09b0b61056e04d815a8a93026c2a44a1f8136392250ec09b152119de04d86768537026c14d4a1b8136376242bc09b10ad286604d8fa2942f026c6d94a1581363d8a327c09b0c9d284e04d8a829423026c6084a0f81363c8a505c09b1e65281604d8d8a93ff026c69c49fd81363a22103c09b040d27ee04d8a8093f3026c71449f7813636ea4f7c09b1b5927ae04d8c7a93cf026c70e49e38136389a4ebc09b1b61273604d8d8c9393026c6cb49c3813636e24e0c09b1a6d0f5604d83d4937b026c6be49b9813631da105c09b041526de04d8c8a9363026c67249a981362ada4d2c09b19a11b8604d86e0873f026c1cf49a3813632b224ac09b09291fbe04d87ee8ff7026c3fd4879813621e243dc09b10f5200604d8800902f026c40b48138136204a052c09b0149204604d881090eb026c43a47fd81361ff2125c09b0495263604d89bc9317026c5c5498981362d2a4b7c09b1661097e04d825e929713f431d490d8fbe26a21a8c76f06a219a238bc505090104a60d38039099a04a44f48f5b0031134e19282e4892323f4003894a891f17dc2af854a891716745e140a38e2e0c3c3a740a1842a02da04dc491091e122c05180a10136270c4c484d289b31df408944d58a0a089431c44d39372287426c89b9143a26c450884d509a624344c689fc921b24344d88a11134628a44c58502921b268c4d289fd136e243444288b9127124364d189c9121a1f644db490d92de27044d88a11000e0dac48649c9934628a44d8898b142126964d88a110922123c24580a30142026c4d289c39a1226e63be896e89b3136451249898cfe262226cc9a31452136426986cd0d121d224dbcaab14590e8e28185630be211741d184dd08fd262631e8988936b13f42e086309367142449249b18efe25ba4d7c45d1be9036e31a80db0c6126a62e387ac934f140c3b249a589aa134c4c649a38ef225ba4ccc2751325265e318863b03b208944c1c0b712421cb43b142e99a1e) (q (ReplayFast.packedGroup 6 0x134263880e8d8b1c5422b886f10d61b14588874b018e139c40083d313991b1636286d71ad2361c43a4ad992c600844ba419b8f1e066a1c9c5d9072507260f783d303912b5e2d28b80948b1cf45678a44958f1b343448db48f8318ec3e086329583031c5104abf8d062ae2358c6b11ab12aee1de8f6692ab07c41df8408871314443448b2d086610d41c48953077a0c443a5875105ee18441aa834307250e266b783888bc729c413583bd14e907466a683bf06ad01461028050839304cc0e485e303a1251621b802f004a05920adc789076a0d04061879b0da6056a248c9450efe12444aa418f801a063a55bc0071eae35343fe881f104a3db4294852b005e038c0864a83800e044a533c7df0f59295e3a482ef13f527be346802118d20f442ed87b910ea0bdc38f886b1d860d5422d83430fea27bc02c8476947f11ac3cc86d910f5220e3ea84610d2e1f2c44185f708bd2816516843893731e143c38874913b1d2c44e874893332484504492b8bae18ca47ec3451a91124624888fd06d62512248c15509220d9c4a248b58fc224b244ec0c713f519763eb865d01aa18da442c7d51109177e332866905ee09b22e1c5d70bbe170c2b187db0a0618c243ec699133121561dd8404906b1f54270451d8a22177c45a40ef81de04dc28e481d8a0e0132408c5570a95076e0ed858a8dcb1a8437248038be616dc31b46b584861ad23dec84710f51e5e5758e588eb7332465d872190f2375a372c0730ad228fa357c97300022602339c50901bd198e36886528cc325d43bf8a308cbf24ac3e4460b9a7e2a0c6c445678d9a38f229fc5850c0912c625a84b108e5084e1108213016d13d62af84e10f8a036c27a86348a771f143e484f59256249c18381d689d30884272c5050c7112e649384e0885f0c4c18687fc872f0e5c0888c2d124e0fbc1f882171e29100631b86350a0615ba1b4c5630a0618ea1a9c7e11d1d0d3e3bf84d8859b1dd43bb811285830f042104207830e0e1209dc5030eb5025e28c813b0a8100862ef82cd1882025c01083c10582364c10389d106d22472166c0210582025c1e08abf059a137c09b820708010b363bf8a66840f177c7238097069e14dc78f87830042081c16684bb0b4216441a9853b0ee610bc357845910d621d21a9c3590cc6116443488790d4e1e6a166c5df069e0f441e98c750a7e197c33184e8840f0d9c04b83c1058227443bf877d138a272c2ce883480430b0404b83d107a60f2c1e083b30a6e1ebc4b488bd12fe25944b3878306a625b4010860b1c3225f43478f7d0b1a16942c885a112460e346b087971ae6079c55a841913720b3436a894480430b044bf8969117a0d4c4b687831ac2025c1e983d1126613942ce85a10b220f042ef82070c3613b44d889a9103a1abc56588ff026e0082103c2c112fe25a445e835312da1e0c6b08097126613942d085910bbe0f04103820103f5081e386834f117a25a41e883d30782081c4d481370e360d6434b84b889cb025c1e883d30782177c60b861909761854353820709ca04dc67e89a886a725a445e82c112fe119438589730ef625e43c1809707a20f4c1e085df1ac219842c685a50b22168449184f5156a0d4c2b386cd0d1226e22b3c96907a225f42b3885486a7177c04b834f0a7e19fc27483530cc615122b3c3cb12ca0f044b3838d0e1a0d3c352871b0d2a12e41ac813711fe159c08f804309b913d62ef8811100235cc4d4887d10de1c6c27a84590c36100409b82068cc311ac60b84bb0d9a1b6470b4039836600e40da42c1812e0f04160862b8ef207ea25dcab70c3112e613283531b0619ca164c5b30c310b062ef81370a8a114c04b834f06b2099416085410ed2358438686730cf60f441e98f1911220294453884518ea145c3b685371e3e0f041378eff045a18ac7be8d73097212ec4dc82c913f518ae33d87210d4e1954349869714ad0b0604b85df058204dc1a785410a8a0d643b486631ac10d3e3b8834f0a8113a627483588a7f177c3b6842f0a7d13a63158f5485830b0428880970bbe2c84781834f06a610bc7aa867f1df110be3b386611ac10b0604b83c10f2a2b040fdcac911fd025e6c285df0a6e3d9478f8a6d15fa1ef458d813d0ed21e343c5870d06aa14fc13282f708a6198c33984e90cf6185404b8811014a0e245028803108a12cc23d805d000609ba04bc5df15fa1e347b285371e3e1ef43c58a6d027a2c6c1aa82f70ed214fc33184e90c2a186c132870d08a619cc33d813b17fa025c55a8de703f602ec23d84b310aa1fec3f788750ea2223444e85b3085a10bc37287f5045a08cc1604ab7818a185204bc0970bbe14dc78f8afd0f7a2ad43b4878d0f1614fc27484590c2a21a44358879114612e43a88720956b177c79e40bd82be02f40b048978ff6225a558c7e11585113627e844c95571bdc4684aa788662872550c8f9083129e64c58dcb1025289e336875e91531cb445449d393a62602354c7850f361aa43538a76893b127451349d393a629e254dc6890d9a38424e9c36b123e001c1b389d28e7f115431e842d0a162f2c5c286650d022c7c23981cd05ee2c8c39f831e89131a84281848895230ed42024a7d8dba1b2453e4a8d8d1a10b43298e950cb2350c3b68641005a040c29487ff0b2e16a443d4a898b5614c2542c69704f622fa541c2f7063d) (ReplayFast.packedGroup 6 0x25cc3578c67058612e42eb803716420ecc09e864f080512e64b9800711fe21144be86af0faa0b0c63389750a2225a445e89570f920ca41d98403080a1b94327896d038616ba1d2c967108a0d3425c89790ef625cc35780070bee1f5447f84e10f8a157c397854f074a3b5a25cc845056a1e5432386db0d962bac3c08a8f0f4226042ab89650b1a1f5406d84b8908b25a445e832312e61dec4bc86db00a6202c42287a08d971e54432432397561b7c3658dc3142102766e18053141e168404e40378e9a25f42eb834d056a1e542fb87d512ea0c8c3e383290e1a00dc47f86e512da29dc3b685ae8e9b1ebc2eb8969117a1b5418a8897000e2eac2fb897507ae102c59081bf00a637841618c671e9221e4627874d11421a0c3924897862a25a445e897302861dec785488d8de21af417f82a707ed21964b488bd12fe124457586db00a61e844c0879b0bee1e1c422c5a1141d21062c68da4906b2dd45b7802f02191ece2d08d188027004c44b8cc28cfb0d041e58b1c8ccb3a1c25d88128cc730542484661821204044ff45df88aa358c28545dd8202169c4ff457f87660f741ab834112c9082e22a854d1ba604dc134826b041515f63668bc48a3725cc28bc00711fd123e19a849088cf1ba47894407871612421d2c7c907de249c1098a36863f3c340d742fb87de0e02164c2fb0f8d0af625d8e871c2d0a5e5dd82af05fa19c20e3c3a5092104d602d8479018a058a04dc63d013618f4346865708aa1a3458f8b8508aa1a3431e866505ee0914024866308aa18f434681c50cca194c2398d910dba27042038a1a81e311542d785450a321fd409e87fc808b011440387f500ba04c42a140a588aa16bc2a28517026a26a2031c0f10d1a0a5c031877f01e21a3414b80630c7a026c5c28969038e102c18980a5048a290c72c41c7809210145bf81c712fa1f54078868d052e018c72c84550d1a18f4332870d038a1b6c5a68a8f12ca09147228a4d12c5018e346863d038a01241fe82b513be018c51e80a10fa21f5451d8a39130e050a031c0490c8e19f45758a3914761f6c0318972852f18f40e2851f00021cfa078c0f11f6a102a0ccc20512c503c602484650816101418a80f1033228c414b8a4915d63af214bc777056a291c01b835f12e906661d983150092119405781990bee204441a8a388333071c4e98aeb15e20a5a078c0af033203c415e848f0cc10af60e3899f15d639fa0e3c3c113a503c61d98901122603c448d83c1123e17dc3ea897683330d9426f40f19222155c48940ed8d921b7443c409b8d1a296a024c09b00922a52073cf8d123901262be830d013607f434682bd086210ac20e87b10c7a03b40788f051af2073c0e3861b08ce31c4332804918921b2443c88a112b9012612282bb04da01240cc884101ce03a411ac6b110f103b6346863d0af20b2407640f18c7a1a340e282bd083a10c42be830d06261ff44218813013607f418f82351002226c21589a90d92312412282bb04da1fd428d83c10bde186c23386650d6203a40788198863f18f434681c50afa0c4c18688011136026c0fe82bd18e22e143338467063e186c3da85ee8afb2ddc04d420586ca23fa076c4670cc9026e346809b061a18f4570409b857a10ac216841d0c7a1a340e280ed0cca199c233809b108208e430e8579040a16cc44687fb0d923124122826d0472102c6bc83131025081636d8b4d141e0914136409b8d1a0af431e80ed0cca119c215842d083a071404d8843108e15fc43d857903e208143fe4579908a187204dc68d0c7a071415e841d085a10ac04d80ed0cca119c2bc8667086208d43b9857d10f215fe6f08af68af321942bc88790f0a1e2c2d9861d0c2a07c44fe8b388afb15f42bb8614846b08d46b3826c8af315fc2bc861489db176c6c340ed8f620af420e842b01da10b457b431f857a1ec420282c98d1a13b4249863d038a26dc42182c9063e1ed43d983c10c32186c2bb84670ee631c411a85de85931a3431e85dd0592186430d85790aee119c3b9823518e126de45189b70e4513b672784ed108b15d430d42c9839e0efc30d84670bbd08e60f88205102503b615a86470db62bac405823914f5026e15e842b083a18f434681c508aa2e143328bb105ee03b436d8a0f1892026c12288430bbd03b63468b850c7a115433282f717620af4218842b085a10740e280ed0626146c1168c490d921fec43d8d6f111a27f4164451b88aa199417b8bb1038a02945378a1110261fc46b385190d61029622a866505ee07142ef8049108a146405284078a8607342d740ed8d1a2e1431e84550cca0bdc5d882bd086210ac216841d038a1ec420386c90d66312416382450a36012428c86b101da150a28dca6f081608144e4440790f21fec43d88a1111a27f439185b3080e393c50b42bd8c7a1a340e286570ca6091c12282bd0db61b2436e8a7315ba2bbc43c87f10a362bdc57cc58f0a512bde5928af18eee08a2577c20503e207144098ae195c2100a576c5290a2a144c50e44df89be23fa570c2f91f110bd617a826c95bb1a3431e86570ca60af42054a738db622e64fa877912d1136e36e86c90d1a10b46898a8081bb22e4230869701ba23dc3ae41a18aae136a0b7c78f06ee06840b749cd8a26165c2944823842229ca226c5030899072e41181ca8daf0c5c595404d8a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e44768665193a2be470584bb0c321ff442d882b005e064c07287f5199e05ca25cc78b10ed12c63f085d70bf226643dd4235826e0fe430e8579112a224c2d0859d01de08d2240c5131eda20a443d44718426252a210c5b70be612e21fccb150c350fd6279880111010c6e31e87151b4e29c427684570d8a21bc435885914461d243a584f106350f6e346842d1502136c6a143ad8d4223541adc24309890d3e0378904866f17c431a43018a0a15ba177c5030d2a260a117c6e90e521af469e87c705fe17ec05b8939134d081619b849082ef1a544604149985a0fc478a4095956e0d5a03ec7831c6e0f0c210406f869e23fa032c6f7092101363a882ef0e9101163e287c912ae1c34026806512da02bc02288ff00de1dec4b9800712ce0f8c4b1817708e225d2037c8ff076625e43c0863d14ee25d42aa8811025a01bc551896680df0f8c2bf8962808b255c032896d0d0e02bc02687c50e1a01bc3bd8973008a152c4ba85df06da3d844bf89730e7a25a401b8548808b255c032896d0f8a1c3402680af00de1dec3e4873d00fa15ac56480451ec101f64b980af12fe0ecc2aa855f025a05242ce8963162e0d5a037c9790f0218f453b82cf12e901964ab87c900ca259c03789730ef625e433f863d07ba25941f189630682249405c833f076625a4425836d0d7e23fc624865300622862037c04d12fe1f24032896707ba25943c483e312c62494283833f0766147c3c0869b0eca1afc618809509aa25d42b4857b11fd0196232804d12fe25a403289730f02191c037858d0b3a138425c406f98ce1e743d08bcf188a1e1425a802f140901963e2872f0f9234f403284e1097226d42da8c6080cb0ecc54a892300ca2a8c47f40659dea17b46308cb300ca0812026c9570f921e543bb830112e619fc026807d12ce3d2c037407d92ae1e54180877712e61f2442f807d12da258c33f87af117a1cfc0bb897480fb1f241ee896510be258c1a08925067e1e5418083b30d4223541aa824304ca1312026c9570f2a0c0433f87770eea1f14397870d0f92248c026807d12ce212419f885f12c605dc565884b02ce119c3d3822e82ef02bc2aa812d0afd01f60bb807d12d90136491867f0c7a25cc4ba8329075a259c003807d06b623fc4b68927127601321d6c9750652249410d833f14ee25b440780710a0e131c06f435b92ca25cc2888923076625a445e800700de23fc333820503760fd44b1834104d61dcc1ab8ab70f221e4c2c6859b00f226a474f8490840b0ff41b283f682ef1f3c1fe8d3d0f8a1cbc0bb877712e6001c47f85610a9e052476b41778f9e0e6c1798620807f140c01f407d92e601bc3e7807d12ea05dc3ba8979009212446358923152a167c52f8e4082ef01bc0bb8465015e1f3c3ca800711fe25a42c685290a263be40248681040a0d6c52f85fd12461744630435b8ee21f242aa83b3025a05241ab8962840b1cf43528d3d0dc6302a0bbc795085a0c0203ec9730f5e22f40bb406f8f5e001c47f88bd00fa16342db85c708ce3184512897506521444294842900de25b40bbc73f1e8101be39487cf09c2140c240876100de299405b82130e9904d64b98007040901f603e80f18eee25ca03ec0f10fb61dd44bc867f0f5e0ff445e800711fe01f4281896d0e7e25d42fb84f480fb001c47f87db0eea25e407887af00fa084c39787db0f8a1f1c2f980d908ce1d82078c7db12ae17cc23380dc80fb19fc4c088bd0c6e18ec2fb84e112ea1cfc4b6404592fe22f402280c312c901164ba897f07fa00dc248897d066203c4194804512da1a84270850307b611fc47f8429000e0d6c4b9898102ee1f544bc892d0cfe18f475d404592fe0ff401b849112fa22f403e892306061aa409a88ff04323c34707858d0b8a1e743578787008904d622a868706b604dc1b881350c1503c64ba897f07fa00dc248897d066203c428183db11fe0d6c442898081e325fc1fe803709220cc41fc407d92fe16644b488bd0d0e1154354804513020f043c18b271686101471b84b10759011622a868712fe25f41988969117a1ebc3ea889708ee2c7c23984e3059625e45c28ae30c7a09a413580230ca601f407884b1008a179a44bc97d12d210a43f18979170a18f4215888384d629ec53b43f992fe25a434b82c11302220c3ea846114ba249a1edc97f006e12444be833112ce0d344b486a10a061b9419483db07f21d8c3ea82c113010fe646683310d4201cc46f856909121b9428189670e5a118433682130d5e0a3426e84430e8624dc08a80b707f20b4c5e943db92fe22f40de8964840f0f6c103438b826e37246554335866a0e2c20c44c3867e1d7a199c33301be105c26148658036004400c842690bb001c48b48459226001c518425b84b612423e0c6d50e951d362fd863883871a3c5e241bf838606fc536449f88060c4c6f08a0b1002166450f849f10f50316062885c8d97079c495451b880a102c1df864e89c315a42b1851a8973140c3ea8630807f084c31c403792ce1e544b488bd006e1cf444b801d13021d3418a86d500a6100c2058de1007e319c1d983bf0f9a26a43868e60874b25e4346896c806f25f44b38845074a25d425c877b12f21b6c5758a8f0f421e6c4c089650b1a1dac3ea84e1006e1f22270c3b3124e10145c3850903ce23fc2b287c0897325d44228969117a) (ReplayFast.packedGroup 6 0x8bc3ed8c5f0036004400c85e7129e109421383470bae17dc2fd8e67020a22242858420820b140c16481048843035c4a342c98e5e0b243b0434784421f6c4ab822f03ba1ddc4a78011003600642138c5f0bce026c3e2854b0e5e20ac01f85df1111088604d87db0441077604d87db068d035e04d822f0fb61be406b891f18be17cc11040d783ba138437c86bf013608bc21080d70036004400c88890eee1a0445b40d78fb617cc3bb80a10d02035a210c22f0842006c00880190bce109c37244e18df21bcc04d822f0fb622941a3c5f30b6e088631a80db0a75077637c822f0fb6255c2f9801b0022006421388e6813708bc39e81dd0bee17cc3ba82210df20ea45ee801b0022006473385e7084e15a42b28889149e026c473422183ba17dc3bb8779044215bc27089668443251c0ee87790bee25d43ed8777014207742b487790bae0d1a0eec22f0fb6255c11084fd0a12140c31487750cbe18b42af80d70f921f14386872f016e07742c58e6709b6229204dc09b114918b63ed862d0e1a1f12316c7db044218a43ba89570a0602bc27e822f0c5a272c62f89bf0c7a29dc3f489c68c5b1f6c4ab82210a0602bc31484fd045e179c3f482210fb618a431687770801088657a89610fb6255c11789c9000e3e342b4855f0442035c31b88030b8e20ac2efc6870bbe1dd445249c98fb61ddc0504961845e25842db85c711d7006c008801911d525863ed853b0c6d247e2db85c718bd08be3ed822e90df244c4df409b885a026a415c5b70b8e399a3f6c7db0df2171c3b0894b059224622f5c32104b20b6a04ec991147623744ef809c877f258c01b897e86ef09644374125824a21ca177c3410bd6224c415887902ea1acc69741318db61e7c2c685ad06d2079c17781310c7a1fb2148c5991bc21b6c35582850f3616b41238767145e194a0b8c9c9077e102c2cc89610c9d05b63c4837506ee1e7c148817102da247a4e4c053080a2dc40f5849e828305044e94219843221ca4e0c0b911f126e631d8e6d0c7126de2c685a50a6a047e08f8872930337bc12f416184be058249ac2011bde0592494c30310e521f62b0887c8b8b17144394923843e21ca47dc9810fee2592466c6fd083121ce47d88731269222e3f080d5066916ce3508440886f12cc21b8a2f10ce222c6f085b290e71dfc49147ed8caa194c12382450fd909fe466827f10e51c06259839e8dc32c9c3c187b9175e15d4370418987020e0c14f8189030602dc3808321010e0b922a1c9290a8512be5b5839f095e3b12497c45f11b521f634c807310fa051449749ab8f0a1b0c6184393872628724d3c79113c1267e3b38793154e195a4ccc3bf1351261e198892c9253073439048fb930e24a400388fb06d6248a290c67f0c7a312432988fd111e148437f83430ee5261e1b3892292f719fc31e86db0ca61dcc290879e92ef0c1c109496b8c7618dc2f8856e826304c407f815e84e313f413849318fc2155c2da85f10c6a03542a5892b815e22aa48fc801143d246e4fb8e4b1371245e48e80071475244e48580071401217615080b6902b141c5f140e981d22052375c95d05ea199a2f3c01b10b90a9615286bc864b217c37581a902f20c942f349118682353467d49098a2a040c29548df8c261d42028c051193e254c6b748cf930a264400389008923124451a488d886a0424568485d8032004447488ce8bbf18f42ef449190ba272a0a4c14909210cd619a849086670ccc24842b5911a124214bc2b5052d235e7d0849081a7034c24848d5955612422f0c5e10921234652a8490872f0e5c24847458e8a124210ac215092123365148490918b25ec248489b91ae124200bc01709210c86190849082530ad409448999132124244bc8df092122564628490910b2334248488191a2124200ac01509210f661ec849085a70b4c2484877856a3a92439cc2709210b2e1658490856f0ad415b400980121242437ce7b09211f8e3f1849080f301e4248485f9cd6124242dc9ab092100a6014849087330e6424843038606124201ac035092121266fc8490905321cc24847819852124211ec2b504791d3615a89e88e3330dc2484709856a35c2168c2d109211c1e4b584908e072424248470193e6124237ec93109211bee56284908def2ee424846f1856a2eea192c32509211bbe60084908dd7307424846e396a61242041c08309210206040849085430a8424842d785ae1242153c2a709210a96152849085b30b6424846c58de21242357c6ef09211aa615a87088ccb0ad4383408981121242151c2a309210cb6196849081270ad404942b1856a0ac2157c2b5055d1886552849085c70b8c24842df85be1242170c2e10921023e0478490811b02342484087810e1242305c701092117b6381849085bb0b7424842e585ca12422f3ca7f09210ec615a83b08aff1bac24845798dfa12421d4c6fb09210e461c8849084b30964248424f849e1242197c32f09210cc6198849084af095c24842b98752124214ec2b9151e0a72021c5bf008515ae0808ba28a9335ac229880c89eb143431c425584aa1242278c3b314c223e226dc63d14ed135618386a28977041c5ba407b80f60d9c4be407b939e25f425d891b000e01ea25dc36b12f9123650a81cf0e410a7e14f849085b70b6c248419386ca26120b9c5130bb61e3424687b70e32)) (q (ReplayFast.packedGroup 6 0x1ec3d8868912da01a421f80410486327c1b281431769018604e897f073604d4007806113ca1bc43d28e4480c302744bf839b026a003c03083810de21e943e3406192c602744bf8ee90b1a00a400388ff02360e6c78d81350086007c0c883b3124e01840ab8041085214c45b785290ee214540e88357021a3d4409f41578052001c47f806112c61a94007800d013a25fc121874304c225e40a1813900f625b43e784671272212a0a1c8bd12d20c543688c5b0d121d44599865912da138c1c4869919a6120a09ac39b0052001c47f811b01121dd478d811313a607b449d88331dd21b1425840d391fe21cc0708b0d106a25d204ec0290b3a1e743c28d131b862eac5e784b510f6027445e813512c635e41de89c313fa3bec400409d8b3a1e746e18bab179e1dac3c2841d096a10142018879013a001c0cc409d969e0d54175823880931cac16f402987e601240a1807b0052055c4e980d3014202743ea40d3828601ec0ab80d313a501260a1807b02ae274c472814300f628d4014815713a6277c33f826300920a440698a3a85231b6c3678b4d0d56370c1488031086d098e0a1807b02ae274c3ea80a0828728d401485930d1228ec18a89df11ba050a0f6c29f05f500a6014883682930964020402980522c92069c7cf014100a651a802900f6098c3ca80a107fa1fac03d8973072205241c081ed1cf2034c38341ed80f625cc4ef88dd14a5034e2e480d2829325cc1c8815713a6277c46e892707da0fbc1f8899107ae21cc06987450606087404185b90b92052438385eb116d00a605089730f2a055c4e987d5057e21cc0f689ad14a20c0c06982b9185a161c1c188b70ba605e401441ed8142055c4e987d5154625cc1da84d282af055c59283f306c1055e1fe8b250f2a1ebc05087e50e7a1f9c0ab81ec83ff0a9c35e41ed864a0ff405087af0f2a1f9439e89ad0776277c46e840500fa07fc0f68a1308050c961fe80a1135a1e3c3ce87af0f2a1f9439e83bb13be044c32386e082af01ec05087d513a600cc51d87831d3a25cc03d80a10faa274c26c807b12e60554192887301421f540ab89d2864b0e4406985b90b920c942f345f78faa274a2fac5f713a512c6190885a82e7163c0b940938f061f842848225146612c41d986370f7216343868c170d7e024a2efce7910e50b8e1c082e305ba033c49345bf837221ca2dec3b311f2103c40a87b885ab0e3c3ee848f075211c41ec80b711e20b5229dc6c91c85130e203838088fb15742f8863888e3141c77044018dda388453143fb8a0e130a1dbc5bf10e509363c18d6082ff16f4439414f853e035400a41058c8a3ce2081c97f12be259204dc91713a1024e284833f0ec100e615086bc8067040c7c680330fb616dc08287790eee1dd401c88730252053c0bf856f08be026c049838f11f21eb435f83830b1218c43ab87530cde09740c5897281371ddc0a7810302fe15bc082809b0fb602a428482251371087e396875c812705fc3bb809b13a6053c01987db0b6e04143bc803910e61bec3ba8573012505fe0a78103006616dc3bc87770eea17c42c5821f09c605fc54f855508a6093216ac38f154109361d2897312f22b6c4b6421f843e1f6c0a780330b6e1ddc081896b03ce17c401c88731f1a1a5c3bc812902be04b423e421f820a1f6c0a780330b6e1ddc081896b0be2162c4c180af06c60b520c5c9791d2a25b20a7c0330b6e1f6c281814f0be2062a0a7c14f02ff0d8c082414f8ef21ddc4b9850300661f6c2db87790eee040c7c6803910e604a47c28963026e057c0f3824d0c6d04a608389728073026c08180330fb616dc08287790eee1bec24d83a7043e1eb40a785030c6e17d42c48921007206cc0da841902520d8c602414f8fb600cc2db8105074e087c3d681030eee1bec24d809b12d614243ac8039083216240c0817b02fe0f7c20083fb029e24ac2aa42c98bea2a1a081c36d0209024e4b488bd12f202844b2897512da1e3c288842d0a5a042c08189db0ffe1cec54686c910f500e61d381b50072024a082c77901361f6c3ba8777020900ce3bb803281af159423840338ef21f6c05080330eea026c06b422f848e29f2082c0a101af274c54189668067035c37482c910e60edc1c781c70a763e343ba87770fb608bc04d89d30ef202844b2896d12f2041c5b180330b52041229dc15509c31de4210c3fd03f50ede3bb877912e61f6c37487ad0ef20db47c6822f0b1a1dd41648873068f041c2988979085a25b2164c7db0b960e9c7464295885a10cc21a89a4845f0cec49642218c7e1b2432a416f820e331206bc77901ae026c4e987db18c212ac2e3890d1caa1dd437d838f10e625e44b2833b125a25b41b68f8d006604161b188bd12d2258c1e583410cfa0a540b740d78df223aa04dc0d70ef2026c2f984668137041404d87db0cba26cc3e4410581ae1be404d822f0b6e0d9c63040d781360db404d87770fb6088406b80d50592197408285fb124222d2164c2210fb6026c06b80d510061de411785c718c1088604d8509124a1f6c3e485fb076d07762db8c60820b197431d85f70add035e1958c1e81371f6c04d80d70eee04142e3877509fa252c11087ed0592076448c85f70e1a118410980b70eca0ca47a3867b092221bc31e87af03ba23244e2873f138d077653b8844820b077406b87770136) (ReplayFast.packedGroup 6 0x32e5418028815b03442604001800200a2055c029138902a604b89d0813b3da41ca887319421cec4b28341076a269c20289a9032a1e4c2c14097806601ea04ac82310e502362e085e681171c3461989d280ff17cc4e94079895e1e72034c14d0bf2153a030c5b50bcd01463bb8040808b1f444e94041813a00a4003897f0082259402885d700d201ec022806080d3001c47f836512c60ed41a0835506ae2b7c7bf806905d6254c55d8d9c80d3073445e8969000e2adc2c7859b0c1e1dd420489790632205c4d488271eda269a028c069013a25fc02089650052001c47f836512c62b7c1da834106aa0d5c45e896911f601e403d8ccb00fe0c4479e8ab70b1e1dd44bc805103e2022c31f89a8811707c44f389a90f220d2203ccadf10e60ed41d480790f9e03742c6826b156d01fe00388ff06ca258c1da840906820d5c56f88bd12d2332c7bf808b13fa01fc55b408b9efe001c47f836512c60ed4204808d06820d541ab88bd12d22aec133874f0e961dd4309808b12f212042958529005e038c3248651133e1dca046c1f107721022045c6c11e8101fe30989eb0e9e1a9c3a84069805201044b28237013a25fc00388ff117a25a4034858f0b361dd44bc836512c6263c1a083b5142210bc1ab89a7104a3db2034c965000e23fc02881fd06ca22f44b1898f06820ed4186809480a3001c47f8a911ec10106014809d12fe001c02088731566175c034811313a601445bb8315008a01ea028c029008221cc2cf83fd013a25fc55985d7000e01a408989d3072a011403d8e6912da07f44bc868900fe02a430e84e311fe01443d287a300ee022c1d983ed0f7e102415a830b0e8e0234630858b06fe24dc12782e2811b021c26786b505c9022e1ca80450f020e0c1c087cd115e24dc1538251028a31844ba80871692133a03bc0a906420232028c09d12fe00a402088731566175c00380690226274c1ca804500fe02a403b81fd0f921f141d983ed0812258c185808b1136225402885ed0f4e31842c5837f126e02042f5405180520104439859f013a25fc55985d7000e01a408989d3072a011403d8e6912da01dc3e2808b0d32225447f807f01523b440fe85a312f21a2430e84e3117a25a43d6808d115e367c0a2848312ea19b45ff8050811b020412c82e48117238c351849d0f5901163e7804480ff02744bf83950052001c034811313a601fc3e7823a80ff02744bf83950052001c034811313a6249c3c08077016e0104439859f03fa18742718ab30bae01ec734896d07020e0c3e482a70306061c4578c61011a17b421f87a5099d01de04e897f072a00a400380690226010e0f689d2808302744bf8775008200a400388ff013a25fc1cd811313a601fc02183ef00ed01fe1818397115d010e01480070226274c04583ed12c60ecc04e897f11fe01fc054804312763a4c4bc80410736025c2288c610196033c37480ab0159033e01480070226274c35e88b30e1a1ca42318ae500f5032e1bf82ad063d02b63528043008200a404e897f073622f44b486bf0dd23d6c35c807b02fa0c543d88689081222bc4b687510c2608ac27184e701be050c121824704822bb41328275050219345fc8668812f00a400388ff127625e404e897f117a25a42e88eef01fa3c3464e80970d7e1be474b807b12da0c54344840912aa2b943a8861315721c345ba8cd304ea19e2045c09d12fe00a400388ff0226274c03f804312763a4c020839b070230b44578303055a02b463081b901fa022c04b40ab80f63b443d8896c812f00a4003811313a625e404e897f0f5a1f3c03d86d10f621a244b68e1109f63262045c08b005202744bf839b000e23fc49d80430702010461688af055a02b40dc80fd193a3a4c630830312f222f44b486bf0df238c403d83150f6225b41b28bb5090a255455f408b805202744bf839b000e23fc49d80430702010408989d3185a22bc15680ad037203f47498c6100fe02a44bc860512ea2d9c56a896d085213ec26787a30f9101fe05b89271d8d010e0208029000e02744bf807f008602a40bc87751d6a044c042c92713a501fe0148007073602ac3ba811313a6249c03bc381185a0aa44574043813a25fc3ba804280d302745694043816e033c04280830052001c47f809d12fe0e6c089897913a601a463082f31cf2010c0c08975076603f4786838716ea2d9c11f896d00ee01ec18a86d10d12237c20440778f9e0eb2034c029000e044c4e98041016e0214228897901a2032c067808311fe24ec03b809d12fe0e6c045807b00d227941c0838712c60ecc0be81a7115e08ac03f40698052001c47f82ad1e1a01a2045c4a70f9e119c74c407f8d4a00a404e897f000e23fc45e8969062a3ddc3d8868908121d2c3a8896d0e1a184c30886bd00fe25d45b78097086a0e243f885e3047101fe2b081690f46151c3e24069894e00a4003811313a625e4020809d12fe0e6c0c888ff117a25a414786bb055a22bc0708b0d02fa18144ba88770f8a14442c687cf0a5614a4069807b005e208418a86d10ff2091416240418052001c47f809d12fe0e6c08d80430082022c03f8c610eea044c4e989271d6a0e040bc895a808302744bf8029000e0104030c2cd13a50106014800711fe046c04e897f073604d4021800f00c206e43ba8217127625e449383810de20aac3e38c610f9e))) (q (q (ReplayFast.packedGroup 6 0x7940e9418b831602820c8c5f705f5061612082e281a7179c62f400d8fba002c11b82eb053a248414c80b708820bec006829108be0f8a006c7dd001608dc175829d12420a6405b800d129a21941f1400d8df214043b0400b8fba0f6c34a800b001a1ea4561400d81a6002c1d083db00661c9c39681910a0e13e405b800d08ba21943368c6f03b60d7456c400d83221cb41ed8507016e13e4393800b074200cc0c2801103c617fc00641e381a61cb41ed81910a0e02dc27c8727030a00440ed800b074200cc2aa800c83b7078c0ed418581a6064439683db0a0e02dc27c872700160e841b08777040e087c00c81850b16078c07d421f87b61a5400583a10e4e064427c8c61094609d433a420786da049a0c8c1910f52002a0f0c80f082e131c40e41918fba132a069c00b07b61a543ee87ab0322034c26541918656087a069c4e300660f6c0c885bb063e1734005858d038e0e3c0f082af01a6399c2e1861483c306442dd85cd129a006a0c8c3db03c200cc34a800b06c211740c885610742081c47f419197b22a2c0c8420780160d8401981f70f5616343ee84cb09c618720f0c00b07420d8c56c80328167129c05982b1040d002e1ed800b08ba00cc3bc800d86c62b62005c36d07b61a5433a82830eee00cc1ed86950fba1dd4005849b0cde08fc3a982970ada19d425383a90e12236c19d872d0e1a15cc232873d090638c4263800d03c215542eb85890bfe0e1c05b80b901be079c7b887b70c3627643c58a20847f002c3ee803309a61eb4265858d09c608fc30e429788fe2e6c243423f83ee3e32005c3db0d2a1f7411f82fd0016238424c400b847e1ddc1ed86950fba13643368bd510ca1ba406984710c86002c14b848e89b308fc17e83db0d2a1f7445f849989b6006211fc3db0fba1a5426c823f117e126211fc695047e19b40698bd5003513661ed86950cde0f6c3ee87270933136c00d42fd8eee0f6c3ee869509320bf445f84e885fb1a543ee84d90a0e13e400887270dd2034c005875d05fa0abc24744d98d2a1f744ca84d9002113a600884db89f2136637c84ca89330f6c3ee84a5084e109424c84d902ee1cb446d880f067621f405b81e10aaa07940ec841889b31364019431f8ab20c7c4d744d99cce008446d8c8287b71ddc26c8033152e1f7405083db0eea1de44bc8b6509a61afc74b44d98fba028454b83db0eea13643bc83a489b300cc2b987dd0e7a136426987790d7e33ac45e8969085a1a5c32c8d430ca600b43b3876d0a3a14a42cd89eb13fe21d4404810110d6116c77844d987fa041c31544d386c2134a26ac4c11819134e1db87ac87b725343bc83da89971a5c5ae43db8eea0f6a261c361067a1eb2260c58d0b3e12ae1b087ac87b700cc45e896912e631844b6897908ce12ac26081c706c2167c1ed44c189561f743d6858d09960cf409c83db0486123c17244418d2a1102014c00700521e5c44a44b5939610b456344b18aae17d42a7449d829e130a242c083036912062eb812d119504ee34a813a88ef07b41754463823e171429a44618e1a175c17d44518aa20c7e0f1831e888b05f445d443f8e1a0b8a21bc17d10bd0eb62eb82f286ef0a4421742ff843a01c603885050106037a164cf9706ee0e0c1c382ff05921c0c0478391075a06d2164c38d0b160b245fd807e86ef3e5c0bc817d03020c8400b88bb00d602241bb80b7043a141406f4121811e0b9208bc121022e22ea217c2fb09aa0bca0acc15908ed1026229845d1d56271a200cf9702f20e0a1f9c63501b6084610880b687e302ac1f7c77f12cd0fb610e838d0c6d0f9e49c8de287cb15fc46843e38d2e19ba1eec24105d50ee638684db046d0ec628183690d4218c40ec807f12722e5426e43ad843a243a0c8c1910ba9089e0c88226874f06441d84091832202420c6c1910319049e0c88126835f06bc43941b5836a21ca0d8c1b110e506de0db8872836706cc43942b9857221ca1cdcf6910e508461088872843b087443943978b9621ca1c8c5c910e50e362dc8872841b0834439420f841e21ca041c08310e506ae0d58872835b06b44394089811221ca08dc11b10e5048e091887282430484439421b843621ca10bc21710e50e261c6887286c30e9c4394111822221ca08cc11910e5045e08b8872811f023c43943498b9e21ca19ec5d110e506060c08872835306a4439417b82f621ca0bcc17910e506960d2887282fb05f443943258f5e1f9a18fc7af0c0d0c663d7873886231ebc30443038f9a274a17dc7c513a50bce3e489d285d71f1c4e942e38f96274a166c5fb13a50b2e3ec89d2858b1cc44e942b58c02274a155c73313a50aa61f789d2854f0fc44e9429d87ce274a14cc3e513a50a462fe89d28503180c4e9427f8e6a274a133c3dd13a5098e1f189d284831cbc4e9423b8e52274a11bc46113a508ae3e189d283db0fb44e941d18fae274a0e6c7d313a5029678c80a48027330400941bf99821d6a0dccd1315d902f664780bc8017002c01941a7853a0a620ccc63d111d061e7b28d9a8307093c13f4169838206fa0abc7910a7505363478b88828b107451741438d1615f201fc569007d04fe2898af8826b00945154113867a16ca086c33b1169011e2b484e8804f011c013408186620b2a004c08100110386323840081bb1a6c44f40d38dd22542067c2610889) (ReplayFast.packedGroup 6 0x257c4d043798d121b3454d86610ca5084611b8880811b0e8404689cf159e259c1bc89bf0d42140c4c3876301c608421bcc0ab04ae0ae41b58905137610b41498d2d0d7e1b1c36c87fb05ba0b94417828f010613ec4d0878906f20d7c4c24379868235041bc8f7902ea040429642118afe15e41208c5f00fe0fb41088636852710b469685010b4e2c2a046c0ab074212d436689bf12ce1e841af82c908de02ac1b588cf137e0dac48289bb11920b244d08293011a3102149c58d137623244e385210bea157400c827f07e50236288834109a2276c6a089a70c7a0e2c0df40618ac6140c04689b500c218c2046c07f011a089a0a0c5ad0525035e0a08885088231842e080d686d316ac5f6422786d2140c0ec822700fe0334102823b01a613742bc84ce83b717d42588557136a147406985b503b618d406d82268a3b08ec00c420587ca081406945198af2034a28ac23b059a187c1f2450b808a17d400c863512ee0bca283c9651f2e010c1ed80b701060874242844f8b7e048c27c41b181fa16fa0c7c42d0d9d03662b28463023e171410c85f706d2252c31a80d91e7e113c166807f1f2e063c0d84501885a1a3474b86590ca6350c01686410fde20e412444fb857213ba27cc92902fa22ba277c04307b602da1b9c3db00860dcc2df44e9860e0a9c05b444185520f72158c1d108820ac226dc6bf0219136607186308763261c03980e307621222265c137170e11544ae8d8889930cec34b83e385960f8a255c26707120e0210bc1e505d5083610b820d016e3e5c021449f83da1bba24dc21b041e010c05b40d98b8a159408f80d887430e844bc44918d6e230216bc181092206d2090c5ed024106d60c08485036a23e416b83848933117434c86750cde09e435b83188923086c4a042b584ce177a159c00f056617aa150c2b50b121bf424281e5083106b6247871905ba0b9415081ab035a06a40418089016e10645f584a4890f0e5c255403f807e18ea1d0c3a106ce272a23ec63701c61d82238c4190c4a1d8221fc349011e16fa087c003000a043a215c6830e2a1f020bcc94102f202da20dc13706b10f8e11b87630a120ac2191c3b30a8a36240fcc5d7087d07ae10d80b682e30c8c2d5879d02e2014c3c3878503f207ac16189a887431dfc1fe83a087b70a9c20043a186d612421b9c083016d0cfe1d982ea865725b434384551b1204dc188c36312c500ee17082dd0076024217ec96311fe04dc2a242238766079413382630a1225944b186370c760d042fa856512ea2e1c47f40c585fa30e403d897f117a25a4188896d0d0e11545fe8e510f761c3438d871f0bae17a419589790c7a0c7c58f80c5085a25cc2b2840512ce088c3f08be10c690cae0aa88bd12d21a741958967093e1f8c19880651dcd0cae71a8ab085fb2bf401982fc863f17a42f28c0f10021b641b98a3e862314dc1948afd0dca0bf661c807a857b23b415e42bb83ee1862158c1e50321051e2af82cd028d0abe114891684eb0b3447b426d80361c1212ec5f505e5087e54786cd133627c4477815a840f0ecc1d641d388ae059a0d1c8bd12d2056a0c8c23703a20baa08dc089023616fa070c0e1032225fa06cc0d908c5067e1d983c109de258a0c8c77701950396256814481c31dfc06540d99e7e16fa01fc01b0c721d842c283110455006e2c680330e7a1afc264801101b2038c47989f501c233d44248a590036274406585c5007e0d3c0fa80e5150a2dec4ce40e5989210142058245048e0f0c1e2831305761ff40cf81a301ca1fd201fc0e300663e9200dc03f00660364071873d01c21afc2c6801b030b00cc11440e380221afc42840d980221afc2c68c170b6a0044019800113a2026e1b3897e807f038c0f14011806617dc008809b048203642c285b5007e06145578916830b17dc04d8241002203642c2803f071a16d410f850312ce061423e80a10b1a25d425d88fe81b3026c10f86b70992318204dc5f70032004428185f703221d8c04d833f1242079416682e2813717dc0e980110a0617dc3b186bf0b1a0ca437280330a0617dc1f382cd05c6036431c85630f42026a0c8c6a10021061606a82990309004600886e7099206440198aaf19e9064607185850321038e019821f155e25fa008c0e30022087c4bc401181c6004451a8a070bee006452082750a16175c0c840e38bee038c12e82b081c700cc00882070afe1a9413685f7055e0064501858d14022dbc5ba86bf00362d5c219802f0bee0064501851111a6275412281910bae15040718a1d0f0e1e7a103c26d0bee1324157820711110abe136821f12d909b6019858d0d7e004400d85f704da10b4050426d8d7e210200dca0d14b228ec346842d1abd00662fa82fa802316d42fb84c90d7e1634136857f109222944328011003600644448283083622b4346879f0ece1da43c287870ca60abc158c23703a509b601986bf0b1a09b43d08a5884db00cc26486a90d4a1adc557826c855f115421585430b5d09b62fb86bf00661cf447989f5141a074c057863d0506291c5c2845514ee312411682f70e46091c45188430fea09b428c8a4a850717d440842758bee074a11fc26705e506163f08623030a035210fc36706d61adc264803301a616d4557809a840f161417d41e5853a0a6405b41e38d42140c3f08abc83a71a5c17d82eb0c3e)) (q (ReplayFast.packedGroup 6 0x101c24e406d8cf619fc1f1406192460e7420c4053858a0baa01dc5c11295005e00b8777007501163bf8f608077005c1148061008a005c1d0808500a61dfc01d86db02aa22f454e8315061a0c4c03d85f703b62dc4574879b12ea26243b481cf1e8900ee3bf815516e20ecc036807b0bee076c01d897500f625b41dc82ea80db07d42058b7105da166470988bd12d21b3434484a1158e12dc4c68b4d092a00c404e80991076229c236846904921d24082872480c3005c3bf80bb0742005c28f80610d1219fc03d83a50ac601b205dc0530742005c28f877f12d2258c05d86bf0d9a1b1c03d85f7130e08444b683a5015e0a0c4ba8455077212bc23b8ae712c902ee2e28963151e25940f68f97056e0e0c041821d089d014e00b8229010a01141d0801700a61dfc01b406d8a0617dc11b813b07ce09b4166863080c31b6c3cd87870d56378473b87010d9d014e0aa806d08ca158c029809d00f60cc42fb82a900c21454113409d958e107448a406d80a607d45b8837108160ef43bf805303ea33640aa896912da0f5c03d8a130bee076c02d8dcd12e9014e2e2877f0346141a022c017008a0ffa023c23704f619c2022c047008a3d82023c77f002d01161a683bf12fe02141d08045008e17dc03d8ac7083a22f41eb4047810a01141d0801712d222f41eb807b0186011c4b2896d01ae050431e80af050625d407c8e130b32220a023c5650761011606c8016807701842bf8986802f014c1d08017010a00cc03d80450d122b943868315067e100a00bc053010a02ac0038f8d06ca014c04283a10156001c7c6803b008a157c2fa801905e60c1c109863909c61c3429b803300f61a243a486bf002e011c05b814706d6114c0b38cd2802f01142af85f500320bcc18382130c72142c2e385b717ce00cc0eb850d072a1de400b8077115d00ee0298bb5010a02ac02980071f1a01b43bc80850156001c0298f8d074200cc03d8f851e0202ec54b85690a221cec0228969013a011c76e8ca100760e544b28341076a250c4d38405135206543c98b088077011417d82f307660c1c2018213061618d42e381dd0f4e1aec01d409d92d2014c1d08085015600cc03d80071f1a3e1478080bb152e144439d85d7059a364c590832108a604f40b482e7013a010c4b28ca106820ed44d38c7512de26a4085866a82d301cc2b48213016e141438b84c717a502ee344842d032e0d2c205841f1cee1d1c239406d806601141cd836b072e1eb436285ed18c201fc2c5818102f60bec179842f04fe0fda029c0850156001c1d0806d06f2039c47f818f1226014c2fa855d06be001c07386db1162241c48080bb00f617dc2818a990c6102ee36d80070d1229a41eb82ff16fd014e0428379074202ac036800711fe21141af800701ce063c36d88b1120e24040b880eb00a6154c7098c670a361254435848d02d221346c9864f0536116405d8a43058e09140d34379865e01b21b4c365077d0cbe1b2832e831f1a340c7432f86d60efa17fcc4f077a218a036c3a100da0212154c50309b224b2099c13312c901b6055800700da17dc03d82a901ce241c3668293151e244c481832f03da0da420082b706420bfa197c0071162241c073890107ae0cba154cfa506d20dac154406d815601b41bc835f0a2d0de605580071162241c0738901065e16ac1eb8ddb0f4201ec48986bf130d0cbe00380e7120e22c448088ff04ae0cbc03d80c30662240c7cb84fb043a020c40e82e512261afc149432f800e039c483873d0d9a087c14988ff1206244c27d821d065e01c2036c0ab06ca01b47d2434b9dba3284288873b085a2a340cb89cd0d822664202406d86d601b42d58bed00f60cc46ed87a112da1afc496406d86d60aa403d806d12d222f44b1815b12ca0ade7cb84ee80db0cc410c808300da19ca154c6cd0d1239dc5478965052625b4099cf9704320f6c0218321016e020c2828bd2810b0214046c35f12cd02161f780ab0396241404683a106de0214099824b8ef22742099c10712b102160e5836f07420234482898501560fcc4dd88c9049601142fb89d100f61b6c34480eb056e0a9c2c6859506f210a421a8527010a271c09b8c41069602f439087131cb9021634489bf0bea1574042863309ee079c204815f02ca18f45388133130102162fa84e30a0a1d24386808506050a9e07586db18c6357c5ab846b0f3210d412287871439092e3bc83a1011a072c482898501560fcc4df89d10db6092c4e386db151e31044d085d705e60ecc15482a7170e02dc3b5821d0a0a29ac3cc424b8bea1574231824b151e2682231c21d09c90fce4648193085a1a3436d8d2d097e3a5c6af8653048e1772164c68900f5075e01980450bea157c285801905e6171c18381d7152613d2125c5f5003213a417941cb86d6259a046c08d03272bd44e8408d87de0232071c2c9137d03661d0856501b2118c03d8429158d0236055808d0bee0fcc03d408d92ce02ac04685ab074212c44e78193137e140c4c3836b01c615fc2bc890518be041c03f8b750c6215744e341938b5610b40c98905020e14c20c9c68d0b5610b45b789bb119205540c982930a5214c44e689090d8e1b643b8810b0a4a092c43c822d039512c605583f387e60232237c10710310fce4dd83a1096a2452046c0ab074202342fb807b096a26fc4b3835f0592) (ReplayFast.packedGroup 6 0x318427c84470011011e34b80468217001c05581550efe0d341b7404381f200441d080d1000e02ac101873d0d9a0afc34487eb0efe25a454789651f2e0f6c15b80430642042c23b849f01ca1a8c4b6807704f61a641ad410b82aa0dba072c4eb1b2a11843a440d181a208a4068891d01f200441b5804081a303e400883a101ca0342079c88518c1034608c83ff00f6042c07986d90d8e034402281fd08162a5417685a51af2370c77d867681a303cc35f836b01a103ce1ff8e3d01e5047e0a2865282170ffc08f86c70db2049c1b5810a824f16940fe8b77152a2ab47278dc305da073c33b410b823e1afc03d80d1917a3d844b4815b12ca03441a4817f0216318208fc51f09be38f41b58a8f0f421634068c11f01a2259208cc0ab0082041435f86c70db2095c03d8331184a388c08c836b0572240c172808309f504662ce8d1303fa2ddc30e8dc31581042e11d81fe81a33e5c06840e581f200441d080e507fe1b3408240ff8efe02aa072c6cd020a03942b380f386d6047c4b488bd1ec225b40ad807312ca03cc7cb8929069205fc6308533086e217c25281a902910396366873d0ace0dac08f8969117a0d9410f880b0286259407281f101fd04165d580aa81ff36fc4eb40f993a203e41f780fe80631b3440586891b4a2d5c2358031028a0214273820103de040e52b875081ff00441d080ab01fe040c0fb81070b3a05947c380251d21040e055896700f6040c33d835f0cfe1a344c28237137e1024337410381562b3c4b382b904ae01ec2ce88c90f4203ac631846b0d7e0d7c17282dd130a020c14784fb13421e241a08911020604142888c4116de176414a4105937e0d043c489bb138e036c31e84d10a2621e443d8869114220c422b817502ce25741bd41038156167423580eb02aa26ec4648465085a04e45b184750ae234b45b781b90c9621e44e3822d10d20d646ea845b02b103fe2ce80fb97da0e8207cc1cb120903ce7cb811f01a103967cb8b730b1a034206dc23702ed035e0f685de81a308341b940bb830206da043c119024623a2042c80b0c3a11ac0728da480ef202c5ab86590caa168431f8a2d128900660c08c60802f02dc76880de802300443bb80170596004400c840d04ba0e3c1d083611be20db47c6836306ce04a4043896312ea02841a083c9026e144459089a7037d006600b82cb0022006412e83670eee0db47c6836312e6258c4ba83ad1881018616580bb04ea027200cc01706ce0044165807706da3e341b180330766099c20880610f5a021c2fa80190c6e1adc0424087810e2592030c01703ca02e4207826707660d9c00882cb0eee0db47c68363006601ec1d0858d072e16dc2e38df10252021c00c8061176a25a445e8c6101421a94162816f1a8214bc31e8a711351021e4b1857b12e901de008801706da3e341b380330596071c3bb80870bea0974133829d03ca0a6420880770f5a036c31b86bf0d8a15740688ebf05660264094818a8133121465185be80ef0b2c043825d03ca0a7413383b30bea071c3bb836d06c60d9c1cb85b70b8e37c4093818d0f4e01dc5da834106ae04b4630855501f6060c21340878596071c1b380d7002a035404387ad0bda1b14179807f18c1021e16581c701320b8c155808681af0b2c0e3877706da3e341b1836704ce0a740f2841102a6035c6f8812701f203cc1b682cb038e1ddc1b3826703ca104406b812706c60a740a985b7031a021c362807701f6060c25240f983ca0a7413383b30596071c03f822b031a03e43d685ed0d8a17842bd8e6681f3071c3d380fb00ee021c15284a481af0e5c06b80f381b60c0431b409985960b3431188cc810f171c0ee4085897a1992036c2c907410046008809b002d0186344806d00f500fe19680608023005c1b183a1002e03cc03d833b00da132401f82cb06ce0db40088085124603e406a40858db60d9c04284c90c7a0cec03682cb06a60e9c4b4896512c6194c3c4834109a21e7c4bd84b30aee0e7c175870d02ad004600b836706760b2c00880d5082e0904171847100fe15fc2bc8c608023005c16583a1010a097400b833b05960d9c04382e3020624b428180110c6d021e00b84c906ce0db416580150bae021c04c896d12ea115417e4087859a005c264832906ce0cec16583a1016e142404380ff0206158c0f04103874225b41dc897481ff23443b182d910c1021e284807f059a1324194833b059618ec7a3801b0a2a23443b2828b0666021c73383b9111103e612080f905c50216165833b013a0d9c1b68085099201b417980f991fe258c45e82cb0bae17d44ba813716420bf42a080a108aa1da4098896c81e700fc00b83a1020a0d9c07c86cd0d120db473b808511fe2f0c5a38ac7050a263445e89630ed61da401882450fea03fc0978ded01e503e616580f911ee0b3405d40f9813a03e4030403f807e0e8400b826701f100fe01f801703ca089414e88f704c6099c16581030a1218dc00d876500360ecc1b3840d1be20a243c482dd051e0dd41a089628207005c1338102820b257c6f8410380f60e841b3810281f30d9c07c403f802e17d411581e5044a0a7447b826707420b2c1b3836d1be21e245a3807b0a12078c3b0803f0ade004411140f98db60366547896481af020c24285230b7d02ee16582f2813b248c1c48418813309040f140858596)))) (q (q (q (ReplayFast.packedGroup 6 0x13c469a4011867600241d0800d0cfe00cc3ee8c4918fe088435f86dd12da130435087650eba138c38686151ad2059a004c04f004a004401b8053117a011c00483fd074202c44be81f70b4a2dcc2378030816300240e8801100a600dc012804d973a259413383ad1b5500de1d080110012011c012805306c604141fe804d12ca2fb44948267073a16342ce8973006e01dc4f68123115d01de2df81b3011213e2026c9630d121b344b488bd0f120d046a08799016201dc0e184eb009a1d2411a84a913f501de45e86890d9a258c6a087890f3202c441e89730f660d04405896912da01dc081806306ae057c0b183c7005a2602081c6890c7a29c40cc8653113a1c3c0a240b18402184c08140778d9a1a2440580770162327c100804d135104164be848f03a225a445e836312c6049c4b28789068235046a98dc30f36246c7098e4b0d7e21ac43c8211114218f43b980ef06b20d5c135895d1026059c44884a90a72115a060c1a50709014e06088fe806f0e7424d4025809e39644bf8053018225cc00483630022167c00483a1004a23fc09481f7097604ac15d815f12ea12044b640258b3e073431e867f038a344c48488ff12c604a40fb84bb02ca04ac64081e9159a32740128771006e03943f882eb04d230d2029c05312fd03961d98a6103c9037e67384c318c1014e004804700220e8406080df001a01b44b9836312c607341b180e50b1a344c19e83b7001a01ec47f8c610232014c162896507660a7417d83411a8215ec1aa853f01af035c132853c81cb258c0e6839d0f5a1afc73b86c50bda23fc630810b056a25b44b2810512ea15ec1038c4081bf00440608009008e0e844b9836312c60e74072873d0cfe073419681130b1a1e9c08f85d70c2a186427181e7002a079404180df050e0b9208fc63d039a0e7417d82f304a2079404188288227073433f839d0c7a039439e87ad0d7e17b436286810ca610bc21485d702263104630829112e9044e1ce8edf12160a84148821b065215b428784f681cb0cb40e6839d00f60ea437d811f024e039431080830356079400a40e5873a0cb4072410585223ae408740e5835a08ec73e4047808e013e1b38008808f013c00883a1008e0412031c12d026e15644ba404f8022011c4bf83a100c60024027897d00da1b6c4b488bd06da23fc07284eb0e92013442940e582721b6c40580e5048e2b1c7098dbf0289039609c86db0dae202c5aa822100ee02c43d9887903de013440940b196ae184c03b40a1841e07aa027c04712fe0e8436d800901da0362023c063001200441d0800d00da07343bb80a1001a25f43688969117a0db41b188ff12c6011c1228247016210b4072804f02ba0532058c6d10dae25a445e896d0d3201440268e5d09ce1c3417b871311823b0c1c98974808f1b4436b8e0d097e196432a888d0c82011c72e82f705f229d2023c98b01fe011c1ab81c10a4e073c30c4085846e0cec158406380120d9c060800900220e8433f8063117a25a447f897f0db6290c3488ae904860914123896501da01ec36b836312c601ec1d0867f0c7a194c008800907fa29c44de8bad022606ec0f78d2111ee021402a846508d202c45548c7082270f540c38812810b02140b185a1026903b619d812680c700241b1801101820e84004806311fe07dc0e68963022603b44b28267092e1ddc0b580a102520672076c9691a8203c40fb859f02560ebc0838acd02de059421a80ed006d044e1d0801100120304031896311fe07dc4b488bd039a312412282470eee0284094859f02560ebc4848c9d02ca07a43f8803680c7073433f863d117a25a447f836312c6044c03d86d11c4a1b5c0cc82450eee0284340806282270cec09d81270226259209dc1cd0eee028419d8969117a1afc260813b18c61a844b68c7f085a04fc1174113839a1ddc050833b0cfe0d8c4b18969117a18f462486530d0209141238429086625b4350813b08ce15cc09e82eb0226079209ec63d0e1a1d4c0b3815708a6287424180550ad504ee0e684c309a61d7411d8c60824f074413383890882106417981d903d5047e0e6829907b90416348897e81830db40044037900a224c02f85ef0182185a004c009006e2bd2028c98b00a103fe12f8a7880c729c44de8051808e3724402881300be3482023c88702c100de004877900220144004c00900220e8409d807b020a049c15780ff0db6010428f803700c611944b180470c7a19fc521879b0f42091c3c387850b42047a031c8ff04060efc4b68063008d03fe07f859d0d55041600480110742259c3bf89d10db6041209dc3a100120044093813b027a050c3bf8916828704f4368877f020904f64b888fe8277049c008800913a224144b3877f137623241d08689015604e62ce82a682631a644c94127865e002208cc39b1252034421b84a481a3022412c86e2801300243bb800901a200443bc8040821f0a44465410b885a04fc6af859b0a0103e602d89a881af1a2421684eb027e0534239805b08b6206c4358a230099034657a8008808710cc6af400981a203e4004897f000e03fa004c0f901a2001c055801104060e84021807b057e1dfc45e89690216258c023863d0cfe00244b28ddf080a384c6e1891b197e380c40f88431c9621e44d488a1017e1bac0878164801324a47cb82b703da035c043849f0706) (ReplayFast.packedGroup 6 0xe8459385991c26050435f88750ebe21ac38681d280a3259402e86cb194d00e67cb803b07661bbc01c84530cd209941ae8035029624a4213403b80121e0c0068e510f761c342eb8633012a09dc02840398ac637d423f85f109b900a6027805300f600a402d803b0efe00e201dc009069e147c01d405b8efe016c34b855700121e0c4b3896316860f042eb8e510a9e1c340968dcf0ce1016e3bf8009015e155c3c1896712c6308c5a140398d2e117c004834f12ea259c4b183c1101900a60278053001a01ec1988029007224bc006835f0d2e0cc42ab827b00121e0c006896712d2108c4b2889517c200d402d88ae807300241a7851f007200ee3bf8975074219fc004863d0f06259c4b4896d08aa29dc38d806900f100e601c8009015e1e0c2ab85510a9604b42eb85f10f6e2ebc743871b0efe00ec1d98009069e00341d0896712d225b41e2805f1f2e1bbc069808f087e1bdc043405f8cfe18f40e281f50282058c2cc80f8807700244b283bb12cd00e61d0867f001218f40e280af0f06079c31786270a96017c056877f07660fac1f489751ca21eec05b871f0e3602e420289bb063d00a6027805300f600e45428029125e155c01d80d30b6a0cda014c07b00a6013c004803904f600341af834f0f060e844b3802908be25d439b870d0e5a39443db80950786067c1e285e5153a05040ea8e13127e19da028c3e9013d00a62ab81e7007209ec006835f0d2e00241a783310f060e844b3805d00a200a45f08035084e016e0a58ce1033e33ca01cc009069e003419887830a3e02bc05880390efe0e8433f80090c7a07143c1897512ce25a44b68e3708aa29dc386871b00d212bc60b86bf0db21d84271847900b60c7c052406983ea01b201cc009001a155c01d80690aa2152c2eb85f10f6e034c386857f07ca142401c8cbc816300241d0867f015e18f400683310f06014402f80ad07660fac1f48e510f7602dc38685d70a12033446882050036162c1be837f105102b602f8009069e1dfc4ba81e700120e8431e800d12ce25a44b68455170a29dc132870d0e3601b404a809f853e0c22036c009074219fc31e81c5080a05042cc840b142e031c7ba405f83ce00243bf805d92ce21544b24051801a00242ab80690a96175c31285f10f6e1c343b083e50a31013e1b6807b0fc20034198800900a61e0c027856303c60f84154404f80a601ec3bf88ff06c61dfc4b1800912da01440278975026e115419585450f6a35aa027c009001a06844b28407012623e402740518fc2003419880090d2e01444ba845f127a20344b283b3080e222c0a788a880a31a5c00680090aae06840288965126203ca029c18500f501463f085c109fa265a027c3d91115011e1b389728063002c3858008801701ec004800d006228ec05586fb00160db402780af0ae201445188021008d01465ec84510a95013e05587dd001a0ea400480cb0d42291416a870d135a135c023c363132100c600480cb00f600c4565819301360e84216868d001a071c1d486fb0fba13542c68779048614c447f8107076e06b406f403180f62b2c0c9809b001200341d083a90df61f74005858d0ef218f433f88bd11fe25b452282150e1a138c0b386671afe187422b820103de21ac1b187fd04d6258a008c339064e05e2006c00900221e0c0068b470741004600883670012011c008c00901c200444b3897f006225a445e80f10fbe119400680090e7a01b41d086d1085a357c2c68e11151a194c07e836112461d9c2df81b3015a18dc2eb81df0f7623dc504403192d222f4078800d00121cf403684eb07421b443a487110dae02d40b98031085a3a5c122824710ea287423d880702020172008c053001203844b383110a3e0024070896712da25fc4b488bd009e003439e806d07421b4456480e700a21a6404f8245048e00444ba813707162f2c5d284591bde387c02f4011801a002439e806d07421b442ae845d006e25941c788c100221c34486874909c60a5a04fc8bd12d201440068009074225b439e806d0da22d5470686550c82027c4ba8b87083604dc1e8886d1795027e2ae88c280a3003400483a10e7a01b436887150c7a31240cc8a710e961d243298245062e12b427989bd01fe21fc1e98186809f0144188804e80a30024070805100a739644b940518012003439e806d07421b440188e770dae22f40b98053048a091c56588ff03921d04028405387420034368873d00da002473b81730dae00c45aa8c9f134632c404f89e2809f00240708966808726c45d74011918212444c9830506310036021800d06ce0042023c0e1049500de3fb84811631004600480e10496003600483a1001a25f4019811c801b00241d08aeb001203844b3897d12fe003400880f0801b0e844bf800d006e23fc12380f103ee167c0838f86806f00240aa80e103f500361d080370019010e1d080378db600965938008801b0024070896712fa25fc3ee836d11fe0e84019800d0cfe1ddc4b98031117a00441228247006e00941884037848e091421686810d7e1b2426081b88063166c36e8042804b00244be897f00661ddc4b98969117a0094249878d0bb6163c15e4025801225fc0198021074203844b3800d0eee25cc31e8969117a009447e87f1143a21a438d81d2804b0d843bb8973001a25a445e876b0f161e3c50e896516da)) (q (ReplayFast.packedGroup 6 0x1401840199c260e82002c0170b4216441d0863d001200843c1800b0ff621d443c886710d60014016877306860d143fa8019086201640138ae280330e8433f8009002e00840058457128a0d44571802302c5000e1fe804f006a002400b83a10f060034018858d0b22168402980030d1a009435f86c71a3e183c00c80fd024a057c031896c803337c403d839d110a014421f81b306ce0062016c0ef01d2057a002c017001208043078042800700d400b80310b22168400483a100421e0c00580250d8e347c43a860d0c1e219c435845b000625142a689ee800721ec42c8847107e21d400487830742347c00280030ede195c0118027805a0592001c00900060f447b38e508007000c00480170742072400689f904de0c7402b83590192009c0b240058012005c1d087830016003402e8249000a08c44ee405d80120e8432b88570ede19040978ec304de0f441ab40538012005c0e4878300160d0426b8b1900a61acc358812f1a6603bc41640538012005c26b8ea30fee0bdc3f940478016011a028c39d041e086c37e88f9016e0a7c06082e0809f0d9c210403197820022005c0170a3e00c400580090062147c065819306c60024018851f0196064c0188051009e014c4794051806222e2027c0510012005c02e804f0b3e07dc0838755171a168c4768bb5002e00241d0868902e635cc3dc851f0196003465883d113f6326a027c05d009e1de400483a1002e0f3c02889630042135c75189750e1a1c5406b404f80ba1de4006805d038e014400483a1002e1a2428f80cb12c6259401081c912ea24a402780fd09fe01a412182591c1222bc18d896d01ee03d44f6894111960ecc05c85d71ee501a61d08009002e1a24006804f01fa13fc1968051038e05cc090839900d2318435f83b70302162c49a85d705d1013e19681c7009e022412c80d1024231841db80ba809f24a402788ae80d3071c02fc2e5010600a202ec0310135013e0be89410106013a029c7791179014601880090a3e032c0c984e10062002428f80cb13a20db448e404f843606ba018c0090f06147c00b83a1107a00c2014c39d07b205e200bc017005225cc00b802906ce02aa01dc09311f100e604488ae805300e40048017019600a44b3403986c6002402887830076248c006839d00520e8400b80cb00a601ec47a848f0fc210644b4836d076623fc0758e51175e1c342eb81e308fa25b4284842d007234b4027896480a700d4028c02900a60d8c004801701962b2c01480e700a2003401d897f072e248c1ce897f14ce06d4673405180120e843448029007600347b889650f1e0f344bf87df090e00fc35f83b3187212e43dd80511abe10cc21a89630f1e3a8c7b289490466017a028c02900760e8400685750b6210cc7948e110ca604240808641117a1bfa014c35f00120d9c01d800d002e032c1b5834f0742014405480eb0f062b3c12b89bb0572233c02e87990d7e0b74172828f011e017c4d08029071a1c0a02fc7f7009e1604699405d86ce005c01d800d0012032c1b588cf069e0e8402880a901d61e0c5678257137616342ca804f134200a435f829301c500a615c825505ba045c14f80950051014600483670742377400480170196092a027c93d1a822c643fb84d7025e0bba01dc04f002e25cc1b3803a809f00ec1b3803b00a2013c02e807b0b56002402f84db182d017e2d583a111fe25b40838b6280bb16ac07d404f80a60e84027805101ce041c0048b8d00ba2dd44ba855d1d52230a027c05300ba0144073803b001a25fc0e3803b06220e843448107001200ec2c68a670d7e384421a87df191e119400b80cb001a07a40278069002a0ecc02f86990a9101a60f380d502ca0b9c4c0405f820e002466085a90b2e00ec1d984b910f2224c66187f71ee627044b2405d80ba01441a380e680bb1634029805101ce041c01d83a112da3a5c35f897f1ca6299a029c09712fd0146004801701962b2a01dc009002e032c4b380170012032c01d824a809f003400483a10c7a1c54538889c8077002400b8d57015500e647c8334802f2bc400b80358742377400440298b7e06cc0448444802f00a401c807b0aca01cc2448443001a0cc435083a100a6002402786e508a610a401a81cb06d600ec44b84250876140c7b088bd01862594442811518c224dc455821317f60b4c00b403b8c7a19fc57182431e4a0a3201cc0350052014c01c877f00760144004878300b73d844ba83c1018900ee01d805180123d844b482c08077002405782cf0bae3e6c5d74039809e0fba01ac0290efe0d347b0402980a60024027800d00f60cc401484650a061a8401a803b07de00e43bf834f12ea258c1e085488073147c01c403b8d42140c232800d0662147c1d183ef00731dfc00483a10cfe18f43c1896316860f04728870d0e361d7c35f87990ca606642ba84b3028900d603d80290d42158c2818009009e0d3c006833100a60d3401c805b0efe25d44b4805104f6108c4b28be1112a00d4474805d1f2e00ec0be8af280bb25a400488bd001a07d45b88a9d00fa067c1e28a13025a02fc0b1405b809e0232028c0090f060e8431e867f065211fc2148ae30ca61afc36386d90ebe1c3472886670f6e08b42f287bd05e900e61af83a1074619fc31e85370d42158c281846500120034198896712d22f8402880390012) (ReplayFast.packedGroup 6 0x15c00c83890b3a000c13980a100ca318415683ab09560ecc20987830b7a231a001c0070b3a344c02b80190712258c45e88ff002200840018065006201ec0f380a10d7e1a0c36b89ab0c3a18641738c311016385462a876b0212073c50c4011871200440314065804200c435f84cd03623852031c00700320e246308e8104fa13140bc40578136015c027804b0945015e00381810136129c00c838900ae02cc25188f700d60a3413e87091d41015e0c084a700320e24139817906721314384838680530d8c0144037804a02b2014c00700320cb404383d9005224a413e84c4800f00940038365001600541b1800780460094003402f805a015a003c06312fe22f44b48963000e00bc0328967077e00dc1eb807a80cb002c4b9836d11fe04a42254063800e25fc0058d5712e5010e4948f9700ee046c08888ae803b0e341c88c6080131f84281848f005a1d92003c02f0012001c00e4037846e17dc03c401d92ce0efc4b1897f010e068c4b28f9707b60adc190808305ca01f403f838d0302162a00ac0ab0a2e259a003c36d005e0024264807b000e00544bf8b51002d0056017800d0596018c04a800b065a021c1ce8015013e0a740f2804300a2020c16d82b310e20e3404c40098012002c000c00112cd0026004806512c6066c4b2400986da00bc00380090712248c4b1897f11fe025c0328353076623e42a4809312e900261c4808b013d001e017801d0012002c0558967077e258c45e897f000e23fc0de8132801300bc00e8063012a0214004800d00f600ac36a80d880570b2c196803f00e2079200ec02f0056002c055806512ce0efc003806f003a021c01680730a061b941988a27051900ae01780370056258a01bc0a912c500ae4b2897f07fa01941b68783117a25a4005897308ca23fc015803712e902a605a802f071202a4058892300ca25fc05b849912ea01943c188bd12d20ff423284210057144409b8c410a922f2c2f483d108b202f4434810900560e2a05bc78306a61f842de40b5805e02a4086807b02a20022058c00b147638d408680968153017c045c07d07120e3416b406980d2174a017c025005e0206005804112cd00be0128023005d011e1d78060805f258c05480ad008e02a4056808b005e0202031c27f00c502064bf89750b3a2dbc5ba842901fa020435f807d18621e244b28267112a0ad41c18381109e24dc168806711fd022e0588047816a00be4bf8969011616742a982c3179e31142328867005e011a05ac39d080e25945ce897e816302c405a808b92fe25b42ce8c2512ca099c0c8807b0daa1a3c27587490116185205ac0db00f6122c00440b192fe02c404f86bf175502c645e89690a6e01941b688c1026223fc162826500c202c435f807d1862043c3b58bf08163021c19682dd00be2d62056c00b12e502a60118025014d027e0058087065a027c040405f873a021c196805e814f002c7958972814b25cc4bf89630d5a259202bc057013f0824172406384f2018a013c02700f5026e1c4874c812f054403d400980120bc2001c0dd000502360538002811309c4001408784b6000a040c899000501f646b800280f32354001406d918a000a034cbdf00050196349800280c72364001406180121c7202ec0cf0005016e040800280b31f8c00140578cc6000a029c6e7000501463578002809f094c001404b84c2000a023c0090871011637a80028087182c00140358892000a018c65b000500b60328002804f1a7400140258efa000a011c7750005008621e800280331a7c001401792ca0036133806080171dec00140098c8e000a002c2a3049e0b72001c00b000a25cc3bc800b000a005c0048003126628ea002c7770012005c001877f1e99000e00180050016008405540058016000c0558777004a000c002834d001602ac0228003004e0e84366807b003219fc31e802d0d8e1afc0048783002e0c94002834d001602ac006806f0406071471b80230c3218742718c790efe08544b640238742005c00482030db21b1c2c888751bbe3c144fc8825017e2ad47394019800600141a6800b01560114002835f002e00b4004806f04060e8466c8003004e1b3403d86d90d8e1afc192800d110200643868e5109da285c0cf812d09510016005800301561ddc01883a1004619fc31e80090006009c3c18017001602ac0168005069e0dac02d855b182e368c4db4005804600c40168003004e002400580ab182e1dfc4b188bd0782001438d8e50806300240018031069e009c1d086d90d8e008c3c18017005a0dac4b188bd07823d6471b887904721012018c3a10006009c36386cd004619fc31e80090f06005c00580ab001a07140168e370efe258c1e080050392100c7ab8a12805b000c00583f08047008c012c003004a009a011c003004e002400b832507421afc366807b00460d3c00180270012005c192800d11020dac386896712c60f047284027801203844e840238d7e000c1d086c70db2008c1d0868d00121e0c00b800d06621a5c44087650e1a138c728824d0f6e13b4025887510d6116c2a689ef142e2612011c6bf0033002400580030156005c00688810e1a093472385d70efe0062001c0030016277c010c77f12d1000e001800b0b261ddc001401992ea26bc4b6400386c6011c114801900063a2a00cc3671179000e02780030032))) (q (q (ReplayFast.packedGroup 5 0x138c284847b00aa0a341b1872b060a09f416f800f01210026006801b12ea00441b68007001a008c4bf8783000602bc47f8ca50012175c4088972803725d400888bd004625fc00d80070daa1e0c2158c39194a305c1878317039e15d44008c588037008c4bf8783000e1c54001896d0d0e22f41fe8c39194a073c1b1896307960f444b2889d0d7e017a008c07b006625fc3c1801100361e742d580ac8037002c4b9833b062200cc4bf87e112d21ab44b2838900760272008c00700f600cc0138003015e00b402c8ab108521c34008836d12fe1e0c47f87b70bae20444b98129151100463f0805b0a12009c1b6803f073a0f7c008400d86c6008c4bf836d000e0034001896d09d6258c45e89690d06006c47f8ad7041625d401480070036003439e8087065a0084015807d00a20dda015c007073a0b9416e808304a2085a014c00711fe000c4b684eb117a25a434186d5014603643a486d71016099c386870f0606175c6ca861503de16844d44021800e006c006800312da13ac341873d015e0e7401086bf00fa1d24148870d0606152c2aa841503ca15c454f817f09090086003832d010e0e7417282dd0826020c047825106060a44140885d18c10036011836d06c6006c014800d003625fc4b1800712fa0744001896d0d0e23fc45e896901da259406c83411a82370c6f086bf0dbe21e404688931142138c26583f9040226a41e3826b06a900361b180ad0a3e0034010402992fe25f447f81d10099008603d8013873a009c008c0110025006e01180a68027000c03d833b010e01ec013802e8023001c19d8003073a00b402c808705ca00d416e80830e5601d41464003804600944bf836d004a000a004c0070b561e0c61c8ca5182e073c36186d3020e213c009400380120044005800312e600662d582cb15ce23fc4b2884f04ce09744ba40119782002c00185ab12e500261b6802512fe000c004800b12e623fc2d2812916ea25d2006c97312d222f447f804712c500260128363000614dc0058969117a23fc4b9806112c500162c68098800700944bf8363000e000c0058973000a22f42328963001201ec34186d501b200343c18e330e2a10ac68d874907a20f4c18b83f48013002c4b48923021a140c3f0801b00a6011431b8c6100fe015c0524005800e006445e892307fa00241ce836300560cb4043807b12c638cc38a868307660f441e583d312ca227435f805d000a0624457400386da0094001803712fe354c3c4896480070d8c0148037000625fc025804f00320e24457817d047a001c1c48e811eb605e41c383830de20ecc13383fb0f06231a001c0570032147c034897f000e) (ReplayFast.packedGroup 3 0xc4b68969001e003400482cb1246005c5a88341007e0e7400581e501ca25cc041801f000a11d2007c00700f6003400482cb000625b447f8687004e0cec044836312c6003c009801112ea115409b8d6b05fa3624010c3b303f10046003800312da22f44b482cb015e0a0c2fa825d12e604a411f83b30b5600444b2834102d9004e003836312c6000c4b686870596005c009897508aa04dc191857a80270b2c2fa825d0a3a0794630850907d9003e006800f0025006e011897e80130db40048363000e000c4b688ff12c611546b582fd0f6a0caa008c1f31a0d003e003848f005a1f84013805900b6021c3ae80890852)) (q (ReplayFast.packedGroup 2 0xb4013833100b2003c003844d00b600042fb40078012001c0438067007a0124146400f80060202006c969117a25fc1eb8f6100130094001800b002900164b38003804a0db400d8363000e003c001800d00120b2c057896d11fe258c002801912e60a0c4ba8455026e35ac17e80210d090016003896311fe) (q (ReplayFast.packedGroup 1 0x22f44b48005000201041b48f61001a021c0ad821912ca010c7cb8929003a01b421b80388003008c0038003077e0004003c36500110006001800b00f6) (ReplayFast.packedGroup 0 0x250046002c001800912fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483662 : (runProg 6 (evenMask 217) (s2483662,get4 s2483662 0) p2483662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h59 h60 h64 h84 h92 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,Z4105,Z776,Z776⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2424⟩,⟨⟨Z285,Z3696,Z285,Z285⟩,(R u84 Z1003 84),Z1866,Z2650⟩,⟨⟨Z444,Z3943,Z444,Z444⟩,(R u71 Z1171 71),Z2053,Z2798⟩,⟨⟨Z635,(R Z4033 u26 26),Z635,Z635⟩,(R (R Z1495 u89 89) u125 125),(R u37 Z2291 37),(R (R u122 Z2998 122) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z802,Z4122,Z802,Z802⟩,(R u37 (R u1 Z1677 1) 37),Z2464⟩,⟨⟨(R u7 Z315 7),Z3820,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1053,(R u101 Z1896 101),(R u84 Z2692 84)⟩,⟨⟨Z483,Z3961,Z483,Z483⟩,(R u84 Z1209 84),Z2122,Z2829⟩,⟨⟨(R (R Z677 u30 30) u142 142),Z4050,(R (R Z677 u30 30) u142 142),(R (R Z677 u30 30) u142 142)⟩,Z1539,Z2343,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z87,Z3500,Z87,Z87⟩,⟨(R (R Z859 u89 89) u113 113),Z4141,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z341 7),Z3905,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1935 101),Z2754⟩,⟨⟨Z519,Z3978,Z519,Z519⟩,(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2863⟩,⟨⟨(R u7 Z713 7),Z4068,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1560,Z2366,Z3247⟩⟩,⟨⟨⟨Z178,Z3613,Z178,Z178⟩,⟨(R u84 Z906 84),Z4161,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1814,Z2606⟩,⟨⟨Z387,Z3923,Z387,Z387⟩,Z1126,(R u101 (R u71 Z2000 71) 101),Z2776⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4016,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u92 Z1423 92),Z2258,Z2909⟩,⟨⟨(R u71 Z748 71),Z4086,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1585,Z2389,Z3310⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3359,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z780,Z4109,Z780,Z780⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2434⟩,⟨⟨Z290,Z3743,Z290,Z290⟩,(R u92 (R u84 Z1011 84) 92),Z1870,(R u60 Z2658 60)⟩,⟨⟨Z455,Z3947,Z455,Z455⟩,Z1177,Z2057,Z2804⟩,⟨⟨Z644,Z4037,Z644,Z644⟩,(R (R Z1499 u89 89) u125 125),(R u101 Z2317 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3430,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z809,Z4128,Z809,Z809⟩,Z1712,Z2472⟩,⟨⟨(R u71 Z320 71),Z3825,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1060,(R u101 (R Z1904 u69 69) 101),(R u37 Z2706 37)⟩,⟨⟨Z490,Z3965,Z490,Z490⟩,(R u84 Z1215 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2834⟩,⟨⟨Z687,Z4054,Z687,Z687⟩,Z1543,Z2347,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z885 u20 20) u26 26),Z4146,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1758,Z2547⟩,⟨⟨(R Z360 u136 136),Z3909,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1939 101),Z2760⟩,⟨⟨Z529,Z4001,Z529,Z529⟩,(R u57 Z1254 57),Z2214,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z720 7),Z4072,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1565,Z2370,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z182,Z3644,Z182,Z182⟩,Z932,Z1822,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z396 1),Z3927,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1132 7),Z2026,Z2781⟩,⟨⟨Z594,(R Z4020 u26 26),Z594,Z594⟩,(R u92 Z1432 92),Z2267,(R u57 Z2924 57)⟩,⟨⟨Z759,Z4090,Z759,Z759⟩,Z1590,Z2401,(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,Z4114,Z788,Z788⟩,(R u92 Z1638 92),Z2444⟩,⟨⟨(R Z295 u69 69),Z3750,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1025,(R u37 Z1880 37),Z2674⟩,⟨⟨Z467,Z3951,Z467,Z467⟩,Z1191,(R u57 Z2067 57),Z2808⟩,⟨⟨Z652,Z4041,Z652,Z652⟩,Z1531,Z2332,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3449,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z819 1),Z4132,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1728,Z2482⟩,⟨⟨(R u71 Z328 71),Z3895,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1072 u69 69),(R u37 Z1908 37),(R u37 Z2714 37)⟩,⟨⟨Z497,Z3969,Z497,Z497⟩,(R u84 Z1221 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2843⟩,⟨⟨Z700,Z4058,Z700,Z700⟩,Z1551,Z2353,Z3225⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),Z4151,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1763,Z2560⟩,⟨⟨(R u71 Z364 71),Z3913,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1109,Z1958,Z2766⟩,⟨⟨Z541,Z4006,Z541,Z541⟩,Z1355,(R (R Z2220 u105 105) u123 123),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z728 u143 143),Z4077,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1571,Z2375,Z3293⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3661,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z942 u20 20),Z1837,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z405 1),Z3932,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1141 7),Z2031,Z2788⟩,⟨⟨Z609,(R Z4024 u26 26),Z609,Z609⟩,Z1447,(R Z2275 u124 124),(R u57 Z2928 57)⟩,⟨⟨Z768,Z4095,Z768,Z768⟩,Z1595,Z2409,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,Z4118,Z797,Z797⟩,Z1656,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z305 7),Z3756,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),(R u101 Z1890 101),(R u84 Z2683 84)⟩,⟨⟨Z473,Z3955,Z473,Z473⟩,Z1202,(R u57 Z2080 57),Z2815⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4045,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1535,Z2339,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z830 1),Z4136,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1735,Z2486⟩,⟨⟨Z334,Z3901,Z334,Z334⟩,Z1083,(R u37 Z1913 37),(R u101 Z2736 101)⟩,⟨⟨Z505,Z3973,Z505,Z505⟩,(R u84 Z1225 84),Z2181,Z2856⟩,⟨⟨Z704,Z4064,Z704,Z704⟩,Z1556,Z2359,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z156,Z3551,Z156,Z156⟩,⟨(R u84 Z902 84),Z4156,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1788,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z368 71),Z3919,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1122,(R u37 (R u7 Z1974 7) 37),Z2770⟩,⟨⟨Z548,Z4010,Z548,Z548⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2251,Z2901⟩,⟨⟨(R u71 Z740 71),Z4082,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1581,Z2383,Z3300⟩⟩,⟨⟨⟨Z264,Z3668,Z264,Z264⟩,(R u84 Z950 84),(R (R Z1843 u44 44) u164 164),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z424 65),Z3938,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1149 7),Z2049,Z2793⟩,⟨⟨Z628,(R Z4028 u26 26),Z628,Z628⟩,(R (R Z1472 u30 30) u157 157),(R u37 Z2284 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z772,Z4101,Z772,Z772⟩,Z1604,Z2415,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,Z4106,Z777,Z777⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2427⟩,⟨⟨Z287,Z3701,Z287,Z287⟩,(R u92 (R u84 Z1004 84) 92),Z1867,(R u60 Z2652 60)⟩,⟨⟨Z447,Z3944,Z447,Z447⟩,(R u71 Z1172 71),Z2054,Z2799⟩,⟨⟨Z637,Z4034,Z637,Z637⟩,(R (R Z1496 u89 89) u125 125),(R Z2299 u173 173),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3424,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z803,Z4123,Z803,Z803⟩,(R u37 (R u1 Z1678 1) 37),Z2465⟩,⟨⟨(R u7 Z316 7),Z3821,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1054,(R u101 Z1898 101),(R Z2694 u124 124)⟩,⟨⟨Z484,(R Z3962 u26 26),Z484,Z484⟩,Z1210,Z2124,Z2830⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4051,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,Z1540,Z2344,(R u122 Z3195 122)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨Z864,Z4142,Z864,Z864⟩,Z1753,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z342 7),Z3906,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1936 101),Z2755⟩,⟨⟨Z520,Z3979,Z520,Z520⟩,(R u57 Z1250 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2866⟩,⟨⟨(R u7 Z714 7),Z4069,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1562,Z2367,Z3257⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3632,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z907,Z4163,Z907,Z907⟩,Z1817,Z2613⟩,⟨⟨(R u1 Z389 1),Z3924,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1127,Z2011,Z2777⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4017 u26 26),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1425 84) 92),Z2260,Z2910⟩,⟨⟨(R u71 Z749 71),Z4087,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1586,Z2392,(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z782,Z4110,Z782,Z782⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2435⟩,⟨⟨Z291,Z3745,Z291,Z291⟩,(R u92 (R u84 Z1016 84) 92),(R u37 Z1873 37),Z2659⟩,⟨⟨Z458,Z3948,Z458,Z458⟩,Z1182,Z2059,Z2805⟩,⟨⟨(R Z647 u69 69),Z4038,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1528,(R (R Z2325 u105 105) u125 125),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3443,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,Z4129,Z811,Z811⟩,Z1724,Z2473⟩,⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1064,Z1905,(R u37 Z2708 37)⟩,⟨⟨Z492,Z3966,Z492,Z492⟩,Z1217,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2837⟩,⟨⟨Z693,Z4055,Z693,Z693⟩,Z1544,Z2348,Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3522,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),Z4147,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1759,Z2548⟩,⟨⟨(R u71 Z361 71),Z3910,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1940 101),Z2762⟩,⟨⟨Z535,Z4002,Z535,Z535⟩,(R Z1256 u26 26),(R (R Z2217 u105 105) u123 123),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z722 7),Z4073,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1566,Z2371,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3645,(R u84 Z183 84),(R u84 Z183 84)⟩,Z935,Z1830,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z398 1),Z3928,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),Z2028,Z2783⟩,⟨⟨Z599,(R Z4021 u26 26),Z599,Z599⟩,(R u92 (R u84 Z1434 84) 92),(R Z2270 u124 124),(R u57 Z2925 57)⟩,⟨⟨Z761,Z4091,Z761,Z761⟩,Z1591,Z2404,(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z4115,Z791,Z791⟩,(R u92 Z1639 92),Z2450⟩,⟨⟨(R Z296 u69 69),Z3752,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1028,(R u37 Z1885 37),(R u84 Z2677 84)⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,Z1196,(R u57 Z2070 57),Z2810⟩,⟨⟨Z653,Z4042,Z653,Z653⟩,Z1532,Z2333,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3469,(R Z61 u130 130),(R Z61 u130 130)⟩,⟨(R u1 Z823 1),Z4133,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1729,Z2483⟩,⟨⟨(R u71 Z330 71),Z3896,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1075 u69 69),(R u37 Z1910 37),(R u37 Z2716 37)⟩,⟨⟨Z499,Z3970,Z499,Z499⟩,Z1222,(R u122 Z2160 122),Z2847⟩,⟨⟨Z701,Z4059,Z701,Z701⟩,Z1553,Z2354,Z3226⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3546,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),Z4152,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1765,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z365 71),Z3915,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1110,(R u37 (R u7 Z1962 7) 37),Z2767⟩,⟨⟨Z544,Z4007,Z544,Z544⟩,Z1358,(R Z2221 u123 123),Z2888⟩,⟨⟨(R u71 Z733 71),Z4078,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1572,Z2376,Z3294⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3663,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z944 84),(R (R Z1839 u44 44) u164 164),(R Z2643 u113 113)⟩,⟨⟨(R Z410 u137 137),Z3935,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1143 7),Z2033,Z2790⟩,⟨⟨(R Z620 u5 5),(R Z4025 u26 26),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1458,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z769,Z4096,Z769,Z769⟩,Z1597,Z2411,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z798,Z4119,Z798,Z798⟩,Z1659,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z306 7),Z3757,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1047 u5 5),(R u101 Z1891 101),Z2685⟩,⟨⟨Z477,Z3956,Z477,Z477⟩,(R Z1203 u20 20),(R u57 Z2083 57),Z2817⟩,⟨⟨(R Z674 u142 142),Z4046,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1536,Z2340,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z833 u145 145),Z4138,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1749,Z2487⟩,⟨⟨(R u7 Z336 7),Z3902,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1088,(R u37 Z1914 37),(R u101 Z2742 101)⟩,⟨⟨Z509,Z3974,Z509,Z509⟩,(R u84 Z1226 84),Z2185,Z2858⟩,⟨⟨Z705,Z4065,Z705,Z705⟩,Z1557,Z2361,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z159,Z3560,Z159,Z159⟩,⟨(R u84 Z903 84),Z4157,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1791,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z369 71),Z3920,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1123,(R u101 (R u71 Z1988 71) 101),Z2771⟩,⟨⟨Z551,Z4011,Z551,Z551⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2253,Z2906⟩,⟨⟨(R u71 Z742 71),Z4083,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1582,Z2385,Z3304⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3670,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z952 84),(R (R Z1844 u44 44) u164 164),Z2647⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3939,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1163 71),Z2050,Z2794⟩,⟨⟨Z629,(R Z4029 u26 26),Z629,Z629⟩,(R Z1473 u157 157),(R u37 Z2285 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z773,Z4102,Z773,Z773⟩,Z1605,Z2418,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,Z4107,Z778,Z778⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2430⟩,⟨⟨Z288,Z3703,Z288,Z288⟩,(R u92 (R u84 Z1005 84) 92),Z1868,Z2653⟩,⟨⟨Z451,Z3945,Z451,Z451⟩,(R u71 Z1174 71),Z2055,Z2801⟩,⟨⟨Z638,Z4035,Z638,Z638⟩,(R Z1497 u125 125),(R u101 Z2304 101),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3425,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,Z4124,Z804,Z804⟩,(R u101 (R u65 Z1692 65) 101),Z2470⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3823,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1056,(R u101 Z1899 101),Z2700⟩,⟨⟨Z485,Z3963,Z485,Z485⟩,Z1212,Z2126,Z2832⟩,⟨⟨Z680,Z4052,Z680,Z680⟩,Z1541,Z2345,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z871,Z4143,Z871,Z871⟩,Z1754,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z343 7),Z3907,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1099 u150 150),(R u101 Z1937 101),Z2757⟩,⟨⟨Z523,(R Z3999 u26 26),Z523,Z523⟩,(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2869⟩,⟨⟨(R u7 Z716 7),Z4070,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1563,Z2368,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z180,Z3633,Z180,Z180⟩,⟨Z917,Z4164,Z917,Z917⟩,Z1818,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u1 Z392 1),Z3925,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1128,Z2022,Z2778⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4018 u26 26),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1428 84) 92),Z2262,Z2911⟩,⟨⟨(R u71 Z751 71),Z4088,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1588,Z2394,(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z4112,Z785,Z785⟩,(R u92 Z1633 92),Z2437⟩,⟨⟨Z292,Z3746,Z292,Z292⟩,(R u84 Z1019 84),(R u37 Z1875 37),(R u60 Z2661 60)⟩,⟨⟨(R Z461 u26 26),Z3949,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1184,Z2060,Z2806⟩,⟨⟨(R Z649 u69 69),Z4039,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1529,Z2329,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3445,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),Z4130,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1726,Z2479⟩,⟨⟨(R u71 Z322 71),Z3866,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1067,(R u37 Z1906 37),(R u37 Z2710 37)⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,(R u84 Z1219 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2839⟩,⟨⟨Z696,Z4056,Z696,Z696⟩,Z1545,Z2349,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3524,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z890 u20 20) u26 26),Z4148,(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,Z1760,Z2551⟩,⟨⟨(R u71 Z362 71),Z3911,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,(R u101 Z1941 101),Z2764⟩,⟨⟨Z538,Z4003,Z538,Z538⟩,Z1341,(R Z2218 u105 105),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z723 7),Z4074,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1568,Z2372,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3649,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z938 u20 20),Z1831,Z2639⟩,⟨⟨(R u1 Z401 1),Z3929,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1137 7),Z2029,Z2784⟩,⟨⟨Z602,(R Z4022 u26 26),Z602,Z602⟩,(R u92 (R u84 Z1437 84) 92),(R Z2272 u124 124),(R u57 Z2926 57)⟩,⟨⟨Z764,Z4092,Z764,Z764⟩,Z1592,Z2406,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z794,Z4116,Z794,Z794⟩,Z1642,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z303 7),Z3753,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1032,(R u37 (R Z1888 u5 5) 37),Z2679⟩,⟨⟨Z470,Z3953,Z470,Z470⟩,Z1197,(R u57 Z2074 57),Z2811⟩,⟨⟨Z656,Z4043,Z656,Z656⟩,Z1533,Z2335,Z3158⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z825 1),Z4134,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1732,Z2484⟩,⟨⟨(R u71 Z331 71),Z3897,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1076,(R u37 Z1911 37),(R Z2722 u181 181)⟩,⟨⟨Z500,Z3971,Z500,Z500⟩,Z1223,(R Z2165 u105 105),Z2850⟩,⟨⟨Z702,Z4061,Z702,Z702⟩,Z1554,Z2356,Z3231⟩⟩,⟨⟨⟨Z141,Z3548,Z141,Z141⟩,⟨Z895,Z4153,Z895,Z895⟩,Z1773,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z366 71),Z3916,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1111,(R u37 (R u7 Z1971 7) 37),Z2768⟩,⟨⟨Z546,Z4008,Z546,Z546⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2222 u105 105) u123 123),Z2896⟩,⟨⟨(R u71 Z736 71),Z4079,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1577,Z2377,Z3298⟩⟩,⟨⟨⟨Z189,Z3665,Z189,Z189⟩,(R u84 Z947 84),(R (R Z1840 u44 44) u164 164),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z415 65),Z3936,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),Z2034,Z2791⟩,⟨⟨(R Z621 u5 5),(R Z4026 u26 26),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1469 u30 30) u157 157),(R u37 Z2278 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z770,Z4099,Z770,Z770⟩,Z1598,Z2412,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z799,Z4120,Z799,Z799⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z311 7),Z3810,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1049 u5 5),(R u101 Z1892 101),(R u84 Z2686 84)⟩,⟨⟨Z478,Z3958,Z478,Z478⟩,(R Z1204 u20 20),Z2086,Z2821⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4048,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1537,Z2341,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z4139,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1750,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z339 7),(R Z3903 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1089,(R u101 Z1933 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z512,Z3975,Z512,Z512⟩,(R u84 Z1227 84),Z2188,Z2859⟩,⟨⟨(R u7 Z707 7),Z4066,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1558,Z2362,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3608,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),Z4158,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1799,Z2594⟩,⟨⟨(R u71 Z370 71),Z3921,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1124,(R u101 (R u71 Z1997 71) 101),Z2772⟩,⟨⟨Z557,Z4013,Z557,Z557⟩,(R (R Z1393 u89 89) u123 123),Z2254,Z2907⟩,⟨⟨(R u71 Z745 71),Z4084,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1583,Z2386,Z3305⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3689,(R Z270 u5 5),(R Z270 u5 5)⟩,Z969,Z1852,Z2648⟩,⟨⟨Z440,Z3941,Z440,Z440⟩,(R u71 Z1167 71),Z2051,Z2795⟩,⟨⟨Z631,(R Z4030 u26 26),Z631,Z631⟩,Z1476,(R u37 Z2287 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z774,Z4103,Z774,Z774⟩,Z1606,Z2420,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,Z4108,Z779,Z779⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2432⟩,⟨⟨Z289,Z3742,Z289,Z289⟩,(R u92 (R u84 Z1010 84) 92),Z1869,(R u60 Z2655 60)⟩,⟨⟨Z453,Z3946,Z453,Z453⟩,(R u71 Z1175 71),Z2056,Z2802⟩,⟨⟨Z641,Z4036,Z641,Z641⟩,(R (R Z1498 u89 89) u125 125),(R u101 Z2311 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3427,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z805,Z4125,Z805,Z805⟩,(R u101 (R u65 Z1698 65) 101),Z2471⟩,⟨⟨(R u71 Z319 71),Z3824,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1058,(R u101 Z1901 101),(R u37 Z2703 37)⟩,⟨⟨Z489,Z3964,Z489,Z489⟩,(R u84 Z1213 84),Z2135,Z2833⟩,⟨⟨Z683,Z4053,Z683,Z683⟩,Z1542,Z2346,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3506,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z883,Z4145,Z883,Z883⟩,Z1756,Z2541⟩,⟨⟨(R u7 Z344 7),Z3908,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1938 101),Z2758⟩,⟨⟨Z526,Z4000,Z526,Z526⟩,(R u57 Z1253 57),Z2203,Z2875⟩,⟨⟨(R u7 Z719 7),Z4071,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1564,Z2369,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3635,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z928,Z4167,Z928,Z928⟩,Z1819,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z395 1),Z3926,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1129,Z2025,Z2780⟩,⟨⟨(R u92 Z591 92),(R Z4019 u26 26),(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 (R u84 Z1431 84) 92),Z2264,(R u57 Z2923 57)⟩,⟨⟨Z758,Z4089,Z758,Z758⟩,Z1589,Z2395,(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z4113,Z787,Z787⟩,(R u92 Z1637 92),Z2439⟩,⟨⟨Z293,Z3749,Z293,Z293⟩,Z1023,(R u37 Z1879 37),(R u60 Z2664 60)⟩,⟨⟨(R Z465 u26 26),Z3950,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1186,Z2061,Z2807⟩,⟨⟨(R Z651 u69 69),Z4040,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1530,Z2330,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3446,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),Z4131,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1727,Z2480⟩,⟨⟨(R u71 Z327 71),Z3868,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1070 u69 69),(R u37 Z1907 37),(R u37 Z2712 37)⟩,⟨⟨Z496,Z3968,Z496,Z496⟩,(R u84 Z1220 84),(R (R Z2142 u58 58) u170 170),Z2841⟩,⟨⟨Z699,Z4057,Z699,Z699⟩,Z1546,Z2351,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3525,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),Z4149,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1761,Z2557⟩,⟨⟨(R u71 Z363 71),Z3912,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1106,Z1957,Z2765⟩,⟨⟨Z540,Z4004,Z540,Z540⟩,Z1353,(R (R Z2219 u105 105) u123 123),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z725 7),Z4075,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1569,Z2373,Z3292⟩⟩,⟨⟨⟨Z185,Z3651,Z185,Z185⟩,(R Z940 u20 20),Z1834,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z402 1),Z3931,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1139 7),Z2030,Z2786⟩,⟨⟨Z605,(R Z4023 u26 26),Z605,Z605⟩,(R (R u92 Z1443 92) u124 124),(R Z2273 u124 124),(R u57 Z2927 57)⟩,⟨⟨Z765,Z4093,Z765,Z765⟩,Z1594,Z2408,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,Z4117,Z795,Z795⟩,(R u92 Z1644 92),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u7 Z304 7),Z3754,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1044 u5 5),(R u101 Z1889 101),(R u84 Z2680 84)⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,Z1198,(R u57 Z2076 57),Z2813⟩,⟨⟨Z665,Z4044,Z665,Z665⟩,Z1534,Z2336,Z3166⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3472,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z827 1),Z4135,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1734,Z2485⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3898,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1080,(R u37 Z1912 37),(R u101 Z2729 101)⟩,⟨⟨Z503,Z3972,Z503,Z503⟩,Z1224,Z2170,Z2855⟩,⟨⟨Z703,Z4063,Z703,Z703⟩,Z1555,Z2358,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z152,Z3550,Z152,Z152⟩,⟨(R u84 Z901 84),Z4154,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1787,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z367 71),Z3918,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1112,(R u37 (R u7 Z1973 7) 37),Z2769⟩,⟨⟨Z547,Z4009,Z547,Z547⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2250,Z2897⟩,⟨⟨(R u71 Z739 71),Z4080,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1579,Z2382,Z3299⟩⟩,⟨⟨⟨Z247,Z3666,Z247,Z247⟩,(R u84 Z948 84),(R (R Z1842 u44 44) u164 164),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z418 65),Z3937,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),Z2035,Z2792⟩,⟨⟨(R Z625 u5 5),(R Z4027 u26 26),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1470 u30 30) u157 157),(R u37 Z2281 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z771,Z4100,Z771,Z771⟩,Z1600,Z2414,Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨Z800,Z4121,Z800,Z800⟩,(R u37 (R u1 Z1672 1) 37),Z2463⟩,⟨⟨(R u7 Z314 7),Z3816,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1051,(R u101 Z1895 101),(R u84 Z2689 84)⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,(R Z1205 u20 20),Z2117,Z2824⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4049,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,Z1538,Z2342,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z4140,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1751,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z340 7),(R Z3904 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1092,(R u101 Z1934 101),Z2753⟩,⟨⟨Z515,Z3976,Z515,Z515⟩,Z1228,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2862⟩,⟨⟨(R u7 Z710 7),Z4067,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1559,Z2365,Z3246⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3610,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z905 84),Z4160,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1813,Z2600⟩,⟨⟨Z386,Z3922,Z386,Z386⟩,Z1125,(R u101 (R u71 Z1999 71) 101),Z2773⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4015,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1422 84) 92),Z2256,Z2908⟩,⟨⟨(R u71 Z746 71),Z4085,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1584,Z2388,Z3306⟩⟩,⟨⟨⟨Z284,Z3690,Z284,Z284⟩,(R u92 (R u84 Z1001 84) 92),Z1865,(R u60 Z2649 60)⟩,⟨⟨Z441,(R Z3942 u26 26),Z441,Z441⟩,(R u71 Z1169 71),Z2052,Z2796⟩,⟨⟨Z632,(R Z4032 u26 26),Z632,Z632⟩,Z1487,(R u37 Z2290 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z775,Z4104,Z775,Z775⟩,Z1614,Z2421,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
