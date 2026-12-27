import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125355869110316) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 876623) (lf 13503516619794991923246)) (node (node (lf 647199) (lf 13893173320) (lf 647199) (lf 647199)) (lf 216197523944275980) (lf 46734814781461) (lf 141304224768237)) (node (lf 86321931657349) (lf 99517749035156) (lf 1826911) (lf 3260709)) (node (lf 4228112411) (lf 1153027620231053472) (lf 495453140528414758) (lf 13422362631))) (node (node (node (lf 2483101701) (lf 16912908340) (lf 2483101701) (lf 2483101701)) (lf 15369281669) (lf 5436448781) (lf 17248936113)) (node (node (lf 2214731785) (lf 15436734566) (lf 2214731785) (lf 2214731785)) (lf 7449468971) (lf 8191327264458147414166) (lf 9445881521099197104318)) (node (lf 5838659603) (lf 549473243359494170) (lf 140202833862815) (lf 3227973)) (node (lf 35736342749213) (lf 55531042086981) (lf 15638257893) (lf 2064391))) (node (node (node (lf 319495) (lf 13087801408) (lf 319495) (lf 319495)) (lf 1368201) (lf 1712335) (lf 679987)) (node (node (lf 1812111379) (lf 16913268832) (lf 1812111379) (lf 1812111379)) (lf 1450159) (lf 1008925627905638552) (lf 3252619)) (node (lf 10268893321) (lf 4362592303) (lf 9445746397715736690848) (lf 3342675)) (node (lf 106113677910173) (lf 8412634141899923931268) (lf 15906726115) (lf 123155503644696))) (node (node (node (lf 13490135177) (lf 1695939) (lf 13490135177) (lf 13490135177)) (lf 102815948431523) (lf 8265082710607389065360) (lf 139654554501334)) (node (lf 29139004497941) (lf 3959840803) (lf 16980336853) (lf 3293455)) (node (lf 981871590655615122) (lf 140200686117039) (lf 59930162274341) (lf 3219847)) (node (lf 3422855203) (lf 57729796874249) (lf 16980484325) (lf 123155772080156)))) (node (node (node (node (lf 1106053) (lf 102266661453876) (lf 1106053) (lf 1106053)) (lf 10773348923200854310916) (lf 1679555) (lf 16040943791)) (node (node (lf 1302673) (lf 125357748158536) (lf 1302673) (lf 1302673)) (lf 130303739076749) (lf 5704810516) (lf 69827243663455)) (node (lf 117110136316053) (lf 4161159206) (lf 69825498701911) (lf 3326247)) (node (lf 6375858207) (lf 680003) (lf 9076870068535266394278) (lf 1105999))) (node (node (node (lf 4630683653) (lf 13087752250) (lf 4630683653) (lf 4630683653)) (lf 125906229436549) (lf 1712333) (lf 17248886961)) (node (node (lf 5436088337) (lf 17047347326) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 9076798001593970114710) (lf 141304359002337)) (node (lf 118208171548823) (lf 105015911211163) (lf 8265145767599913156766) (lf 3342663)) (node (lf 35736342732825) (lf 97926681079912863791333380) (lf 15638241481) (lf 85772107743256))) (node (node (node (lf 1368199) (lf 116561118134336) (lf 1368199) (lf 1368199)) (lf 1450121) (lf 1712209) (lf 2023635)) (node (node (lf 5570256915) (lf 139653278580836) (lf 5570256915) (lf 5570256915)) (lf 11879686289) (lf 6376087635) (lf 3326211)) (node (lf 7969714099905612644488) (lf 69823350956063) (lf 6778806307) (lf 3277151)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 15772442795) (lf 139648178307096))) (node (node (node (lf 9887797112474236461060) (lf 14362894422) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167055019) (lf 5704933395) (lf 8523833403)) (node (lf 46732801155093) (lf 12148170899) (lf 16980386005) (lf 3227925)) (node (lf 17594132414476) (lf 864796144299262110) (lf 130307497435301) (lf 10470088732)) (node (lf 3615787041520735256611) (lf 468418346611146760) (lf 16980484269) (lf 139648446742556)))) (node (node (node (node (lf 1204359) (lf 109963242962996) (lf 1204359) (lf 1204359)) (lf 99517413499043) (lf 1925327) (lf 140203773485287)) (node (node (lf 1433759) (lf 14228774996) (lf 1433759) (lf 1433759)) (lf 1062946280693907596) (lf 52232641470487) (lf 69827176546398)) (node (lf 117110136283269) (lf 1581237) (lf 52232909938719) (lf 3178801)) (node (lf 14966595743) (lf 1728707) (lf 9076870067985174806694) (lf 14362001415))) (node (node (node (lf 11074117765) (lf 116560715481146) (lf 11074117765) (lf 11074117765)) (lf 6912598055) (lf 13758931085) (lf 1153052362329948336)) (node (node (lf 11879456909) (lf 126458065109076) (lf 11879456909) (lf 11879456909)) (lf 12819226791) (lf 123709622509769) (lf 141304358772929)) (node (lf 1253401) (lf 1126004372998078618) (lf 53332622835744) (lf 3260747)) (node (lf 53330676293661) (lf 125908377215173) (lf 1925227) (lf 105563317338136))) (node (node (node (lf 40133852274697) (lf 126456722931776) (lf 40133852274697) (lf 40133852274697)) (lf 58827026571307) (lf 12396576851988690042896) (lf 2056371)) (node (lf 1220629) (lf 1466419) (lf 1794259) (lf 3227913)) (node (lf 50031738724379) (lf 69823216705583) (lf 15772459235) (lf 3162479)) (node (lf 123705863905425) (lf 7896134315035445444742) (lf 59930162339885) (lf 105563585773596))) (node (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064430763) (lf 102157552558725185994768402) (lf 16980599019)) (node (lf 46732801122309) (lf 1482805) (lf 16980385949) (lf 3277079)) (node (lf 10537361549) (lf 35738289045536) (lf 1062975421309026468) (lf 12080701492)) (node (lf 12013887651) (lf 8560262142083443769540) (lf 130307497500845) (lf 11543273516)))) (node (node (node (node (lf 1597603) (lf 117659824472116) (lf 1597603) (lf 1597603)) (lf 11611185285) (lf 1053962173398220994) (lf 16040960209)) (node (node (lf 1187857) (lf 15034081376) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 47834259308566) (lf 140204310388959)) (node (lf 47830433718291) (lf 12886376600) (lf 105785658223678075989245982) (lf 3244351)) (node (lf 14966579351) (lf 55530505183301) (lf 7047274569) (lf 15301640199))) (node (node (node (lf 7231862348606289805445) (lf 126456320278586) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503581351) (lf 663631) (lf 1007699)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 123709622493337) (lf 3162371)) (node (lf 17593863946260) (lf 1564735) (lf 15101321433) (lf 3211601)) (node (lf 53330676293649) (lf 125907840311429) (lf 8255299691) (lf 10201194520))) (node (node (node (lf 10268778629) (lf 13423370312) (lf 10268778629) (lf 10268778629)) (lf 10994736874783114616866) (lf 14027432081) (lf 1126035161941164210)) (node (lf 29139004465171) (lf 3557187603) (lf 14967070875) (lf 3162383)) (node (lf 102815008792731) (lf 96114251527134608856825886) (lf 15772442787) (lf 3309935)) (node (lf 8265006124671624773776) (lf 44535120453701) (lf 15906726061) (lf 10469629980))) (node (node (node (lf 918820095555379332) (lf 2064579) (lf 918820095555379332) (lf 918820095555379332)) (lf 59926672416811) (lf 14698602707) (lf 17114816731)) (node (lf 86321931657363) (lf 29140413874196) (lf 16980222109) (lf 3178785)) (node (lf 2214846487) (lf 35738289045536) (lf 61029808365639) (lf 12886007872)) (node (lf 29140078338083) (lf 8560262142083443769480) (lf 69826438324327) (lf 13892943916))))) (node (node (node (node (node (lf 286727) (lf 126455380754476) (lf 286727) (lf 286727)) (lf 55528357404677) (lf 876635) (lf 13503584176538449985582)) (node (node (lf 647215) (lf 116561655005256) (lf 647215) (lf 647215)) (lf 486415151055323172) (lf 5704925252) (lf 17249050861)) (node (lf 99516339658901) (lf 4228276247) (lf 53332690034775) (lf 3309861)) (node (lf 6375596059) (lf 1597507) (lf 468430992672604198) (lf 13422878792))) (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 7315497029) (lf 17248919785)) (node (node (lf 3288473609) (lf 2064463) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 9076798002144061571222) (lf 9445881518900173848766)) (node (lf 5838725143) (lf 549473243359428634) (lf 140202699612375) (lf 3211591)) (node (lf 35736342749209) (lf 46734412128261) (lf 15638257865) (lf 2064519))) (node (node (node (lf 581639) (lf 109964048269376) (lf 581639) (lf 581639)) (lf 1908903) (lf 1695943) (lf 67076786634802)) (node (node (lf 5570207763) (lf 139653010145376) (lf 5570207763) (lf 5570207763)) (lf 11879686289) (lf 1008925627905540248) (lf 3260675)) (node (lf 10805780617) (lf 4362592287) (lf 1859683) (lf 3162463)) (node (lf 123705863954585) (lf 8412670172895966150788) (lf 16846266603) (lf 125354526933016))) (node (node (node (lf 24740957921293) (lf 14227767363) (lf 24740957921293) (lf 24740957921293)) (lf 129204227498147) (lf 1728595) (lf 2056315)) (node (lf 46731190542357) (lf 3959840787) (lf 14698586269) (lf 3326223)) (node (lf 1286173) (lf 140200686117023) (lf 486445941139456068) (lf 10200743943)) (node (lf 6644080675) (lf 468418346611163204) (lf 15906676941) (lf 125354795368476)))) (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (lf 11611185315) (lf 1794253) (lf 17114718439)) (node (node (lf 1433745) (lf 126457259802696) (lf 1433745) (lf 1433745)) (lf 792728653582860428) (lf 14295802005) (lf 69827243663423)) (node (lf 99516339626117) (lf 4161159190) (lf 53332690001951) (lf 3195179)) (node (lf 3468267126628559306774) (lf 811075) (lf 8781695141208057757862) (lf 1695879))) (node (node (node (lf 4630814725) (lf 109963645616186) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 15906513101) (lf 1153052362330144976)) (node (node (lf 5436219409) (lf 117661971955796) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 123709622509781) (lf 141304359002305)) (node (lf 118208171532435) (lf 102816351084699) (lf 9371954918371161129118) (lf 3162443)) (node (lf 53328528777241) (lf 117111747322053) (lf 1908965) (lf 94568200896536))) (node (node (node (lf 1630343) (lf 117660629778496) (lf 1630343) (lf 1630343)) (lf 1908873) (lf 53331750395977) (lf 2023603)) (node (node (lf 3025491222364862709779) (lf 16913317990) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1581233) (lf 8255168603) (lf 3350935)) (node (lf 1269787) (lf 4228341807) (lf 7181492323) (lf 3318163)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 9224444023324234498218) (lf 94568469331996))) (node (node (node (lf 9887797121270329483268) (lf 15033172035) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167022243) (lf 6107619411) (lf 8255266875)) (node (lf 29139004465157) (lf 12550824099) (lf 15101239453) (lf 3277077)) (node (lf 17594132365324) (lf 1144019871287591070) (lf 1062977070778040516) (lf 11543085063)) (node (lf 11476967587) (lf 119311039013063) (lf 15906480301) (lf 98967589650476)))) (node (node (node (node (lf 1335431) (lf 12080242740) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 1794243) (lf 9372022478413690945710)) (node (node (lf 1695903) (lf 14362001487) (lf 1695903) (lf 1695903)) (lf 1062944631225090188) (lf 47834326425623) (lf 69827176546366)) (node (lf 6641530511650192507012) (lf 12953493657) (lf 69825364418591) (lf 3244337)) (node (lf 12819095707) (lf 1859779) (lf 1908841) (lf 14362402902))) (node (node (node (lf 13221601413) (lf 117660227125306) (lf 13221601413) (lf 13221601413)) (lf 10847144907794593103878) (lf 1941709) (lf 1153052362061512880)) (node (node (lf 14026940557) (lf 16913170516) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 123709622509721) (lf 17249050849)) (node (lf 18143619768341) (lf 1126004372998013082) (lf 6510329888) (lf 3293515)) (node (lf 35736342700049) (lf 117111478853765) (lf 7449976939) (lf 10201096216))) (node (node (node (lf 9739988966106397196292) (lf 16913006656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 32438613270563) (lf 12396644407632502292496) (lf 1859795)) (node (lf 15944596496403) (lf 434227) (lf 2056411) (lf 3326217)) (node (lf 10404368998033204142098) (lf 69823216705567) (lf 15369789603) (lf 3211631)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 1639370194860736556) (lf 10469531676))) (node (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064422562) (lf 14430150867) (lf 16980599003)) (node (lf 83417800140907063963435012) (lf 29140480991253) (lf 16980287693) (lf 3195163)) (node (lf 10805813389) (lf 4362584112) (lf 1062977070777794724) (lf 12482723847)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 139104127393965) (lf 13087637548)))) (node (node (node (node (lf 873787397950718084) (lf 123157382692916) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369347237) (lf 1679437) (lf 16040960177)) (node (node (lf 2214731789) (lf 15301640271) (lf 2214731789) (lf 2214731789)) (lf 4228259887) (lf 51682885550102) (lf 9445881521099734106334)) (node (lf 2080579607) (lf 1531963) (lf 123710025195735) (lf 3277119)) (node (lf 14966841503) (lf 55531042054213) (lf 7047258185) (lf 15301927012))) (node (node (node (lf 1105927) (lf 16912957498) (lf 1105927) (lf 1105927)) (lf 1035923583015338118) (lf 647239) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 16913186902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1369121227842879504) (lf 119311307448473) (lf 3187075)) (node (lf 13745371906056) (lf 4362592315) (lf 15101321425) (lf 3342673)) (node (lf 87045020344130017658339344) (lf 125908377182341) (lf 7449960491) (lf 13892780056))) (node (node (node (lf 110511187370117) (lf 647235) (lf 110511187370117) (lf 110511187370117)) (lf 10994736881380318601250) (lf 15101206729) (lf 17114783975)) (node (lf 46731190509587) (lf 483379) (lf 15101288661) (lf 3211535)) (node (lf 102814874558611) (lf 106115691405487) (lf 8634112179769926238370) (lf 3342703)) (node (lf 1335331) (lf 40136939708425) (lf 139104127639781) (lf 13892812828))) (node (node (node (lf 918828891648401540) (lf 17046683715) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055082509) (lf 14430134419) (lf 17114816699)) (node (lf 117108257235091) (lf 3557064724) (lf 1135030266031145164) (lf 3277089)) (node (lf 4228128799) (lf 4362469408) (lf 61029808365607) (lf 1597447)) (node (lf 55528357404707) (lf 8560262142083443753096) (lf 61030076833839) (lf 116559775957036))))) (node (node (node (node (node (lf 286739) (lf 16912842796) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 12175328519692063703106) (lf 16040943847)) (node (node (lf 9961593105864873607174) (lf 117661166649416) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 486415151055323148) (lf 5704925204) (lf 140754468946156)) (node (lf 117108525703317) (lf 3422871575) (lf 69825498701915) (lf 3211559)) (node (lf 4228112407) (lf 565315) (lf 495453140528185382) (lf 647175))) (node (node (node (lf 2483134469) (lf 105565599039546) (lf 2483134469) (lf 2483134469)) (lf 125906229502117) (lf 486432745389064204) (lf 17248919761)) (node (node (lf 5435957257) (lf 2064591) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (lf 84023517438318590189256710) (lf 4501284809600976371738) (lf 140202699579551) (lf 3227975)) (node (lf 53328528793625) (lf 55531042021381) (lf 1908967) (lf 17046683655))) (node (node (node (lf 1122439) (lf 12885549120) (lf 1122439) (lf 1122439)) (lf 1450149) (lf 1827023) (lf 2056439)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 1450157) (lf 1008925627771322520) (lf 3285391)) (node (lf 14563942553) (lf 8523358271) (lf 6913040483) (lf 3211615)) (node (lf 123708011454623) (lf 1630279) (lf 15906726059) (lf 126454038577176))) (node (node (node (lf 24740957888517) (lf 14228676692) (lf 24740957888517) (lf 24740957888517)) (lf 129205167038635) (lf 5839167571) (lf 8523833451)) (node (lf 29138736029701) (lf 12550840499) (lf 16980336797) (lf 3178773)) (node (lf 144131132739452940) (lf 140200551866543) (lf 486445941139456036) (lf 10201653272)) (node (lf 2886000675) (lf 468414498119122952) (lf 15906676909) (lf 126454307012636)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 12148056227) (lf 1925325) (lf 16040911023)) (node (node (lf 1302663) (lf 16913072200) (lf 1302663) (lf 1302663)) (lf 1062946280693907620) (lf 972894631594852500) (lf 69827243532351)) (node (lf 117108525670533) (lf 3355754518) (lf 69825498701855) (lf 3244331)) (node (lf 10805829783) (lf 1614019) (lf 9076843046387410583718) (lf 14227767303))) (node (node (node (lf 2508919334607006007301) (lf 12482895930) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3154436131) (lf 14027432077) (lf 1153052362330144944)) (node (node (lf 2951695242168969035784) (lf 123159530176596) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12819226795) (lf 119311441764553) (lf 17249067233)) (node (lf 711652314142883974) (lf 855786745484361882) (lf 1843297) (lf 3195211)) (node (lf 35736342732817) (lf 125907840344261) (lf 15638241481) (lf 98966247473176))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 1044931881714614408) (lf 53331750395921) (lf 2056419)) (node (node (lf 10403094675) (lf 139653412798566) (lf 10403094675) (lf 10403094675)) (lf 1450129) (lf 6376087579) (lf 3178761)) (node (lf 32437673631771) (lf 4228341791) (lf 6913024035) (lf 3342687)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 1941613) (lf 98966515908636))) (node (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 837765199746654370) (lf 5839151123) (lf 8255135803)) (node (lf 46731190509573) (lf 12550824083) (lf 16980385997) (lf 3211543)) (node (lf 10805813403) (lf 1581121) (lf 1062977070778040484) (lf 11543830572)) (node (lf 11476983971) (lf 128107668906183) (lf 139104127590605) (lf 102266124582956)))) (node (node (node (node (lf 1335443) (lf 13893009460) (lf 1335443) (lf 1335443)) (lf 125906229436579) (lf 1925315) (lf 16040960233)) (node (node (lf 1695919) (lf 14362992726) (lf 1695919) (lf 1695919)) (lf 1062946280693858444) (lf 51682885648454) (lf 69827176415294)) (node (lf 1237015) (lf 1482905) (lf 105784551419033653416149022) (lf 3260721)) (node (lf 14966579355) (lf 1613893) (lf 7047274597) (lf 15033171975))) (node (node (node (lf 11074183301) (lf 123157785346106) (lf 11074183301) (lf 11074183301)) (lf 11745419427) (lf 1679501) (lf 1153051262549885104)) (node (node (lf 11879456905) (lf 139652204838996) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 119311441666201) (lf 17249050817)) (node (lf 13745439023113) (lf 1126002723126591642) (lf 53332622835744) (lf 3342667)) (node (lf 53328528744465) (lf 125907571875973) (lf 7315742763) (lf 13087473688))) (node (node (node (lf 9740205138888510980100) (lf 139650862661696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 58827831877675) (lf 14027432137) (lf 1859763)) (node (lf 29138736029715) (lf 3959857203) (lf 1794203) (lf 3178765)) (node (lf 10404369013426501156891) (lf 8523341871) (lf 15772475619) (lf 3244399)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 15906726117) (lf 13087506460))) (node (node (node (lf 112710479093893) (lf 15436636262) (lf 112710479093893) (lf 112710479093893)) (lf 1417261) (lf 14698586323) (lf 16980598971)) (node (lf 83418980732527781374738436) (lf 3557179428) (lf 14295867549) (lf 3244315)) (node (lf 10537312397) (lf 4362584096) (lf 1892455) (lf 12483354682)) (node (lf 8338730055520019054755) (lf 8560226109437932765320) (lf 9298226494919463764140) (lf 109962706092076)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 12148056197) (lf 5436448837) (lf 17248936169)) (node (node (lf 3288473613) (lf 15302516836) (lf 3288473613) (lf 3288473613)) (lf 7449485359) (lf 122610110882003) (lf 9445881521099734106302)) (node (lf 47830836387863) (lf 279255615845777434) (lf 140202833862875) (lf 3350935)) (node (lf 1318945) (lf 46734143692805) (lf 15638257893) (lf 15435874311))) (node (node (node (lf 73735) (lf 139650460008506) (lf 73735) (lf 73735)) (lf 1368229) (lf 778319) (lf 811091)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 11879702701) (lf 123709622395033) (lf 3195139)) (node (lf 17593863946248) (lf 35738356244511) (lf 15101321377) (lf 3227987)) (node (lf 87046200935750735069642768) (lf 8412670172896167502018) (lf 4501501009324950700074) (lf 116558433779736))) (node (node (node (lf 110511187435657) (lf 1695811) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 14027399313) (lf 17114783959)) (node (lf 46732801122323) (lf 417827) (lf 16980386011) (lf 3244303)) (node (lf 120409073885339) (lf 106115691405471) (lf 1876069) (lf 3252619)) (node (lf 2617548835) (lf 57729796874309) (lf 130307900350637) (lf 116558702215196))) (node (node (node (lf 647185) (lf 17047249022) (lf 647185) (lf 647185)) (lf 59926672416805) (lf 14698569875) (lf 16846250171)) (node (lf 99516339626131) (lf 12148170901) (lf 1008926177527169180) (lf 3178789)) (node (lf 6375612447) (lf 12953575601) (lf 61029808136231) (lf 1105987)) (node (lf 55528894275619) (lf 647245) (lf 69826438324271) (lf 117659287601196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139649520484396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773132750418740527108) (lf 1695949) (lf 17114718443)) (node (node (lf 1187975) (lf 123158724870216) (lf 1187975) (lf 1187975)) (lf 486415151055273996) (lf 46734747664404) (lf 2089087)) (node (lf 117108257235077) (lf 4228177943) (lf 53332690034719) (lf 3309863)) (node (lf 6375596055) (lf 581699) (lf 9076870068535266394310) (lf 1695751))) (node (node (node (lf 2483200005) (lf 12482797626) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 14027432133) (lf 17248886993)) (node (node (lf 3288604689) (lf 17046683727) (lf 3288604689) (lf 3288604689)) (lf 7449600047) (lf 9076798002144061472918) (lf 17249067261)) (node (lf 118207768879251) (lf 105015911276699) (lf 9371954918371161194702) (lf 3260743)) (node (lf 53330676293663) (lf 97926090784102505085681668) (lf 15638257865) (lf 17046757502))) (node (node (node (lf 1237127) (lf 13893107776) (lf 1237127) (lf 1237127)) (lf 1908901) (lf 1958095) (lf 2023651)) (node (node (lf 5570224147) (lf 16913301604) (lf 5570224147) (lf 5570224147)) (lf 12953460909) (lf 1794139) (lf 3293443)) (node (lf 14563877001) (lf 69823350956079) (lf 7181475939) (lf 3244383)) (node (lf 88521223381137) (lf 56630687899719) (lf 16040943787) (lf 16912678936))) (node (node (node (lf 42334217805837) (lf 14362001475) (lf 42334217805837) (lf 42334217805837)) (lf 102816082649251) (lf 6107603027) (lf 8523833435)) (node (lf 46730922074117) (lf 12148170915) (lf 15101239501) (lf 3195157)) (node (lf 17594132414484) (lf 140200551866527) (lf 468429893160960036) (lf 10469212167)) (node (lf 6644097059) (lf 468418346611163144) (lf 16980484301) (lf 16912711708)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 15369281699) (lf 1794255) (lf 17114718383)) (node (node (lf 1433735) (lf 14227767375) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 1761367) (lf 69826438225983)) (node (lf 117110136348821) (lf 4161060886) (lf 69825364451415) (lf 3309867)) (node (lf 12819112095) (lf 1630403) (lf 9076870068535266164902) (lf 14228185172))) (node (node (node (lf 13221568645) (lf 13893058618) (lf 13221568645) (lf 13221568645)) (lf 6912532515) (lf 1679557) (lf 1071986469257216176)) (node (node (lf 10805715085) (lf 125358553464916) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 119311441764505) (lf 17249067201)) (node (lf 963857191877664902) (lf 1126004372998078634) (lf 6510329936) (lf 3244363)) (node (lf 53328528777233) (lf 112713432342661) (lf 1908937) (lf 102264782405656))) (node (node (node (lf 40133852209157) (lf 125357211287616) (lf 40133852209157) (lf 40133852209157)) (lf 1400875) (lf 53331750363153) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 17047715966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460881) (lf 1827035) (lf 3211529)) (node (lf 32437539397651) (lf 8523341883) (lf 15504023779) (lf 3309933)) (node (lf 123708011454621) (lf 127008023060679) (lf 59930565189677) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 1053937981860438178) (lf 6107586579) (lf 17114833147)) (node (lf 46732801187861) (lf 837768498751226002) (lf 15101173917) (lf 3227927)) (node (lf 10537361557) (lf 35738356162593) (lf 1044961022799544484) (lf 12080021511)) (node (lf 12013854883) (lf 119310502125705) (lf 139104127590573) (lf 105564659515436)))) (node (node (node (node (lf 1597587) (lf 116560312827956) (lf 1597587) (lf 1597587)) (lf 12148121765) (lf 1925339) (lf 17248936173)) (node (node (lf 927837191354318982) (lf 15033172047) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 51682885648406) (lf 69826371108926)) (node (lf 1677910035) (lf 1581209) (lf 105785658228184424664121374) (lf 3309873)) (node (lf 12819095703) (lf 46734412161093) (lf 57731273498697) (lf 15033491552))) (node (node (node (lf 13221798021) (lf 125356808634426) (lf 13221798021) (lf 13221798021)) (lf 15503515811) (lf 1695823) (lf 1007715)) (node (node (lf 11879587985) (lf 123159664394326) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 123709622493385) (lf 17248821441)) (node (lf 144128933447761928) (lf 9224227823600260169882) (lf 6510215200) (lf 3178833)) (node (lf 53330676293657) (lf 125908377247941) (lf 7449960547) (lf 109961363914776))) (node (node (node (lf 84122371432581) (lf 13422362691) (lf 84122371432581) (lf 84122371432581)) (lf 10994520702001000833058) (lf 15101206733) (lf 1728691)) (node (lf 46730922074131) (lf 3557187619) (lf 14967070931) (lf 3195149)) (node (lf 10404369013426501148690) (lf 8523341855) (lf 15504007331) (lf 3285391)) (node (lf 8264866511433774596240) (lf 1646665) (lf 16980484331) (lf 109961632350236))) (node (node (node (lf 112711552966797) (lf 2064451) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131685) (lf 14295916691) (lf 17114816747)) (node (lf 83418980840616371454885892) (lf 3557179412) (lf 16980287645) (lf 3277083)) (node (lf 720662262378037388) (lf 35738289045536) (lf 57731273252903) (lf 12885426183)) (node (lf 1351717) (lf 8560262138234951729288) (lf 1957999) (lf 11543371820)))) (node (node (node (node (lf 1409359877) (lf 126455917625396) (lf 1409359877) (lf 1409359877)) (lf 15369412773) (lf 7315529805) (lf 16040927441)) (node (node (lf 5435957261) (lf 15435874383) (lf 5435957261) (lf 5435957261)) (lf 3154468903) (lf 9076798002144061571270) (lf 9445881521099733975230)) (node (lf 5838675991) (lf 549473243359494186) (lf 140202833862871) (lf 3178821)) (node (lf 18144022470681) (lf 55530236715013) (lf 128108608659657) (lf 15436144742))) (node (node (node (lf 188423) (lf 12885450816) (lf 188423) (lf 188423)) (lf 1450151) (lf 909391) (lf 811059)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 12953460911) (lf 1008925627905638600) (lf 3227907)) (node (lf 17593863929864) (lf 69823350956091) (lf 141302345490593) (lf 3277139)) (node (lf 88521357631641) (lf 7822338331541218279556) (lf 16040960235) (lf 117657945423896))) (node (node (node (lf 13490069641) (lf 1597519) (lf 13490069641) (lf 13490069641)) (lf 129204361732267) (lf 15101206673) (lf 16577781975)) (node (lf 15944596496389) (lf 417811) (lf 15101288605) (lf 3260687)) (node (lf 120409073901723) (lf 140200686117051) (lf 55531981545509) (lf 3187075)) (node (lf 2885984291) (lf 44535120437257) (lf 139104127639725) (lf 117658213859356))) (node (node (node (lf 385055) (lf 13422420040) (lf 385055) (lf 385055)) (lf 59926403915789) (lf 1744981) (lf 16846119099)) (node (lf 117110136283283) (lf 12148056213) (lf 1135030266031079580) (lf 3227941)) (node (lf 2080595991) (lf 12953575585) (lf 495453140528414790) (lf 1597575)) (node (lf 29140078338053) (lf 745551) (lf 69826438291503) (lf 123156845821996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc2a468c5030a65 0xd0c469c4970c82 0x106246ac1230a16 0x126246bc4e509f2) (w 0x105400d48d9823e 0x236e0f5826f082b 0x237633b86790831 0x1c4246fc6851119)) (q (w 0x21415d86d90ebe 0x2386162862c8e23 0x237e46f85e91119 0x1b2600386cb0d91) (w 0x238e22f82cd0c65 0x101435f875d0e5d 0x239e1d088e5800e 0x1214474c0d10601))) (q (q (w 0x2044270888308ca 0x15142b281f70402 0x175c2f388890832 0x220442c85cd0bc2) (w 0x22c1b448eb910a 0x23ac34248ed8112 0x196c445865d0c96 0x223446f87f50d36)) (q (w 0xefc274846091bf 0x18ac1108427059a 0x17842b6856b0c5a 0x237c2c985951112) (w 0x191c32d888b111a 0x237e44088590d36 0x23ae26e84ed0831 0x1a12477c2d305f1)))) (q (q (q (w 0x222c2ca88890bc2 0x1062478c8df0c16 0xbda479c4e109e6 0xad412648f585a6) (w 0x23e623c84a891ef 0x222247dc2d505e9 0x17a42f087f50402 0x220c07782f90d0a)) (q (w 0x216446b88f30fae 0x181c47ec2d31102 0x1b0435f48ff91be 0x2042360c0070d7f) (w 0x1d8436d48ff91fe 0x240600380850d7a 0x59c032814f029a 0x6c41ba414d82d6))) (q (q (w 0x210a482c3391207 0x235c3eb89050622 0x220430388eb110e 0x11f432c490590b2) (w 0x1a7c48288fe88fb 0x23a409d48ff91be 0xc5402687b7023e 0x159411581f7049a)) (q (w 0x185444285450b02 0x17342f088890c36 0x204230ac5f70d0a 0x192c32e861511fa) (w 0x222c30388f111fe 0xdd230ac8df0c16 0x7ac1394885836e 0xbda444c2950522))))) (q (q (q (q (w 0x137c20c48df85aa 0x7140ea809691d3 0x23f6163838091e3 0x8ea47fc22b0499) (w 0x80417a490583da 0x24260fb82f4920f 0x1b8a30ac6151119 0x1ca4365c0850d96)) (q (w 0x160431f830c8dc7 0x243608783009217 0x15436c875f0d99 0x13409e490f810a) (w 0x244e23284849223 0x127a48ac1d1012d 0x13bc474491788e6 0x2466284853291d3))) (q (q (w 0x246e2a785a10b11 0x14ca48ec6750cb1 0x11cc252491f8362 0x248e1a283729243) (w 0x1cb2492c66f0d09 0x21420286db0ec2 0x24a61a78694924f 0x18b2495c2cb0c65)) (q (w 0x1dd400d492d8596 0x3ec00d492f9052 0x1e3c44880969263 0x15142ca85669267) (w 0x2196432801a926b 0xc5449bc3171015 0x1c2e3b0870a9273 0x24ee16282cb0fdd)))) (q (q (q (w 0x18d2379c7610de5 0x123249ec45b0d6e 0x24c632985531262 0xf0a49fc1d30291) (w 0x25061fc83f7084e 0x25a4a1c5e90d09 0x63c04b42bf857e 0xd7404b49458552)) (q (w 0x25261698308928f 0x252e1c6838f07ed 0x19d4198494d8036 0x8d611a824c929f) (w 0x213a4a8c3b10add 0x19141984953926a 0xf3c32f84a492ab 0x1c9e3ab872692af))) (q (q (w 0x18d24acc60b0d39 0x15b24adc2c50bd2 0x17bc2b6495d8bc2 0x2586108830092bf) (w 0x25a4b1c54f0ad5 0x10624b2c36106c6 0x96a4b3c6710ce6 0x96e14082870b6a)) (q (w 0x1a52143c2bd012d 0xd6c4a345b58a12 0x19d433d88ce86b7 0x25a60e58148928f) (w 0xce41a289470661 0x25b6130833492d7 0x1a7a4b7c0a306f5 0x1aa44b8c51f0cba)))))) (q (q (q (q (q (w 0x25d600f82fa92e7 0x25de1b28367012d 0x10124bcc5a710a1 0xf3c254497b8e5a) (w 0x25fe355892492fb 0x250a4c0c3b10ad5 0x12f44b449838d66 0x261e1a7830a930b)) (q (w 0x262630782c10c65 0x1a524c5c6b31159 0x19a418f498d8c76 0xbdc3208486931f) (w 0xf9405283e29323 0x265623284969327 0x265e0ca84d90a55 0x26662d985b70ac5))) (q (q (w 0x266e05180a106f1 0xf3c4ab86530b19 0x8c41178900933b 0x267e18583090242) (w 0x10124d0c5450ac9 0xafa35dc6bb0e56 0x16bc31a42bf859e 0x256633789588e57)) (q (w 0xfda4d1c64d0d39 0x12324d2c05b0766 0x15442b549a7820e 0x25a4d5c5d51353) (w 0x6741ba42c18582 0x146c23c849e935b 0x18142aa8586935f 0x26ce2eb862a9363)))) (q (q (q (w 0x4a425149b58c0e 0x8841dd856e936f 0xec42cf856e9373 0x1d7c37249bb8a9e) (w 0x3d600380f50d72 0x1c6e36f87570e35 0x3344dec4d502c1 0x26fe07482fa819b)) (q (w 0x2706342842f12cd 0x270e01f80410619 0x2716342867111d5 0xa4a48ac1c31229) (w 0x45409c49c784ca 0x23ae2a888ea9393 0x1cc24e5c0770529 0x230a362c4050d8a))) (q (q (w 0xb2c31a47318d66 0x273e07482f8939b 0x19bc41e80ef11bd 0x19bc41187e90cea) (w 0x274e074848693a3 0x15b22d0c5a10ad9 0x235c4e849d58b5a 0x19bc43e88a90ce2)) (q (w 0x27461ca848891af 0x14c24ebc39b0911 0x18f424349d98a02 0x3bc4eb49db8ace) (w 0x277e0db813893bb 0x120a4f0c5450ac5 0x6a41ba49e388ca 0x1cbe397840493cb))))) (q (q (q (q (w 0xc024f3c33b1109 0xc4446b49e9844a 0x271635989c493d7 0x230a4f6c33b06e9) (w 0xc543e489c513ce 0x22a44b385e711ae 0x215433a883d10fa 0xdea46bc66f13d6)) (q (w 0xc543e449678362 0xc224e2c375036e 0x27be16d89eb8676 0x23ea4f8c127019d) (w 0x34417b49f38402 0x27de2a2857e93eb 0x21f446b88f31169 0x23ce33788a90ce2))) (q (q (w 0x14da36dc6db0109 0xf1c2c149f98356 0x27f608f830a93f7 0xbe44ffc6410909) (w 0x27861cd89e09403 0x280e08d81171201 0x1212502c2d305e9 0x15344724a078c72)) (q (w 0xe6c2434a098a96 0x2836074813e9417 0xf9a507c5c70c5d 0x38417b4a11889e) (w 0x2856169830c9427 0x101250bc2e50601 0x27fc17b47358e6a 0x196250dc0ef1433)))) (q (q (q (w 0x161a50ec65b0aae 0x1b4250fc65b0c16 0x3bc0dd46d18eba 0xa641844a2181d2) (w 0x289619c83089447 0x1a390c75d0e41 0x1252513c75f0d72 0x7d2514c46b0a06)) (q (w 0x8842b64a2b84c2 0x28be2e3826e945b 0x28c608a85010945 0x2372519c0e91431) (w 0x25a46ec67b1052 0x153c50f4a358eea 0x28e608a84a2946f 0x126251dc4290c69))) (q (q (w 0x18e42414a3d88ca 0x111c2208632947f 0x290e2a8856c9483 0x291e2d58a458baa) (w 0x244a524c0ef05ed 0x19143504a4b81de 0xf1c24c46a18d46 0xfc2526c4650d47)) (q (w 0x1a6a527c38d071e 0x133c24f4a518c9e 0x16fc20c4a5389a2 0x295631986350866) (w 0x289252bc5ab0ae5 0x49c2514a258456 0x18f4240856694b3 0x296e02683f88903))))))) (q (q (q (q (q (q (w 0x23c44b2860f0d41 0x18c2478c53d03aa 0x1d9252ec6070bb2 0x11c0228769130a) (w 0x20a447487ce930b 0xf0e1c683c29053 0x5da474ca4f14a9 0x13541984a4f80de)) (q (w 0x19441964a5589a6 0x268c50f432d8666 0x1d5c36f43338c16 0xd6438d80848dbf) (w 0x197c1e784a68e37 0x128432484a69347 0x129e2fb862c8943 0x297e2f2821b0ae5))) (q (q (w 0x1be2530c65f1235 0x6ec37cc6d90ebe 0x3440a441bb810a 0x1e4c28084a094c7) (w 0x1be637c808494cb 0x249a533c4810905 0x2272287c5130a1e 0x192c19745138b56)) (q (w 0x7be0f7865894d3 0x16fc2e28a690d39 0x17942b94a698cfa 0x10a4219863094d7) (w 0x19f4132832e94db 0x28d64178a3494df 0xa4621984350521 0x1c5638a87570df5)))) (q (q (q (w 0x180439687610ea5 0x1afc37a472d880a 0x7d235fc153000e 0x19f41974a7184c6) (w 0x29d6130832e94e7 0x1bf2143c2c9050d 0x1c10486b90ebe 0x1bf631f85648d73)) (q (w 0x251253bc64d0b11 0xe6c1f140b7816e 0x29e628086a4928b 0x1a53dc2630519) (w 0x1b7c04246bd8d7a 0x125a53ec6f10dbf 0x161a53fc465023e 0x265a540c65f079e))) (q (q (w 0x5bc0664997888a 0x28be1578a2e819b 0x184a1e9c38f07a5 0xe3c1e84613888e) (w 0xf561c783d487a3 0x14a2293c4450a4d 0xe4c2ad4529888a 0xf061c683c08ab7)) (q (w 0x14aa1dec38d0779 0x12411d452b888a 0x241615589048477 0x4b2097c047025d) (w 0x1104230412d808e 0xefe1c683be88c3 0x114a092c03f0249 0x10c1e444538872))))) (q (q (q (q (w 0xf2e02183ca8793 0x14a1e6c0430799 0xf402a4053807a 0xe9e1c283a680ab) (w 0x145228bc43d0a2d 0x10f428c4515887a 0x180621f86008a33 0x11421d4c3850751)) (q (w 0x10fc30144518872 0x11c61c484708c07 0x261a119c0410465 0xb9c4b0498785b6) (w 0x26862ca89a092c3 0x271a4dac6a71369 0x12ec4d249c78bbe 0x20a64178828934b))) (q (q (w 0x23aa4cec65f1339 0xf448748eb8726 0x25064a58940921f 0x2702498c3931261) (w 0xe2c504494b871a 0x1cb621f872c9383 0x280a478c6b711e1 0x29044744a03807e)) (q (w 0x1b0e361800691d3 0x212003c6c7000d 0x1b6404246c78dba 0x21637080848db3) (w 0x11c2202c7330809 0x1d0423846dd8e7e 0x11c639e84708dc3 0x1d42399c75f0e85)))) (q (q (q (w 0x1d7c36c473d8ebe 0x1b5e3b086d68db3 0x1af2373c7610dcd 0x1d844bd46bd8ec2) (w 0x1c963ae87248e7f 0x1bba374c75d0dd1 0x1d7437f46ef8eba 0x11c63ae84708dff)) (q (w 0x1b0a380c7570e01 0x1d2c00346c38eae 0x2163a58084800f 0x1b4a202c74b0809) (w 0x1c7438446d38e3a 0xe4e1c9801a8e13 0x6a1c6c38d0035 0xe4400d44098812))) (q (q (w 0xe0e1c1801a8723 0x6a1c7c38f0035 0x1dec00d44138826 0x1d0642f801a8e3b) (w 0x6a3a1c8610035 0x1fcc00d474b90b2 0x1d5e43e801a8ea3 0x6a3aec8710035)) (q (w 0x21d400d475f8faa 0x1dee434801a8ec3 0x6a3eac80f0035 0x1ed400d47f39082) (w 0x203e43c801a8f6b 0x106200dc86d0035 0x3c20c4017802e 0x6600c8418801f)))))) (q (q (q (q (q (w 0xf2220cc77f0831 0xe1c1e543c9870e 0xf361c383cc8797 0xf2a1e4c43b0791) (w 0x10ec1e643cb8876 0x1d0e3c58742879b 0xf421e9c44307a5 0x110c1ea43d18886)) (q (w 0x1dfe024890487ab 0xe3a1c1c77d0705 0xec38e438f8096 0x1d063c487408e3b) (w 0x1d2a20cc78b0831 0x1db43a8474b8f06 0x1d5e3d387568ea3 0x1d7a3aec79b0eb9))) (q (q (w 0x1e7c3b0475f8ed2 0x1da63c9877a8ec3 0x1f523bdc78f10c9 0x1de43f9478b8ee2) (w 0x1ed63b287b48f1f 0x6a3eac7a3101d 0x5c3bd401b8f2e 0x162c323858e8fe7)) (q (w 0x203e169830a8b17 0xcd2420c64f0919 0x192c4aa485985d6 0x218633d832e90bf) (w 0x219616b82d90d81 0x2ea434c0fb13e1 0x104a436c05d08ba 0x1962438c2ed05d6)))) (q (q (q (w 0x197c1e948758aa2 0x5a43cc4a10946 0x6243ec2ed14de 0x298a482c26114e6) (w 0xb4c40782f7022a 0xe0c3a0890092ab 0x27c6365874c92f7 0xc3408a82410291)) (q (w 0x1e544804a098456 0x161a531c86b112e 0xf32537c65b0c22 0x1a7a371c43b0dc6) (w 0x2a0e53f83390a02 0x1fca542c2550e59 0x5c3af47f38032 0x5c4974a878032))) (q (q (w 0x5c3da4a898032 0x643a84a8b8032 0x1c3c12c4751802e 0x1c3e2dd8259800e) (w 0x1802546c115130d 0xbda547c0850eb2 0x19ac18f4a9181d2 0x2a4e26681528cd7)) (q (w 0x6400b800f0f1d 0x5c007878a952b 0x11a42424a978032 0x2a6e00b875c9533) (w 0x179c3a8c00f0ea1 0x45c0654a9d8ff2 0x15340f440cb88d2 0x14344934a9f84a6))))) (q (q (q (q (w 0x3c5444aa18a0a 0x2a8e2a285829513 0x2a96227844b1541 0x1f82553c0e30909) (w 0x2a5a554c1b70352 0x17b42ed8a97902a 0xd1c1a486c69557 0x2abe22b8634955b)) (q (w 0x2a9a543c00f150d 0x211c54a4ab188ca 0x1fce00787f2952b 0x1a52559c04d027d) (w 0x119c242435386a6 0x2ade13b898e956b 0xd4a55cc5f70b11 0x190a1a9c6690a1a))) (q (q (w 0x1a4255dc3890716 0x1afa55ec43f087a 0x5f434a4abf818a 0x2a6435e4ac182f6) (w 0x133455f4ac38db6 0x68c0c38138957f 0x1ad43538854958b 0x2b263598896958f)) (q (w 0x2b2e1c48385090d 0x1452566c6bd0e09 0x2ad436f87491226 0x10e421e8534959f) (w 0xe441c9865895a3 0x2b5620e848895a7 0x4f2398c6a70e61 0x2aea56bc03f007a)))) (q (q (q (w 0xa743494abb85b6 0x3f408587b495b3 0x19c43398a8a95b7 0x61409c4a8b8f76) (w 0xd5c1aa86da95bb 0x2b860db837a95bf 0x2b8e3388673152d 0x2002572c5e10fc5)) (q (w 0x178440e4ae78bc2 0x640078a9a95d3 0x2a5244ec89d0bce 0x178444e4a9b8bce) (w 0x1eec0078a8a913b 0x1fca545c6730ce2 0x5c3ea47f39122 0x2bae4528019001e))) (q (q (w 0xdd2576c34d0615 0x1cc01c4aef8346 0x2bce2d483be95e3 0x25f257ac1b30d8d) (w 0x11e432c497d8cbe 0x21bc3cc892695ef 0xe142414af99136 0x10f42974afb8712)) (q (w 0x42c00d4afd8872 0x190a57fc7e101fa 0x17f43494b0183c6 0x1016202874e8bfb) (w 0x1a6a3a7c34f0d25 0x160a581c6070cee 0x46c5764b058c7a 0x151c2b14aed85b6)))))))) (q (q (q (q (q (q (q (w 0x2c262348642960f 0x61c29942e385c6 0x11a42434b0b82f2 0xd341a586c6961b) (w 0x16de2db8642869b 0x2c3e2b1863d0905 0x15fa588c5090d21 0xd1434a4b138bee)) (q (w 0x2c5e329848c962b 0x15ba58cc51f122d 0x285a58dc3b1162e 0xb7c35e4b1d8212) (w 0x14443634b1f85ba 0x9ac0fa4b218e5e 0x11ac23688e49647 0x2c9e31d8692964b))) (q (q (w 0x14ca594c42f1081 0x1cba518c1391462 0x2cb61e48b2b8e4a 0x2cbe16983450615) (w 0x9ba160c2cd0581 0x56c19841ed83da 0xbac53a4b3185da 0x2cce10282f894eb)) (q (w 0xdd20f6c2ab03d9 0x2cde1a18b35834e 0x257259cc4bb0919 0x13cc5444b3b8b56) (w 0x4542808878967b 0x84c1138414967f 0x2c4e589869a9683 0x15aa5a1c42f0ae5)))) (q (q (q (w 0x1784342894b0c9a 0x2d1e0d58138968b 0x2cf641784e11679 0x1a125a4c6850ce2) (w 0x193c3424b4b8ce2 0x2d242eb8b3c969b 0x2d26284852e967b 0x15ca5a7c3c70afd)) (q (w 0x269a5a8c3950bc2 0x155432c4b538766 0x2d5e31e857e96ab 0x249a5acc1150941) (w 0x119424a4b5b8cce 0x2d6e3328b5a96bb 0x2d7e36c86d500d1 0x190a5b0c42f0785))) (q (q (w 0x6ac2994b638b72 0xd1c1a4892696cb 0x1bf637e82f496cf 0x1af443280d505ed) (w 0x2c4a5b4c6db0d8e 0x140c4934b138a02 0x6e41bd4b6b8a16 0xd040dc892696db)) (q (w 0x2dbe1b9837b166e 0x123246ecb2911b9 0x8ac4a44b718c92 0x34c3604b738b1a) (w 0x35c07386bc96eb 0x293608f8a4c96ef 0x24ba5bcc6410931 0xc325bdc2e705d2))))) (q (q (q (q (w 0x47c1e384990c82 0x2dfe0cc812c96fb 0x126a5c0c7450a2d 0xf7c2b14b83878e) (w 0x2e1e02f83f4970b 0x14d25c4c5af0c65 0x160a5c5c0a50142 0x4841e386c103c6)) (q (w 0x1a6c0cd869c83c7 0x1a6a5c6c60b0cb6 0x28da5c7c51f0d5a 0x13e45444a378b3a) (w 0x16f42d784a69723 0x179410d856c894f 0xb144e54b938a9e 0x20bc2728b909397))) (q (q (w 0x18142aa85889723 0x18142aa8a80972b 0x2e662ce8962972f 0x1b025cdc2010575) (w 0x18fc2b34b9d83fa 0x36417b4b9f85ea 0x81443286bd1743 0x1acc4ad4ba383fa)) (q (w 0x20d43598b3c974b 0x292631f8a48967b 0xbd4389829b1735 0x3ac05586c106ea) (w 0x6c417b837b01b2 0x209c5248831167a 0x20ec2a4863f0ee6 0x2e9448387ec9493)))) (q (q (q (w 0x2cf622d883b0c7e 0x20f4353865b12b1 0x6c41ba8339068a 0x151441c8b3d106a) (w 0x151441c85a71076 0x2cf62d28a1e92b3 0xfa402981ad12dd 0x3ac2af86bd0d9e)) (q (w 0xbdc17a80d901c2 0x29244ac882b0b36 0x1dcc413863f0a92 0x20c40778a0a8abf) (w 0x26424acc46308e6 0x13a44184a0b8736 0x20ec4b3883513ba 0xccc353883a9493))) (q (q (w 0x49424783d10b4a 0xd141a1830d107a 0x20f25d2c3390eea 0x8cc5d2865b068a) (w 0x25225d2c8390536 0x6840d686db0532 0x1c1c3788ba506ea 0xbcc00386c30d7a)) (q (w 0x292447a80d901c2 0x20ac3b98827105a 0x1602179c20503fa 0x2e82524c29d0532) (w 0x2e9636386c110ca 0xdd40d081ad1492 0x6b404e816a974f 0x21943898b9b013b)))))) (q (q (q (q (q (w 0x2ea6524820505ee 0x157c2cd8a491735 0x2eb6257848c9757 0xe541e3883312b2) (w 0x2ac05183e907ce 0x1c3d787171756 0x2ea406880d901c2 0x166c2af8773104e)) (q (w 0x2774418820503fa 0x6b41a086c68e2f 0x25661bd83730342 0x256417b80d90d81) (w 0x1dcc413882d05a6 0x7f410282f30e2e 0x13a441d42f39056 0xbec07788310e2f))) (q (q (w 0x25661798967106a 0x14cc05581890d8d 0xdd45d4c29b0a6e 0x20b438b88350362) (w 0x3ac36088310ee6 0xbec16b82d901de 0xbcc3b9882705ea 0x2ac29b42f392b2)) (q (w 0x2e924acc1b10e2f 0x1dcc413882d166e 0xdec1ba829b12b2 0x16bc47f49598362) (w 0x8140fe895891ff 0x24545044959940a 0x16bc356824d1312 0x6b41bd82b508b6)))) (q (q (q (w 0x34406c86c10d8e 0xd141a082f7107a 0x209c41682d30686 0x18441787750ee6) (w 0x2e9c1b94775896e 0x2da40c28136974b 0x1af4367809d00aa 0xbdc1bd82d91492)) (q (w 0x1dd43d780e10352 0x16544ac8835174a 0x157c3b98827105a 0x7f40fb82f307ae) (w 0x23d204eca05040a 0x26b44aa413781c2 0x1ebc03084bb0eea 0x8140fb82f3026e))) (q (q (w 0x1a922afca0503fa 0x28d40c8860b11ba 0x196c04c82391412 0xad441e86c7049a) (w 0xdec19c83450682 0x1dcc4168b3706ea 0x157c41a81b1105e 0xbdc06880d90d82)) (q (w 0x1ebc25d806105a6 0x27441c85a7026e 0x28140fb81fd040a 0x2761798773104e) (w 0x27604e8a1b1061 0xbce513871f074d 0x1eba2afc3171049 0x20941698a13062e))))) (q (q (q (q (w 0x1994321409d813a 0x14ca3bac72f0dba 0xb4c48348dd8a0a 0x121c31e856292ab) (w 0x26b610086fc92b3 0x3c20c82ef15a5 0x3c0894a09802e 0x645044113802e)) (q (w 0x127c259812c9413 0x1da428f865d0952 0x5c00c8391071e 0x197447c4ba58832) (w 0x104c3b4838f008e 0x197452884a891f3 0x29462218445088e 0x2bde33c865d15ed))) (q (q (w 0x2e9e15682b103e9 0x2eae33a867f15d5 0x197c2d383cf0b1d 0x2ebe35a892a8b1f) (w 0xcc23edc7db150d 0xbc1e14a8785ca 0x16241f68590805f 0x1a1432685709763)) (q (w 0x24025d9c5e11296 0xdbc18f81df052e 0xba43c741df8372 0x1b6c2868694852f) (w 0x17dc2c54bb595be 0x257610f895c976f 0x1d5a5dcc675150d 0x1a4a5ddc20d043a)))) (q (q (q (w 0x1b025dec3470bfe 0x10bc1e04bbf83f2 0x1b40bb43c1891a 0x16d431c84949783) (w 0xe7c4724bc38a12 0x113c1f44bc58732 0x165c2a289fa978f 0x2f26227853493f7)) (q (w 0x2f2e22781b90a6d 0x1622551c5971545 0x275a5e6c557046e 0x12c1e84bcf81c6) (w 0x2f462ed868487a3 0x26a61d885ad1351 0x2cb628485051659 0x2f4e25483ed0945))) (q (q (w 0x12625eac6470ad9 0x135c2954b5796ae 0x165c2b244d78336 0x5c3ab4bd78a8a) (w 0x159a5ecc8a90032 0x625edc39f040a 0x2d1a5eec4db09ce 0x177c3424b47823e)) (q (w 0x2f861d8848c97bf 0x159a5f1c2650669 0x2f962a285970736 0x2f66454800f17b1) (w 0x2f9e15682b30b95 0x29ea5f4c6450c8e 0x12c1e942138426 0xf5602583d487a7))))))) (q (q (q (q (q (q (w 0x2eaa53dc2e516f5 0x20bc5444b7b8cfa 0x1d463fc87509513 0x2b9a537c55514dd) (w 0x40c56d4ae78bd2 0x2e662f08b9895b7 0x2a725cbc5a3172d 0x11ec4344a9d8bd2)) (q (w 0x1b8e02186e290d3 0x1682591c2eb1645 0x19745c745a18a9e 0x165e2cb89e0971f) (w 0x32a109c5dd0425 0xb8454f40cb85be 0x2a7e16a8a1293c3 0x272a199c65b0665))) (q (q (w 0xbac48249cb8bd6 0x2c961c48b24920b 0x2e4a179c38505e5 0x10f45964b938b3a) (w 0x2a8621e8aa0965b 0x143a4bdc71d12f5 0x10f4590450f887a 0x2dae21e8b6a9643)) (q (w 0x2f12552c43d1549 0x2b445d44bab870a 0x2b3e21e8ace9753 0x2b0a0f1c03f03c5) (w 0x111c2c54ac39596 0x12c2c54bc58886 0x19e45444beb8092 0x2c8a5f6c67b0cee)))) (q (q (q (w 0x35c0654b238ab2 0x2cb61c38b2c8197 0x26041d884bb162d 0x2fc658b856a97df) (w 0x9942ec86050b95 0x17ac2ec8aea97e7 0x2ae61158ab897eb 0x28aa594cb2916f5)) (q (w 0x28ae17585570416 0x2fde10882230fa9 0x2baa37cc6f90379 0x29625fcc5e30baa) (w 0x175c3424a5988f6 0x2ff605f813c97f7 0xcc2539c5c514e5 0xa2a5ffc67f02ba))) (q (q (w 0x91c3164c0184ba 0x216633e88589807 0x2bca602c5d50ae1 0x2bce2b8856d085e) (w 0x1d62603c64d0d3d 0xa9c3484c09810a 0x1cc14a4c0b8d2a 0x303e30386a0981b)) (q (w 0xbea608c2cb0701 0xe6c4ac4c138402 0x18c260ac59b12b3 0x10ac3164c178c0e) (w 0x2cb42bf442b8c66 0x21861af88609833 0x25b260dc0e90909 0x25b60ae867f10e2))))) (q (q (q (q (w 0xc2260ec0eb10c9 0x10cc3424c1f869e 0xecc086848c9843 0x17cc2ef8018821b) (w 0xacc14485ca9847 0x19f40c9836b174e 0xd6c4bb855910b2 0xbac03b806f0032)) (q (w 0x984009800d12da 0x216616989fc8513 0x28aa5d3c1f70ac9 0xa244824a2b846e) (w 0x4c006896d00ee 0xa2410582928513 0x308c5fa426184c2 0x4c006896d04c2))) (q (q (w 0x2bec06e86bc84c3 0x241631f83088513 0xc224b6c51f07a1 0x139400c4c238c76) (w 0xb6c60f4c2589f2 0x2f162d28bc4983f 0x24c0664c279142 0x1a8e32086a29853)) (q (w 0xfd44fe811f1102 0x29045288249112a 0xcc44b5836b0d4e 0xc543dd812d1852) (w 0x8041ca88150602 0x24c2ca89a10ac6 0x19d42e68443012a 0x2ebc4238545002a)))) (q (q (q (w 0x2682124c441088e 0x47c3514c298402 0x294444a86a393fa 0x1eec096833906d6) (w 0xc4406683150662 0x220461488150602 0x24c12486230b5e 0x5433a85cd012a)) (q (w 0x7b40f881eb184e 0x2a7444e827104de 0x25420888a50bd2 0x1a1c1b54015881e) (w 0x7c6100856483d7 0x2e9c04980cd0601 0x7c440a82e5066a 0x173433a85450b2a))) (q (q (w 0x7c62a281f08493 0x164c0f883111029 0x17342208447175e 0x26820f8cbc51142) (w 0x19a418f837304ee 0xda435082719152 0x111422382db0676 0x20bc42380950126)) (q (w 0x173435382708c47 0x211c311833b05b6 0x2274124882f03e2 0x542e6840f0822) (w 0x1b6a0f8cbc51142 0x92639f82b70572 0x7c63fc81f11149 0x9c616983450611)))))) (q (q (q (q (q (w 0x2902311c33b06e5 0x22060f88243047e 0x2a22450c6b51149 0xc2416882db065e) (w 0x1044203836b068a 0x211c20780950126 0x1a9c340822b1152 0x22044508015114a)) (q (w 0x2fc186401583e2 0x1a062f48bf483e3 0x12a200ac015081e 0x88c3a14881822a) (w 0x12bc48b42118422 0x294610c8c0c9483 0x211c16588a10c61 0x228600a8441088e))) (q (q (w 0x18c25d3c1b90d95 0x1ab43504bc5858a 0x111c19c83451152 0x8042894bf5888a) (w 0xae45b64513940a 0x1a9c1a288a896db 0xdec1ba82b50c62 0x303600a8441088e)) (q (w 0x30340db83150f75 0x22943fc8513102a 0x77a289c8991142 0x9c1b983750182) (w 0x237c19f86690642 0x1fe616a835311f6 0x10de42e8787086e 0x2cc453a8a510e85)))) (q (q (q (w 0x22a41b584371512 0x25404986290d4e 0x1f6c289836d002a 0x228445288911436) (w 0x101c20784111132 0x542208447178a 0x10dc41747438a26 0x22443a1867511ae)) (q (w 0x1d0e45088a51132 0x19bc41784371151 0xd1448144378cea 0x13dc45487db0f0f) (w 0x101c3a186850d4e 0x10dc00a840f0822 0x10de45088a51132 0x1a823a1c33b1205))) (q (q (w 0xce41a288a90d4e 0x2a2242ec445088e 0x45409689871662 0x13dc2d784c50942) (w 0x24c2088445080e 0x142444a8443081e 0x240c3ed48919132 0x104420385331122)) (q (w 0x1a9c1b588a9081e 0x6dc1bc82b50c62 0x111c42e88990f76 0xdb404a8441002a) (w 0x22044c348918126 0x19d42da882f112a 0x20be32786450cc6 0x18c435388a91122))))) (q (q (q (q (w 0x1eec0db8379056a 0x110c2208445088e 0x1eee42e8899002a 0x110e2218445105d) (w 0x258413982170519 0x101c48187db0206 0x9ce20780950822 0x334222c217142d)) (q (w 0xde415a8273150e 0x226442e84430126 0x84450b40cd802a 0x1f6c13981031662) (w 0x33434281b10c52 0x101c343836b0886 0x103c04a80930822 0x217444c836d002a))) (q (q (w 0x25635386848127 0x1eec04988a90cde 0x542898437102a 0xdca049c8a51142) (w 0x1acc31882b517ea 0x3362208015088e 0x24a108c6750d09 0x24e45088a5019a)) (q (w 0x211c31782b51245 0x18ac35388a90d6a 0x24c2238441002a 0x87c59d4015914a) (w 0x3365bb8ace8127 0xc32139cc1d05f5 0x774480440783ba 0x10461e38494881f)))) (q (q (q (w 0x10de0038703040d 0x1f6a220c33f06e9 0x110e27b84e109e6 0x1f9c27a84e315d5) (w 0x15545f944479166 0x144e33e88cb100a 0x1eee57385e51009 0x205620b84e1088d)) (q (w 0x5c007841915a5 0x25a417c01514aa 0x541ad4097802a 0x211e00a891486b7) (w 0x252a42ec01511d5 0x5415f4881802a 0xa1e00a8286857f 0x2592448c01511e1))) (q (q (w 0x544bb4895802a 0x2de00a80b69133 0x21f200cc0150031 0x5400b487d802a) (w 0x3e00a800e802f 0x2d12160c0150581 0x5450448a1802a 0x22a600a8ba4914b)) (q (w 0x2eca089c0150225 0x5413048eb802a 0x23c600a8bdc84c3 0x127a00ac0151849) (w 0x1d3428c491596fe 0x252e2798a949247 0xfa24b2c60b0b11 0xa6c5b443e9872a))))))))) (q (q (q (q (q (q (q (q (w 0x2826068813892ef 0x1fca50bc1850279 0x2b9e2ef8a8789ca 0x2d1645684f10fb9) (w 0xf9254dc5d71535 0x643a54b778dc6 0x2e962d18a1e96ff 0x1d825d9c60b171d)) (q (w 0x2f1600b8019001e 0x2f7600b80190719 0x2fce1dd83b70832 0x6a5fac4510a5d) (w 0x303600b800f0032 0x3c00b80190ed1 0x30962588540983b 0x245a089c1130919))) (q (q (w 0x23c40078017071e 0x2f62478c4e70956 0x30ae2798c2789c2 0x111a616cbf30add) (w 0x3032617c47f0886 0x176c2b84c3189e6 0x18442aa85909867 0x29de53b8b8e8c23)) (q (w 0x23c25c7c60b0b15 0x169453b48f189b6 0x1aa434d4a778c16 0xf145db4c358cde) (w 0x17404b4bb78456 0x77e0d381de80bb 0xce42fb85010d41 0x30e605c862c986f)))) (q (q (q (w 0x3c4544c3b8c56 0x5c00c875c9153 0x71c04b4c3d801e 0x310600b87b4987f) (w 0x2bc24afc21b12bd 0xdd2578c0590202 0x2e42304c438672 0x23862d288e08173)) (q (w 0x31161dd82270ae1 0x2cc2623c42f09f5 0x148c3524c498cf6 0xeec4d34c4b8cf2) (w 0x15c0e38148934f 0x13e40074c4d8202 0x3c00c8c40989f 0x77a628c4f31883))) (q (q (w 0x264c02941df8182 0x56c0674c5387ca 0xac44db809698ab 0x29dc47186a10c9e) (w 0x182c2d286ad1766 0x2b4a4dbc4b30a3e 0xef253bc0ff0222 0xe262bc03909f2)) (q (w 0x4043bd4c598772 0x4043b44c5b81f2 0x4043ea4c5d81f2 0xdc2d04c5f81f2) (w 0x31865cc85e1077e 0x275a1cec39d0905 0x3182533c39b14ce 0x9cc17a4c63885e))))) (q (q (q (q (w 0xf2c20e8b2a84e7 0x278c29786650cce 0xf2e28485b51786 0x2cae1c38bc310cd) (w 0x2cd2632c50916b9 0xb645d04b358692 0x6840d686c69743 0x6be0d78bc898cf)) (q (w 0x20da5e4c1010f15 0x6c43f34c69813a 0x17844ea4c6b86ea 0x31b62f38a9693ab) (w 0x440ad8a4f012d 0x176022805c949f 0x22aa637c2b906f5 0x31c640c87df1436))) (q (q (w 0x1be2639c4f917b1 0x13946274c758142 0x31de0df8176989f 0xe2443385090929) (w 0x2a40dd4c79870e 0x175c2728c0c8377 0x9e613c856498f7 0x1a4c5de85f91541)) (q (w 0x30fe0df8c3e98fb 0xc8422081df06e5 0x9c16a833f0cd2 0x31fe1108b3a83bf) (w 0x3206106821d0f1d 0xdcc05382b70df1 0x2fc24c4c8386ea 0x77c46f4c8588da)))) (q (q (q (w 0x20dc3cc886f1136 0x321e224853683bf 0xbca644c0ab0a69 0x16a45f742f38846) (w 0xec42d483f097df 0x31de0ac8c769917 0x252a26bc4d70661 0x11741fc494b89c2)) (q (w 0x323e00783be991b 0x1e4443387f91065 0x16bc6464c919126 0x126c1e38882991b) (w 0xefc2b54c93932a 0x16b41fb4c95945a 0x1f8a64bc0610762 0x3266457881d1436))) (q (q (w 0x3d264dc6e70dd9 0x315264ec02703ba 0x15f434b4c5588f6 0x190c3458580993f) (w 0x20041cd87f49943 0xc2c05f84849947 0x2bec35e8b1f08d2 0xe426a8c46994b)) (q (w 0x2a3a623c07302ee 0x1a5c33289c3087e 0x315a547cb15131a 0x10ec1e54c5780e6) (w 0xf2e2478b2b18ca 0x329e2fb822b0b15 0x2472644c0a71911 0x2a437c4ca985ca)))))) (q (q (q (q (q (w 0x1bbc00081249957 0x2c2c36d86c7194a 0x198c34940019796 0x1b0c37580f2994b) (w 0x32be0c7836a995b 0x3156176812718a9 0x6ee29981bb0a5d 0x32c601f8041061d)) (q (w 0x2e9a51fca3f0d25 0x18045884ba7834e 0x2a5422585b116b6 0x20fc27084f30a5e) (w 0x2114365875b0a12 0x13846184b5b8eee 0x315607c8c549863 0xe84202c4050ba5))) (q (q (w 0x135a2e9c9a1126a 0x268c4ab89970cae 0x2c7c320839c89af 0x2f2c00086db0616) (w 0x28e4185439d9962 0xfda51cc2d10cae 0x1cd24a0c941006e 0x14cc241841d174e)) (q (w 0x199c18482a50a5e 0x263434b86390cca 0x28e2659c3450d2a 0x1a2460c4cb58c96) (w 0xae41bc46898cca 0x174c65bc1b91833 0x1a243498c7d0bf2 0x141449a839b0742)))) (q (q (q (w 0x32ca2e9c5450b2a 0xd146588697087e 0x32ce05587108d13 0xa6414e8b270611) (w 0x32ee2868cb31973 0x1cc11389c7001d 0x5a113c4e509f2 0x2f8e176815b17c6)) (q (w 0x5a54ec5d71539 0x32bc0bb807709ca 0x2cc419a826504ba 0x19d407c82ed02b6) (w 0x31945db8696995f 0x175c3f94bb79292 0x308434284e5197b 0x11f6176847c997f))) (q (q (w 0x582660c1290941 0x37454c4cc38326 0x119423481249533 0x101620f8404998b) (w 0x1052663c4e117e5 0x2e431642238446 0x2a3654684a28173 0x1cb43ad844d0d95)) (q (w 0xa942be844d8c02 0x235424a86970a6a 0x18e433286670612 0x14241a28b150c76) (w 0x155c175891c8e5b 0xcbc66183349993 0x2cfe59f86949987 0x3032665c0d111e9))))) (q (q (q (q (w 0x7e417a4ccd8bae 0x3c41448ccf90ca 0xae436386db1432 0x334659a8373056e) (w 0x2db635e8b6d0db5 0x2f5215ec2bd1801 0x166c5334bd58436 0x6118800094cf)) (q (w 0x13e42d28b950ea1 0x1fbc00088030cbe 0x123c11587f70ed6 0x319464f83ca8003) (w 0x12fc3fe83d70a12 0x8c46308802993f 0x2f2c09286f10dbe 0x1a2428684f91532))) (q (q (w 0x1dac3f88271165e 0x1fbc50d87cb0fee 0x139400047f78fea 0x1fdc4008a6703fa) (w 0x123c50d87cb165e 0x1fbc1a28271193e 0x9c464f84b50fea 0x609887ef068a)) (q (w 0x9c41b9822b11ed 0x23de1a28a0503ee 0x1af20a3c1470b56 0x7e410086ed10de) (w 0x32c45978a05024a 0xbdc0d380f101ba 0x21be1a282d306ea 0x51e2478131028e)))) (q (q (q (w 0x12fc03085af11ed 0x2c2c0924147828e 0x7e464fc6c30de2 0xbdc17a80f101ba) (w 0x123c3bb883f0262 0x213c1008a6699a7 0xb4c669880e99ab 0x30cc05083e899af)) (q (w 0x2a542cc85370aa2 0x139427c8233089e 0x1c36087070d8e 0x3c406e81f703f2) (w 0xbdc17a830d0fa2 0x21141698cd31436 0xd541ab8777107e 0x210c66a83e999ae))) (q (q (w 0x15f44284cd3896a 0x14244a48697176e 0x33561aa81ba976f 0x1a5c5db857d12f1) (w 0x48c66a85091292 0x14245258c65132a 0x334c4bcc4bf1096 0x40a388450eee)) (q (w 0x7fc07a40018262 0x240c50280bf03f2 0x1fec1a282f7165e 0x4424878d10c6) (w 0x14da000c2d30262 0x1b7c0dc83791966 0x1bb43788289045a 0x37457e8b0b024a))))))) (q (q (q (q (q (q (w 0x32c416982f901e2 0x51e1388b2f068a 0x49410487010de1 0xbdc59b80f101ba) (w 0xb4c2ae814703ba 0x51e1388b2f04ea 0xf34363899b1421 0x1af4393822d045e)) (q (w 0x49437686f10dde 0xd146588b0b0e03 0x16410c8c568e4f 0x984657874b176f) (w 0x1a5a62bc7d71056 0x822669c43f087a 0x1c9c003859b0e06 0x7741a28cd31962))) (q (q (w 0x984657875c8413 0x741028c9903be 0x2bc43ae470385e2 0xe6c64c81df04c2) (w 0x3742348487072a 0x4c457d8209017a 0x9c4597827505e2 0x4043a541df83ee)) (q (w 0x20ac62b8261195e 0x77c42b87d70ff2 0x51c6698a050e06 0x40988a1b1962) (w 0x77e25a848f068a 0x51c104c5090d11 0xebc2728c1c8d13 0x8640398039138e)))) (q (q (q (w 0x32441308caf0ed2 0x1c9e03082f118e2 0xf2c46a81b9133d 0x3c4393882b8e5a) (w 0xf5c16989c301a2 0x267e1a28cd31656 0x3244393826118b9 0x1c0c41582f118e2)) (q (w 0x334c344899f11de 0x270c00081311656 0x12fc1eb834505a6 0x154459d41df83be) (w 0x139427c8a950d13 0x299c42747278436 0xbe407787d10e4e 0x12241ca8a569057))) (q (q (w 0x17bc39387d101de 0x295e06e8b0c933f 0x1734039893b0529 0x98465785970f1e) (w 0xc341aa88250466 0x327c383880f130e 0x8143e88a57000e 0x213c1cd89dd03fa)) (q (w 0x210c41581f7133e 0xb4c098848f096a 0x25e43bb883f04ea 0x4c40ef88450eee) (w 0xebc54341df8002 0x89c01c89c7176e 0x1dec02c821900e6 0x1f741308caf18b6))))) (q (q (q (q (w 0xd143fc88311206 0x21243c68863111e 0x1e2a000c00103be 0x884107880918aa) (w 0xc5440841df843e 0xa940988afb073a 0xb744c686930a1a 0x123c187830b0c76)) (q (w 0x28fa113c34519a6 0x1b7c07982a50052 0x49437686f10dce 0x1b7a373ccd3017e) (w 0x331434986f1054a 0x334c37384850c72 0xde415c87f48dcf 0x327a376c1b91796))) (q (q (w 0xb7c24184850052 0x1b9c184864105ba 0x32c457d8b0b0dda 0x4c40b18227068a) (w 0x240c3e64227891e 0xd1411383150ddb 0x25e600084b5044f 0x1a5c4c6857d0611)) (q (w 0xd1428483cb18ca 0xf2c18a88188797 0x25e451fc4bf07ae 0x1a2454b49798002) (w 0x1a2610d84e509f2 0x295e1308caf0f15 0x1a4c0ee82a50739 0x334c3348c1f06a6)))) (q (q (q (w 0x4045db439d868a 0x299c1ce880914ae 0x25e40988689103a 0x4408880d091e) (w 0x32ec29b439d896a 0x1f340d8891f06f2 0x25e413a8001073a 0xc541a28cd31962)) (q (w 0x449c8001147e 0x25e618a8816873b 0x1c02000c001073a 0x20042cd89d701e2) (w 0x2c2c66887f50fee 0x2cbc6588afb1532 0xe761a28cd304e2 0x2cca380c5ad11ed))) (q (q (w 0x2a6464f47f781e2 0x200c11788f78fee 0x1fe43f6867509ae 0x1c0443788010fe2) (w 0x4098839d00c2 0x334c1388cb105a6 0x123c5978115068a 0x3c438188ee873b)) (q (w 0x6e438b837889af 0x1bc411686df0e03 0x2a645858125193e 0x9c45978cb115f6) (w 0x135c116c34519a6 0x4c41ce8147828e 0xa94547439d891e 0x1a5c0dc83c709af)))))) (q (q (q (q (q (w 0x1cb41e588d518ca 0xd146698cb10a12 0x1c0c0a387fc8e07 0x334c1ce8b2b19a2) (w 0xd140988cb104e2 0xadc53e8124828f 0xe761b98b370572 0x32ca381c5a71339)) (q (w 0xa7465947178532 0x21e23fec3790a6e 0x2d44241486f932e 0x261c18581df0c82) (w 0x1dbc09885ad073a 0xd1437687eb1026 0x32b20efc227091e 0xb742428483074a))) (q (q (w 0x1b9c18542278c82 0x77c40e46e78612 0x2cd437382df044e 0x240c406876f0262) (w 0x123c1a287eb196e 0x1bb6101893483bf 0x14dc34987171845 0x1f340d883790ffa)) (q (w 0x204c3b783450d12 0x14da344cb3504ea 0x1b9c0d883790e2e 0xd143808b350612) (w 0x89c0d887fc8e2f 0x1c5c31d82df0d26 0xd1459a8689103a 0x9d4409880d0ede)))) (q (q (q (w 0x2034104881903be 0x8b20a3c131028e 0x77e16982f701e2 0x8b6104838513c5) (w 0x240c37341df83be 0x32c41168b350e02 0xc540a3422d868a 0x1a2666b884a828f)) (q (w 0x20ac42887031085 0x8ac16981dd045e 0x1c9c47b884e8dcf 0xb4c3bb883f0fa2) (w 0xac64f47038fde 0x3bc54c88ef0912 0x1a243f786e70e06 0x1ddc41f81311096))) (q (q (w 0x1a2640781151292 0x48c34b82a50375 0x203c34485091496 0x1ddc42281311292) (w 0x1b9e2ca89f68d13 0x12844d183c510a2 0xf3c231849e8e07 0x79c42886430cbe)) (q (w 0x1b9c11941e7845e 0x1af439487050792 0x299c42181e70d92 0x1ddc41f87f70402) (w 0x79e54c884b05a6 0x16b42a885db0ad9 0xbd44218a9503ee 0xb4c1f484e509f2))))) (q (q (q (q (w 0x210c08a870287d3 0x1a340f38a67061a 0x21140dd85010d1e 0xd541ab82d30eee) (w 0xfa442782011096 0x212c34481310fa2 0x272c1de41e79436 0x16408080730072)) (q (w 0x139454a43bd8432 0x271c1de83af07d3 0x1f4408080730072 0x1c9c3c7821900b2) (w 0x19d453a87d11662 0x1c0e2fc85bc877b 0x1c3438282570466 0x1b0435e830d0e6a))) (q (q (w 0xe842b08c9f0d92 0x18f44cf884f03fa 0x12140fb802b0c72 0x2a644778489156a) (w 0x79c3f783bd01de 0x1ddc41f88450262 0x20941aa833905a6 0x51c0008689069e)) (q (w 0x142452581ba83cf 0x1a241ab835503ce 0x1ddc42280010262 0x153c4ae41bb828e) (w 0x51c0dd893883cf 0x25c15a8c00828f 0x6ee0ce81bf06f2 0x8640398c4d0292)))) (q (q (q (w 0x1dec62d800900b2 0x2fc17b425784c2 0x315412b87fb073a 0x2cbc48181150fba) (w 0x205c16987f91062 0x223c431878d0262 0x95e18a88ab068a 0x2f0c34b857d09ad)) (q (w 0x1cb409181b904e2 0x218c3c68817101e 0x95c2848345111e 0xc5400081471092) (w 0x51e10c8c468003 0x95e62a82610fa9 0x1e8445187f91075 0x3344402439d90ee))) (q (q (w 0xd1443b87a11146 0xe740a38256877b 0x22ea0a3c7e7077a 0xf2e25f83d70796) (w 0x1640808145028d 0xef41e5839d04ae 0xc5441041458fce 0x5164298145028f)) (q (w 0x24e21e5c34506e9 0x5160a287871436 0x311a1dec3bd028d 0x1cc10c8c4d0376) (w 0x95c08a80590202 0x31ac1ce8b2f0f46 0x6ee1de8147068a 0xd1459582091175)))))))) (q (q (q (q (q (q (q (w 0x442981450376 0x26b2000c0011166 0x9ec03541458b36 0x59c0b480eb0842) (w 0x1b6437b86d502ae 0x2ea405582730dbe 0x2e8c139406b8a6e 0x32720ddc6db0d8e)) (q (w 0x2402104ca05017e 0x6e414c81dd004e 0xdcc50280bf0fa6 0x334c59a890306ea) (w 0xbdc1388b2f1386 0x13dc12bc2d3068a 0x16940f342738002 0xe7627b800083cf))) (q (q (w 0xe741dec3150f99 0x2cba139c78704e6 0x21dc3d082710412 0x11fc09882d305ee) (w 0x8240b182568413 0x9cc410800104e6 0x77464f4209862a 0x1fba12bc949101e)) (q (w 0xcc42789c70402 0x138454a848d134e 0x7dc23984af09e6 0x49c437886884e7) (w 0xe7623984af05da 0x15b43c782431645 0xf042ed8551073a 0x95c1a7882504e6)))) (q (q (q (w 0x2e8407582f503ee 0x1ddc41f813105ee 0x1f4424782d30ef2 0x11cc27084f3152a) (w 0x82400084af09ee 0xa3416180788487 0x1e62ef8265138e 0x132412bc6c90dc1)) (q (w 0x190c4078695018e 0x2dca139c2d30a8a 0x214432f83cf0aaa 0x209433485af04e6) (w 0x7f410087ef00f2 0x20fc50281f7040a 0x1fba139c48f0eee 0x242403c82c3920e))) (q (q (w 0x213c139834f104a 0x2a541218b530762 0x11fc24684e109e6 0x12bc27b847305a6) (w 0xb4c4fa82090002 0x1af40d786da80f3 0x48409182a501ea 0x2524407869703ba)) (q (w 0x2c12121c0270a12 0xf1c24d8495060e 0x6bc5ad42738b32 0xd5413984f70fa2) (w 0xbdc17a824306ae 0x2114000847f0262 0x14241698777107e 0x6be10480791096))))) (q (q (q (q (w 0x14ca121c59b1331 0x6bc4214273833a 0x425d8209073b 0x162c2d3839c8783) (w 0x12541e2857d10a2 0x1a5c11586390bee 0x212c28489490b6a 0x5221cec20900f2)) (q (w 0x18424b811504e6 0x2a40dd44219996 0xec4427852f0a66 0x118c27b848d0fa2) (w 0xd540d788430842 0x332c1e0839d06ae 0x43bb883f108a 0x82403c884b0a12))) (q (q (w 0xc54104880b10a6 0x5e407786f88003 0xdd417b8299014e 0x1544619407986e6) (w 0x203c03c8270835f 0xd143ca88970262 0x416988ad109a 0x82618a881a80f3)) (q (w 0x298a03cc00100f2 0xa640d080a701d6 0xdd417b80bf03ba 0x2814407827106e6) (w 0x2812138c2d3068a 0x9c43f0439d83ee 0x4426807909ee 0x446080010412)))) (q (q (q (w 0x13944e58bd88003 0x103a03cc073138e 0xdd44a480a70532 0x7e45b6427186e6) (w 0x98403c87568783 0x20f459883c1100e 0x9c419c83410676 0x281407880dd03ee)) (q (w 0x286c3f482f7166e 0x229c43d87a511ae 0x442a88c305a6 0x103e27b88b480f3) (w 0x230a03cc00100f2 0x2c0436044219206 0x1ac5d484c90996 0xdec0758a050a66))) (q (q (w 0x6c416982f71742 0x1e9419d83410686 0x10843f488a710f6 0x215446180790fd2) (w 0x41c49840798002 0x1e418a8822820f 0x600088cf0002 0x9c40780bf04e1)) (q (w 0x2cdc1248b6e80f3 0x218c4e987b28493 0x1a52138c389070a 0x77a1c4c6670a0a) (w 0x22120efca1901d2 0x77c3de8421868a 0x845b441df8002 0x28cc45644bf8146)))))) (q (q (q (q (q (w 0x77e00081df0f82 0x135e35e86cf00a9 0x3102344c4210f8d 0x1a1427286d58bae) (w 0xe8424446e189f2 0x1c3652a84fc8e0b 0x1c5e2ef82650519 0x54a386cc210e19)) (q (w 0x2e62393c46708d2 0x19d465f472d98c6 0x219423886428f4b 0x1ff65c5813c8ff3) (w 0x239a1f4c4f907d1 0x1b4c39d482b83fa 0x2b541ef845100aa 0x122429b813f014a))) (q (q (w 0x212451987b08da7 0x77e0ef88698002 0x1602437c5f70c5d 0x1cec5fa48798546) (w 0x8b2473c6cb1542 0x23de3d6830105a2 0x1ea2480c7ad043e 0x2b0c0d881db15b6)) (q (w 0x2ef456a83a30a6e 0x1ee45cc87c518fa 0xe5459a87630f66 0x121431c86950912) (w 0x89c11643a381a2 0x8743da8903017a 0x240447b87c3041a 0x1f043b187b30f5a)))) (q (q (q (w 0xc22113c3450002 0x1edc3e2858f0456 0x1efc53385d30bee 0x11943e186950d26) (w 0x12141d186410c72 0x1d8c3d987b90e02 0x1f04113834501a2 0x89e00081df0f5a)) (q (w 0x89a1d1c5d7141d 0x8c36945d38842 0x1c42480c489027e 0x2acc126490995b2) (w 0x88a4cbc0d112bb 0x13941808c0d17c6 0x19d413084f915fe 0x88e17287e10f2e))) (q (q (w 0x13141f683ef0499 0x192c32b8a390952 0x4fc4cd8ace87db 0xad41f6830101a2) (w 0xfb6280879506f2 0xb7434982a514c5 0x4cc185830f0c76 0xc221f7c0e701ae)) (q (w 0x1e5e56782a513fe 0xfbc50386930d2a 0xd141e581b30346 0x89e2e982270f2a) (w 0x1a4c28a82a513e1 0x46c58a83091336 0x244c3208467068a 0x1e5444b8485140e))))) (q (q (q (q (w 0x6a40718139027e 0x14560d483ca87df 0x10d453682af1111 0x42c3ea42918522) (w 0x411386888ba7 0x17962f286348d13 0x1a1c1b6847f0d11 0x222601983be8d13)) (q (w 0x8b22e9c5d30fcd 0x77c06884850c82 0x23dc1b6868708fe 0xdb423f81df0002) (w 0x221434481f70d0e 0x2ae4349422d868a 0x6cc36d4689983e 0x267614e871091ef))) (q (q (w 0xfb401381b3159d 0x77415288b7086e 0x27f408a81170456 0x307c57686930d2a) (w 0x20d433482db130e 0x230411383ef0446 0x1e543ff8217068a 0x206c00087c110d6)) (q (w 0x1a1c1b6847f03be 0x2aa41ba4223845a 0x2c543cb869287db 0xf2c0d181b3140e) (w 0x1e54172830101a2 0x206c460822703ee 0x1f041a2847f03be 0x8b41b686870002)))) (q (q (q (w 0xb6c55b862287df 0x230411383ef106a 0xdb423f8223068a 0x2cea111c22d0d0e) (w 0x1194208422790ba 0xe1c1c5857e845b 0x10de05183e687df 0x1f523cbc1ad1831)) (q (w 0x17344d048b7841a 0x268e07c8bc8933f 0x16ac2f0885d0ad5 0x27d610f822693e3) (w 0x194101804f0059 0x1960bc8078805b 0x27de5f1867d002d 0x21924ffc4df09de))) (q (q (w 0xe2c2b148658056 0x794119438b870a 0x3f42e94a0f863e 0x68c57a45d38fce) (w 0x28fe02b80ba9473 0x2a2a52bc4dd0fb5 0x3102531c98309da 0x1a1461085d709ba)) (q (w 0x137461e4a6d8cea 0x29f63428c210bae 0x13b433886730fb5 0x5c0078b7e951f) (w 0x23de0d188f69567 0x31d255bc5e90421 0x1945024ab9807a 0x196597837511ea))))))) (q (q (q (q (q (q (w 0x2b0e0d480e30271 0xbda56ccb1f0615 0x17845fc4adb85b2 0x205623f881495e3) (w 0x18423ddc55d0f75 0x197462546118cb6 0x2bfe2748c3095eb 0x3232081c1031345)) (q (w 0x12ec5a9405f80be 0x1e9627b87a49347 0x10124dbc65d136d 0x1acc53644058872) (w 0x29f63598a7c94db 0x1132580c4391955 0xe7c016444d887e 0x239e57e88e6805b))) (q (q (w 0x2282035c29b00d5 0x3c41444b058d6a 0xb606f802c8513 0xc2a1e0c1ff0781) (w 0x5fe0c1817f131a 0xb6c3348a0f183d 0x2b0431d830a8307 0x1741f94a0f82f2)) (q (w 0x3c00c8ad280bb 0x2c3659389fc95a7 0x7ce2e481f30ab5 0x156e41386691575) (w 0x60c30087090eb5 0x263c34982a50b76 0x190a0c1c2db183e 0x1042c14709998a)))) (q (q (q (w 0x87445b40438086 0x44407f87b4843b 0x13d427189f6904f 0xde01b838c916f) (w 0x16b44a881071635 0x329c18741078762 0x27f255dc11f161a 0x2cfc4c34b0d96f2)) (q (w 0x17ac31a4b278cd2 0x2c3608f8b0c9657 0x15aa597c67f17e5 0x1cdc2294b3f8bc6) (w 0x19f443a4b518db2 0x2436172890c90eb 0x24745a9c2ed071d 0x2d6e16d89fc923b))) (q (q (w 0x29da48eccc91239 0x2c6c323864d0aa6 0xec42d6821f0ade 0x28c15b890e9637) (w 0x8c41178a0296db 0x1ef25b7c3090616 0x1a1c1b680010446 0x4400487b496e7)) (q (w 0xaec38a81bc96f3 0x165c13e8be4837b 0x1c561cd89e28577 0x2b525bfc5d714ad) (w 0xf8c6298b5101da 0xadc63386e30da2 0x6b41cd859b0576 0x3bc17d42bb8342))))) (q (q (q (q (w 0xdcc13b82788dc7 0x60c4c785450b2a 0x1ebc3d5866905b6 0x2dcc3e38a6d14c6) (w 0x32c4032814684f3 0x1c42531c87719a6 0xdd40d681a11972 0x6b66698cb106e6)) (q (w 0x1a4c560829d0379 0x298c13c41bd814e 0x1c5415d4a6d868a 0x137447442bb86ea) (w 0xaea38ac373056a 0xaee1b98cb119a6 0x20420c1c6690305 0x1c52474c3151436))) (q (q (w 0x16bc22d84bd0d66 0x2dcc29682bb11d2 0x6b4536834504f2 0x283c64141ad868a) (w 0x14b46588cd306ea 0x9e60d6834516e6 0x283c31d8a230df1 0xdcc1ba80a7037a)) (q (w 0x14b413c8cb119a6 0x6b60d6834516e6 0x1c220dec67514f9 0x261c60f86930af6) (w 0xadc0d08c670dde 0xb6c334837306ea 0x1e640de88370306 0x2dcc1a288c71136)))) (q (q (q (w 0x19c461e4183835a 0x231c4c184ed09ba 0x6b45b981831002 0x1f8c27888c68307) (w 0x60e5b981ad0306 0x223c18a8065102d 0x1ef41a288630f1a 0x7fc17d41a18306)) (q (w 0x13c43d441ad81e2 0x1eb40fb86e316e6 0x6845b989f5044e 0xd1453141bd8f8e) (w 0x16a44504227837a 0x178444089f084f3 0x89c0d08b730d66 0xaee5578c94844f))) (q (q (w 0xa4a218c4311111 0x2fdc3ea826500e6 0x2baa149c26115d6 0x2b144ce457b89be) (w 0x83610683008dc7 0x1a5237cc2170601 0x2dfa371c6930dc6 0x19d43428c2109e2)) (q (w 0x2b3c34a47098d66 0x14543844715940e 0x28e463747998446 0x13c45474837955a) (w 0x19a448448819306 0x334c44087ed0ed6 0xb84129898e9103 0x2bec0738ad89113)))))) (q (q (q (q (q (w 0x334c47b87150266 0x68c2968881056e 0xdcc1118375014e 0x32c43cc8515068a) (w 0x21944df4799868a 0xdec0518a0c90cb 0xac4328b691472 0x26fc548899105ae)) (q (w 0x1e84410887701d2 0xa4a432c7991146 0x15ec4ff84170bb2 0xa4e3f382171396) (w 0x23dc073813315b1 0xa4c40282b70e2a 0x29c45182230a5a 0x21dc3d081a306e6))) (q (q (w 0x1e641a283750352 0xadc50386e28527 0x1e84410886501d2 0xdd405381a30526) (w 0x1e64451834506e6 0xb8454983208527 0x35c07386c10de6 0xa7438a8a3911ee)) (q (w 0x21dc33486930d2a 0x88c29687a11076 0x29c14987991146 0xdd40d181a906e6) (w 0x9403440d7868a 0x249a012c2850506 0x2b42034c8670f22 0xa4e44b8283836e)))) (q (q (q (w 0x224a170c6071051 0x1a22bdc43b16ba 0x5ec56e40699126 0x15ee21e857a8bb3) (w 0x2caa371c60b0d49 0x20ea164c4590592 0x307238ac66f0cf6 0x308434285d709ba)) (q (w 0x1c5435689711176 0x148c3038c0c8f23 0x1a9c34f869d1842 0x12923ccc65d1182) (w 0xeb426283d31392 0x16842b685730ca6 0x4c410f85ab15e2 0x1a9c61048298816))) (q (q (w 0x20a632e8829118e 0x182c2a9823b12b9 0x2bd457b82b50c1e 0x291419c8aeb06f6) (w 0x1a9c475423b8b56 0x8ee172821f0476 0x181c417801509f9 0x1a7c34e882f8a46)) (q (w 0x20a411d88c70d4e 0x6dc172865d08fe 0x256211dc3390f32 0x146429a845107c2) (w 0x1c443a487370b9e 0x28c36f86d9124e 0x35c1bd813f156a 0x8ec1f0c705036e))))) (q (q (q (q (w 0xd0c1a083390f32 0xad451d8a968477 0xdec29186070b56 0x1a7c34e8ae9103a) (w 0x206c35383e1036e 0x197419c823b1042 0x8ee56583430682 0x1a9c34f85010a65)) (q (w 0x8ec41a883b036e 0xce43c887150cba 0x29542eb8c1c8477 0x1a9c1728c210d0a) (w 0x1c5445d88191066 0x1e540db8ad687c3 0x312410e83008f33 0x219617287e71053))) (q (q (w 0x1a7c34e8c21105d 0x11fc17288650d4e 0x2a5a417c65d0672 0x1a74291860709f2) (w 0x20843e686a70d3e 0x8ec06880e3105e 0x1e4438a87990526 0xa4e19c83e10cba)) (q (w 0x38c3038b910f9d 0x1dcc353823b0d3a 0x1c54149883b105a 0x8ee19c83e10cba) (w 0xa4e3f384ef1181 0x8ea1f0c01715a5 0x1c54541423b8676 0x13bc00c47738676)))) (q (q (q (w 0x87418085d31646 0x31245ff832f0efe 0xb9438a833902c6 0x1dcc32d833b1076) (w 0x174c56187e68ba7 0x20a22e9c11f0d5a 0x2b0c4ef87e701a2 0xb9408f83391182)) (q (w 0x20842e9833b1076 0x10641f045d38476 0x35c46b8a8287c3 0x1c2656187088e2b) (w 0x29fc5448501181d 0xcec19c84ed0e12 0x1a823b9c4dd023e 0x56400a8529145e))) (q (q (w 0x1a145dc832f14e6 0x175c5c8479989ca 0x1e6634285e90f32 0x11fc3868aa70f9d) (w 0x1e6406b88d708ca 0x1dcc38a864b0676 0x35c46b848f0672 0x16fc1f0470d8d4e)) (q (w 0x1a7a38acc210d0a 0xce44ca85010d4e 0x174c08f80d711ae 0x2b0c3e647738476) (w 0x28c487479989e2 0x29344ef813d01ce 0x1e6440d81b706f6 0x47c3b9865b103e)))))))))) (q (q (w 0x1c3440983410686 0x159211dc23b0ba6 0x28cc11d45d38406 0x10ec21e8b5c8477) (w 0x10bc2f689628e1b 0x1e6651988228ee7 0x20a60d480e302cd 0x2cc40b78bbb0601)) (w 0xb940a588290fd2 0xce419d883d1772 0x8ec06b88cf11ae 0x52e11d80d70f32)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(3,14942159955973048942596),(7,128657491853445),(10,139103925723293),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(18,663568504858214719061443706896),(22,3726571090403085459461),(23,1026937276964839561),(27,887299847174111366),(33,57181517660167),(41,1188963496839159812),(42,1188989885118226436),(46,534852968530387177594783252633),(47,118760746303633),(50,38386272762113288682512390),(52,529870376669163829950157144080),(53,8861357316031598707884656656876444675198781898758),(60,1582191376817348166978159587270662),(66,14942214005766452543494),(73,139103590695093),(74,140204713132268),(75,95668115996806),(78,837725059920863261),(91,105015240040582),(92,633897239908289932248034672840),(101,46730989215763),(102,534939833462704065657460210724229060100102),(107,69824693149721),(122,1703885825068828578298268649308164),(129,729669461565677620),(131,69218973125754595333841030),(134,7969952822025367298181),(137,38884340976856865366318887820170854552),(146,10256777031044749778962),(150,86871620378770),(151,117658348617879),(155,3557007385),(162,486444289992597549),(163,16912687156),(165,46733606772761),(166,106179065807074096857257137317860341841926),(191,69823149367323),(193,8412670130557251231768),(208,1026937271796375576),(214,46732801318917),(215,1139539913710534820),(221,2048716508564178817836828718137350),(222,7822104104220903350296),(239,9371954912322101698613),(241,65965048916467174889462363924520427524),(243,139103724937397),(245,864796143493824639),(246,128654404575399),(247,9224480046622017118371),(248,27490341003283),(249,126459139874987),(260,123155570753588),(262,99517749026964),(264,140754468831419),(265,1058471818326024355),(270,138550613155986),(273,123153825833025),(275,954832945695694872),(278,463922444504834121),(281,1324114368627269666),(282,8560081979953923776648),(289,499958389288804420),(292,2150175605558407404426254113677318),(299,1825629815405912092242252031639556),(300,2150098839976533167854894152990724),(301,737829794609565677363315097612),(304,102815948365981),(312,116558433640501),(313,10805321822),(316,140754468774089),(321,53331616079897),(323,97318390186118),(324,14499523677043374071814),(328,77379960372494083319791789),(329,138552223203356),(331,7084364974254185283648),(349,5192881236359517492391724896026800),(350,842269349196890252),(351,106114751643782),(352,11879563398),(353,7084324398970008150066),(356,1153049061714403473),(368,9408915961610353721372),(369,549493036313698323),(377,269896318663066720822047588356),(406,104466155389082),(409,9445881511203122495678),(422,14610172621787475607558),(425,69825498406943),(429,869299743993495686),(449,89070240825411),(452,69825498669118),(453,59380608049219),(454,887298196832829572),(455,109412279795844),(456,950348591616016516),(457,1022406185653944452),(462,1351733),(465,9335110974766774091947),(467,11953868503918762827780),(468,11953940561512800755716),(478,85772175048732),(479,954875284611965060),(480,132042519677083008819631920249563324235782),(481,1026937276964839556),(484,179226167279687),(485,8523358240),(486,179227241136199),(488,14362935495),(489,15436677319),(490,15436792007),(496,9224480051020600803506),(500,1139539361471373376),(502,1008892082800541721),(503,60480119693379),(514,4021867639112643133484),(515,27490274009110),(516,923326993851793540),(519,1144053404110143572),(520,463922444504809545),(521,986377388634980484),(522,1058434982672908420),(524,128657491853447),(528,69825498456089),(533,1153052362061488304),(536,116561655931021),(539,3837283095438648811537),(544,69823350923296),(545,139103926132764),(546,102816485318804),(547,138554169262108),(550,18445188629502782599727253331441336326),(552,1513254010118275088),(553,1513262256791060496),(560,1008921229187940496),(568,14647120165776485146642),(574,9224480046622621261971),(576,3837377677628765667349),(592,999917878962077846),(595,5192881226988386567067845855559722),(607,106179065685387067177924971431675125899270),(619,178283314187578071569095770116),(647,2576128491667288936085706539925510),(649,1135036311263821868),(650,69823350677529),(651,12913288357932669026334),(652,12913288357382577635358),(659,1144037465621479638),(660,1008928926708973726),(661,1144037465621479582),(685,12483289155),(687,102264849563706),(701,14361993295),(709,1071984270166769830),(711,1071983719337238694),(715,486445391383535689),(720,129757876101284),(730,572024229395619902),(731,549500184615862322),(745,3984965149814423920645),(748,34636696854548),(754,9445777926760881848493),(766,572024230066503727),(768,1648378493627318318),(769,1648386740300103726),(776,1148547113099509926),(777,1144045712696983726),(778,9445881521098123182152),(785,4362559536),(821,481919248948936746),(832,15906586797),(836,609136625549358389139276808251),(848,1153061708313116862),(849,463918595274424345),(860,247607956756579826726766428164),(861,14352044320389790793794),(862,14499438098204019703812),(863,1825580282690812405835944039596036),(864,14647012050793696116740),(865,14794586003383372529668),(866,14794766178158820032578),(867,14610172612439680614406),(868,15089733908562725355524),(869,15089787958356128956422),(872,3252489),(873,3579051173861843435524),(874,9335119974269178806296),(875,3219725),(876,14351918195407746891782),(877,14462598659850004201478),(878,14757800630218742456338),(879,14794640053176776130566),(880,9445872513894505971736),(881,9408965512754148131006),(883,60480052568134),(884,3252501),(886,463926291520135173),(887,3252503),(889,3219739),(892,99517749108884),(894,486445941139087396),(895,3252517),(896,53330676531217),(897,38387896264766051968630826),(898,55531042086932),(900,76472859967678328523137046),(901,3219755),(902,5839167567),(903,2251510887994791519974630409420804),(904,23575861470594266571079686),(906,77380587633872727027957938),(907,9335110950025614958756),(909,2555776748051376657561661292544006),(910,89070240825351),(912,3252549),(914,3252551),(915,10404346509172259651611),(917,1153051260939215024),(918,1139537714687410376),(919,14610298737421724516418),(920,141304223744096),(921,3187039),(922,15053020595190753755202),(926,3187055),(927,14499618272979467206722),(928,89070240825423),(929,53330676506653),(933,900808995714924616),(935,69827176546363),(936,1053962173263740972),(939,1144003375592931454),(942,1026909785281298532),(943,729668911339962396),(944,1035916984536039526),(948,963859390498111574),(953,1139538264577581261),(954,4460688068078809726915169061851819083729092626),(957,954852191243370580),(959,15436439719),(963,69825498456093),(965,810737003167514676),(967,864780198695960640),(968,1148541612788990010),(971,292768063659679761),(978,1153060605378404436),(986,729666712316706840),(989,15906676780),(1002,138549337931908),(1005,1053962173263609884),(1017,1053962173800874068),(1019,454910295165779973),(1020,540388671385284996306840201641253796888580),(1022,3579091706258489786385),(1031,4161183766),(1034,14698586140),(1043,7859128216003466666008),(1045,1182076984553898236176748768062234628299210756),(1051,8032148663392491817439855347179526),(1056,1130522268021588116),(1059,1013405584475758726),(1068,47832916992025),(1070,139103590703329),(1071,135802438246554),(1072,1148524020402372778),(1076,9371954912322101182517),(1078,7416383839136856023180),(1079,1062977069368344687),(1080,986391134744920196),(1082,9076856556085707235506),(1084,4058752127208773902383),(1086,8043699254927503499411),(1090,53330676531225),(1092,571991241496305699),(1096,1148541612990931078),(1098,1148524020670529670),(1100,1148522920890466438),(1102,1139541013557887076),(1104,140754468798693),(1106,75566940577960761782386868),(1108,77077655090088882574966870),(1115,959369536578232467),(1128,53332421566496),(1129,51682885484566),(1130,53332152950815),(1131,139105066270805),(1132,47834259308569),(1133,52594619603403980974112900),(1134,69825498669088),(1135,3959857172),(1136,1153052362330136749),(1137,1153052362061652113),(1138,2150158270771006118228631549427716),(1139,21103644608686866427977736255699025926),(1141,140754468774052),(1142,105565935583377),(1143,3557064724),(1144,9076852050287862145237),(1145,16980598910),(1146,434196),(1147,118477608307068424572575750),(1148,77077212341178725563400278),(1149,3959857188),(1150,1153027620231028896),(1151,905320293131681831),(1152,436895895246807060),(1153,53330676531229),(1154,6644285478),(1155,55528894382125),(1157,495453140527923222),(1158,959369537115160733),(1159,23576710020813959689478148),(1160,75318694191126),(1161,5839167508),(1162,609131789255712101704511185042),(1163,9076798002144061595846),(1164,69825498636320),(1165,1108016365720871078),(1166,626472017339722409824876978308),(1167,53332622712861),(1168,9076770979996407218326),(1169,15053110669932885622814),(1170,140754603188460),(1171,2150158270771006118235229424582662),(1172,69827176415291),(1173,1153052362061512897),(1174,1153052362330144961),(1175,837758600931737658),(1176,567045152502920110435027959940),(1177,954858789118541908),(1178,56631627382820),(1179,98966314680372),(1180,10268180532),(1181,11878793260),(1182,8707908161613006905520),(1183,68010047216041584393093256),(1184,574473094970082794893888233608),(1185,140754468946093),(1186,3837377677628564643910),(1187,16845856894),(1188,4161183782),(1189,1139539362880946240),(1190,574469467638996418572978274436),(1191,1139515171880190106),(1192,8560320698775009566884),(1193,8412580045369423429668),(1194,6778429485),(1195,8523368657784919367830),(1197,1153060608398721197),(1199,1139538264443338925),(1200,99517413482644),(1202,9408947490659057287334),(1203,53330676416541),(1204,68010047053911997807755400),(1205,842270997188452415),(1206,1148541615004516551),(1207,35736275525641),(1209,9408979025751650787518),(1210,29139474128901),(1211,106179065888221067641339624942728562917380),(1212,116558500888628),(1213,3286111874179291240596150509764612),(1214,8523395679382683590806),(1215,140204713017537),(1216,8707908163813708046537),(1218,8301940138067320078360),(1219,8523309078),(1220,1153061707910348975),(1221,1157564206682996820),(1222,69825297104947),(1223,571991241496346666),(1224,46733808017428),(1225,468414498119122961),(1226,51682885672982),(1227,70124191539250145991589913),(1228,499958389490360388),(1229,35738288791561),(1231,130299040931876),(1232,59380540940324),(1233,959382182840967301),(1234,8560248627436069265541),(1235,8449581680390569140357),(1236,1062978720045375689),(1237,129208187396292),(1238,486445941139087405),(1239,9076811514592278274246),(1240,1108014716520554694),(1241,9445872507302671352016),(1242,1148557008972873936),(1243,9408879932815281692806),(1244,1044961022799683717),(1245,1040457422299799716),(1246,86871888846994),(1247,46732801245209),(1248,255045572327589054522597621764),(1249,409607),(1250,9371761210252748922942),(1251,9335110950025413558412),(1254,1153051262549885121),(1255,382835108740366361),(1256,13221142548),(1257,382851052867067929),(1258,1139536614974365860),(1259,55531042054164),(1260,122602056712224),(1261,3837377677627759034388),(1262,454910296507981853),(1264,3800295016303744548899),(1265,5839167556),(1266,35738288889881),(1267,53330676506649),(1268,1031423832416952468),(1269,35738087735334),(1270,4362559520),(1271,4362559526),(1272,139103590686916),(1273,55529297059885),(1275,8043699253277296402579),(1276,53331682893849),(1277,463926292795432998),(1278,47832916967449),(1280,46732801245204),(1281,193138595101796555179694358532),(1282,434212),(1283,8255086612),(1284,81915763957782),(1285,454910296507981844),(1287,69823149383711),(1288,3837359656632313847816),(1289,29140413816857),(1290,3557081110),(1291,283744370790965256),(1292,5704687636),(1293,5704687645),(1294,9408965504506401276067),(1295,1148545463832297670),(1296,713079154663467799570886598672),(1298,12819161138),(1299,14351864145614343290884),(1300,53332421566534),(1301,127006143783075),(1302,1062977070778040453),(1303,131403183644834),(1304,609131789255712046171119886356),(1305,5704687641),(1306,837765198806908986),(1307,140203236565190),(1310,47834460635158),(1311,62870636594534725597626501),(1312,9076798001594171441305),(1313,1062978720246833316),(1314,129208187396260),(1315,15772459172),(1316,468430992672432175),(1317,47834460495901),(1318,463918596079820825),(1319,463042169349179571497212215443),(1320,1062946280693801093),(1321,1108005919353659590),(1323,9335106467318587424796),(1324,9076798002144061104275),(1325,8560262142083443769353),(1326,9445881512850846253229),(1327,127558718357677),(1328,1071983720276877478),(1330,7969885235041178214486),(1331,55531042054180),(1332,9445881513952169935035),(1333,1044961020786090148),(1335,1148547113166889158),(1336,71032730632416633300484259),(1338,1126004372998037667),(1339,619044376439724661944037318790),(1340,9408965512754617630815),(1341,99517815881786),(1343,51682885672985),(1344,8781695141208057897161),(1346,2251600032976984778332598683672619),(1347,9335106460171761852500),(1348,1053962173263855674),(1349,1139548708125474840),(1350,74357129233564152391262267),(1352,46732801359897),(1354,1053962173263904832),(1355,1053962173263806516),(1356,5704687635),(1357,1139541012483932224),(1358,139104127500332),(1359,32439150026777),(1360,2576128492272046993798200480104454),(1361,463926291855884326),(1362,2576128492272047016320048250077190),(1363,46734747344921),(1364,1008892082800304153),(1365,9335119980317432512564),(1368,47834460299289),(1369,1053962173263970376),(1370,6107602964),(1371,140754468429997),(1372,237708063293524588113074257929),(1373,70126220825193096992505881),(1374,8523825231),(1375,1926992330709070757955680631570436),(1376,69827175915551),(1379,141304223744064),(1380,141304223498319),(1382,10883876259756947587076),(1384,6510207008),(1385,619044377214654560520776073350),(1387,2147688455),(1388,14499438113597450928132),(1389,3556933651),(1391,14462819353826145992710),(1392,53330676416537),(1393,1139548708125704244),(1394,1139541008322428956),(1395,76473302802191516427329620),(1396,1139541009933041716),(1397,138554170360012),(1398,3959676953),(1399,35738288906265),(1400,15906676954),(1401,8707894651364618567812),(1404,564532698138107373520033136656),(1405,696387),(1406,794703),(1407,139103926132832),(1408,237708969987889299084955287558),(1409,1153061708850094302),(1410,139103792046273),(1411,486447590608248900),(1412,549493036313624595),(1413,6509813783),(1414,47833453936665),(1415,486445941139349572),(1416,572024230268117079),(1417,5192928283521803164900276073914438),(1418,69827176415297),(1419,1022435876964696212),(1420,77078097811945552831226054),(1421,69218973125754596474896518),(1422,959369537115160729),(1423,1769950940862922756),(1424,8032096675049588280127517135863814),(1426,262469585527588075253608267780),(1427,534855084482621869633850294331),(1428,1130522268021514388),(1430,38387305919409498479984711),(1431,9261319493223376789691),(1432,1126004372997906579),(1433,454892702778163205),(1434,69825498456095),(1435,6510092319),(1436,7859258841836089974932),(1437,139103590695076),(1438,140203236540614),(1439,1044961022799618244),(1440,8671001134076987064454),(1441,1062977070777868452),(1442,1139527260400418844),(1443,436896994557108244),(1444,69825498636368),(1445,140754468831467),(1446,140754468831443),(1447,4058752127208774099017),(1448,237708971168674583382570696710),(1449,896319142197739652),(1450,9224480051571229081778),(1451,4058752127208035762198),(1452,999917878962077719),(1453,47832917041177),(1454,51682885673030),(1455,1582216129874555527191914881269764),(1456,125358554259588),(1457,499958389087551538),(1458,53332622417945),(1459,21103644591356310488466182758950109190),(1460,12961311729172318836749695477174288388),(1461,2150175607069896720337866078683142),(1462,193140409191569816914415919108),(1463,255039224581520290294152691716),(1464,1112507869512106132),(1466,982944339723124794798035222532),(1467,2109623164542386594285947847835656),(1468,89070643503128),(1469,16845996219),(1470,463918595274227737),(1472,14462814860124271362078),(1473,463922444504735766),(1474,32644834507279763174400009),(1475,8560226109437932765329),(1476,1153052360450842800),(1477,53332622319625),(1478,1153061709118496927),(1479,1148545463832068262),(1481,15504023725),(1482,1108014716520554662),(1483,129208120172745),(1484,139103724937412),(1485,91882088771732427979923472),(1486,982954919004746136508650536964),(1487,468429891147571236),(1488,3557007379),(1490,1148544913740734662),(1491,123616244075262640916799494),(1492,14610258190179724689414),(1493,2150185509078721673959301611405318),(1494,7933059333877612617876),(1495,1139541563179401409),(1496,74357719596934553291792550),(1497,1148555359436939479),(1498,970583378695953346030236467206),(1500,1139515171880214682),(1502,572024229798092847),(1503,982944340424173133789904551940),(1504,5903665253400882323589),(1506,1053968771273293926),(1507,3837359656632179630088),(1509,53331213426705),(1510,1108016365787996323),(1511,454910296507785241),(1512,1153060609606901989),(1513,74357535088955371766227094),(1514,1112518865903722669),(1515,486445391383437348),(1517,3837377684774920298501),(1518,8634058123378244501636),(1519,1153060609606901933),(1520,8449581680390569533588),(1522,463926292661215268),(1523,9224435015574619676847),(1524,1112518866104737967),(1525,130857454854279),(1526,140204578537530),(1527,8707894644217054699668),(1528,71335183677956398759051412),(1529,1053968221517553861),(1533,140754468946155),(1534,144128933380644872),(1535,986392784549593245),(1537,1153052362329686181),(1538,1058471821681655972),(1539,9445881518899435651262),(1540,13540261456164526620678),(1541,69827176415279),(1544,140750441922720),(1545,55528894341140),(1546,486444290798067732),(1547,9445881513402414268592),(1549,46734747541529),(1550,1053962173935091798),(1551,8523309094),(1552,140754468946125),(1554,77379554490086765215948960),(1555,9372085528807333265534),(1556,486445391383273517),(1557,1144053409278238846),(1558,70730720768154582065520804),(1559,15705219100),(1562,9408979023553500029150),(1563,1153061699789250623),(1564,9445804952208547651729),(1565,1153052362330144913),(1566,1053967671761666148),(1567,783714856385847430),(1568,1053962173263577112),(1569,12818325536),(1570,8707894651364685750405),(1572,1148522371134759059),(1575,139103925674117),(1576,9335106463470900674584),(1577,79792941346134117385961476),(1578,968376734759198867),(1580,69218567076679453313663109),(1583,1134996177076560021),(1584,9335092958719265833160),(1586,572010484829167686),(1588,1026922973514604573),(1590,9335119983066211582004),(1593,9372085528807668424830),(1595,6899798442230055862412),(1596,117656267792451),(1597,9335119977567713730656),(1599,139103590695045),(1600,864790645331607616),(1602,47833453600787),(1603,14026547232),(1604,53332622581777),(1605,8449581680390435315910),(1607,8634058127776761315525),(1609,7822320263809481760790),(1610,71335183677961896250147016),(1611,8449581680389965529241),(1613,2285845),(1616,314468205850267247214774861862),(1617,8412616112100734443564),(1618,137997233012798),(1620,9335160511064274591925),(1624,507911),(1626,999917878961922110),(1630,9335119974269716103252),(1632,8191327264457341788313),(1633,75565907348601459046580370),(1634,10256772556582583205911),(1635,1139539363954860229),(1636,9335160513813053661347),(1637,1220661),(1638,9335119977568653639776),(1639,119988322805685196861521924),(1641,8523472958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd40db87911181 0x181c454416f8296 0x147c34d84df09de 0xd9c45d88c10cba) (w 0x1f9c0a58375036e 0x1e460a588848477 0xdd40db86ad1181 0x5be0b7814b0476)) (q (w 0x197428f82e10d35 0x20cc3c888350d5a 0x13bc41a416f82de 0x19ec5f688850f9e) (w 0x12120b7c14b02de 0x1bcc50383210e4e 0xdcc099829911ee 0xc2c1848aed06ea))) (q (q (w 0x1e8445182db0296 0x33447b416f82de 0xa640d181b3036e 0xc3c1ba837305ba) (w 0x47c0a5899513fa 0x5bc3d088a310ee 0x178c2d4862a819b 0x68e0c3851682df)) (q (w 0x282a11dc14b06e9 0x147c61242e181d2 0x7a2393c6ad08b6 0x7a64e085810b76) (w 0x27f438482db0f9d 0x1c26278814b023e 0x147c58184ed14ad 0x13c438487df0cba)))) (q (q (q (w 0xda2384c0cd0d52 0x175c44e418f831e 0x52c4428ccc8f33 0x35c46b8c210d0a) (w 0x1c2406686a709ca 0x3360a5870907da 0x33606681a90475 0x123c1b384dd1151)) (q (w 0x197428f8b0312e6 0x11e41f0414b89da 0x65c1e984a90cae 0x52c0c783690e4e) (w 0xacc5818bb309da 0x25cc28f865d186a 0x63e2d789b48297 0x1fa21f6c45d0e55))) (q (q (w 0x8ec46181a909e2 0x35c06688cf0f22 0x35e26c8176819b 0x106211dc6a71285) (w 0x1b4a384c4ef09be 0x8402a47918fee 0x20be30385ca9053 0x2c62419c2051739)) (q (w 0x8045eb48658956 0x22a65f98b3e9103 0x1a12474c5dd1485 0x22ca484c4f915ce) (w 0x2c0c4784959819a 0x27f2478c51f0cba 0xc624aec2db0676 0x2bba4b1c36d0262))))) (q (q (q (q (w 0x302430149718686 0x5ec50b4973887e 0xf1c2cc85829307 0x272633b8b54933b) (w 0x272e3b085950eb9 0x14fe352853f0d39 0x17924efc3150f8d 0x19f466145e58b56)) (q (w 0x169432d896493eb 0xc7c150869292cb 0x19bc0ef42a186a2 0x154c59d41df91e6) (w 0x13846284351842a 0x282e32a809293ff 0x1ef2506c17b1571 0x166c37e41bd837a))) (q (q (w 0x13dc3c387a8942f 0x1f040de87c71447 0x28ee27b87a89473 0x1962521c5090935) (w 0x11743194a558cfa 0x19f633e8b2e94af 0x2c345ab8c370935 0x175c1f44a63823e)) (q (w 0x3845a343e98fa2 0x29ce2808b8294db 0x2c9a3a7c6690e9d 0x1c1c1194a7d869e) (w 0x2a3e0138b689507 0x325c4dc820f071d 0x2f72549c1070b5a 0x257a1d5c3b30756)))) (q (q (q (w 0x774387495f8b56 0x307c4c78693017e 0xa84013834f130e 0xc240c281248e1f) (w 0x49c2524aad861a 0x148c000412788f6 0x26be23c849f135e 0x298a06ac0d515b5)) (q (w 0x1a12531c599078e 0xd140324aaf8d6a 0x1e74439889f00cb 0x44e26d81129573) (w 0xb5c17d84bf027d 0xbdc1bd8349068e 0x12fe0d480e113ca 0x23d45478133080d))) (q (q (w 0x13a4465440785a6 0x17542f1800e951f 0x2b1618a87c49587 0x2b2e19d8b3700f1) (w 0x17f2567c65d0d39 0x1b6435d851906aa 0x10741d4871f0e66 0xf7c052811b0046)) (q (w 0x2ad4503853313f2 0x38c09f81390912 0xf7e3388bfa8753 0x13b433986711789) (w 0x1c9a2fec5e10d0a 0x191c60347339122 0x46c0cf81388c8f 0x116c25b8c8a833f)))))) (q (q (q (q (q (w 0x218617288609123 0x232a494c6691251 0x2b124fcc7e509ee 0xc444288ac5819a) (w 0xcec48189f91162 0x27e618888511072 0x17f256ac4f70fc9 0x27e445f88cb0d66)) (q (w 0x222c22d818e8bfb 0x13745e284830736 0x52c27688b908ca 0x60c46688d70d52) (w 0x22c406685fd118a 0x232c4fc88bf151e 0x15ca0a5c31110a2 0x2b144584183843e))) (q (q (w 0xdd41a288cc831f 0x13dc3f281b10d4e 0x13a445f831110a2 0x175c46545fd9196) (w 0x1aa42fe86848d53 0x19d427084f3178a 0x21440c7814b1196 0x13e45e2414b8622)) (q (w 0x232c03989c709ca 0x200c1308c490ec2 0xce41a088390782 0x28140fb80791596) (w 0x286c3f282f701ba 0xb4c44f88730f3a 0x3760a5881f166e 0x200c5d083c105e9)))) (q (q (q (w 0xd0419d8839156e 0x227c439879d1206 0x52c40f8b3705a6 0x232c56a88cb0d4e) (w 0x37646680dd1162 0x3740a58ab9103d 0x28c010897681bb 0x4fc1ba837b030a)) (q (w 0xb5c17d81b70272 0xc5c3e240a385ee 0x1f9427b88b0830b 0x207c17b80e101d2) (w 0x37442881850296 0x232c0a5881f05a6 0x6162708a9c81bb 0x63e4c8802b05f5))) (q (q (w 0x12ec64b45fd81e2 0x1c3e334870e8d53 0x178442e893d0575 0x2a64102882a8577) (w 0x1d865008489156a 0x1e7606e84f1117d 0x1f940a58a1b103d 0x22fa0a5c8b10f3a)) (q (w 0x3760a580dd09d2 0x52e31386250ad9 0x89a06ec0dd1195 0x18963bd8227819a) (w 0x1e7600980090022 0x1f1632286b51285 0x60a3f2c99f0d09 0x1dc20c1c5930bc2))))) (q (q (q (q (w 0x133c295480391ea 0x133c294481f8cba 0x20e627b87a29057 0x21c41c831703b1) (w 0x11c0688149011a 0x1dc416982f7008a 0x299429941d9862a 0x214602580471226)) (q (w 0x922401c3151005 0x1db44e0857f16c6 0x16ac51b8a5f01ba 0xe6c1ee83d90f36) (w 0xe5420e83f30f06 0x423289e30a06 0x12840e487930f1e 0x3bc28084490ebe))) (q (q (w 0x2144299853701e2 0xec023819d1532 0x12c022877d0f12 0xc543b882d30036) (w 0x4400481d90ef6 0x34440140f18026 0x11402380f10292 0x3845dc877081e3)) (q (w 0x24008875f02c2 0x1de20ecc08d0026 0x200e06683dd8622 0x2de448980e90ee2) (w 0x1e6a428c01301e2 0x20ac352485d8b3a 0x20ae305865b011a 0x1b02439c0e51665)))) (q (q (q (w 0x1c6409c813d003e 0xec38d8359036a 0x1d7a1acc77d0f12 0x1dc453687199072) (w 0x4400d87790622 0x4c0788b790012 0x23c04688511266 0x13dc0ec471b810e)) (q (w 0xcec51a87a309c2 0x23c04680870672 0xde414c86da83b3 0x2940ec830f15b2) (w 0x4e409e8537003e 0x24cc38d81b711aa 0x1e2401d811f10a2 0x23c04680870efa))) (q (q (w 0x2de400480110036 0xf720ecc01301e2 0x1404299871b836e 0x2de402580470942) (w 0x44009801b01e2 0x118c60d48398012 0x4449084a50ef6 0x12c0098009008e)) (q (w 0x128441c8771103e 0x12c02381d90f26 0x4c0788b79011a 0x76633787a281e3) (w 0x190406e857d0619 0x290c2fb84971762 0x7643d38b110a12 0x12432686450cc6))))))) (q (q (q (q (q (q (w 0x169c5f541d9823e 0x2c442be85f70f3e 0x125c3208639061a 0x191608f85091486) (w 0x207e19c882b0f3d 0x20ae4d0802b0ac5 0x135a3fec1b50ff9 0xec2ec8983003e)) (q (w 0xf743b844d78efa 0x4e447785d9836e 0x1762010c01f0042 0x8409d813d01ca) (w 0x8bc3fe84d712f6 0x1d5c1eb848f103e 0x6c07881d90c8a 0x11b400980090022))) (q (q (w 0x27f408f830d0546 0x6ac38c44d78c82 0x4c00480110bb3 0x4f400f80548e33) (w 0x1b6436687190272 0x207e15187890076 0x4f441cc0a50a6d 0x135c285881f036a)) (q (w 0x47c32089fd061a 0x24008801b07ae 0x60c3d144d78026 0xec418682d30ee2) (w 0x2400889cb0aee 0x20e20c1c5750026 0xa8c4878577836a 0x25ba40fc3d70f12)))) (q (q (q (w 0xa9c4bd835911ee 0xb7416f82db163e 0x8440f830d1216 0x1df43c4803b0306) (w 0x125c28588d90c8a 0x123c26184c109ae 0x6c5bc811f01e2 0x60e00980090022)) (q (w 0x60c3cf865b0dc5 0x76432287570672 0x130426b84970a02 0x47c078848f0986) (w 0x24008801b16f2 0x169c5c741838026 0x12c02482310f3e 0x842bb897a83b3))) (q (q (w 0xc3c16e82df03b2 0x19143ab818313fa 0x130426b84970a16 0x47c078848f0986) (w 0x24008801b16f2 0xc443b840218026 0x8438c813c8307 0x3c424784c1023e)) (q (w 0x24008801b16f2 0x20a447740218026 0x1b7c37d8a210276 0x1e2401d86d90d9a) (w 0xf5c256877b0306 0x1de4010879301e2 0x6d40d282a3036e 0x24008801b16f2))))) (q (q (q (q (w 0x1c6c00d41838026 0x3c42ec84c483b3 0x2de4185830d0306 0x4c00480110036) (w 0x60c09988f48307 0x932099c01316f2 0x12402285af0596 0x2400881d88307)) (q (w 0x4cc3b8801316f2 0x76610f879a8267 0x24d40ec42a38b36 0x10843d341d983ee) (w 0x14cc28084a90cba 0x11cc5bc804b008e 0x4c00880090f1e 0x4c00480110036))) (q (q (w 0xc44187c0210f26 0x1ad41b543598266 0x28d4342865d10be 0x140454f86710952) (w 0x14cc3af81610832 0x11c27084f709e6 0x23c04680870096 0x2de400480110036)) (q (w 0x843c984730026 0x179c270841886d7 0x4cc3d1836b0bae 0x1dea099c3590ee2) (w 0x445bc81331006 0x1c521acc0130012 0x23e4254869b0cae 0x1d5c46b865d0d56)))) (q (q (q (w 0x4c00480470022 0x60a1b5c7930096 0x23bc066877903ee 0x13141ac877101d2) (w 0x2400881330ef6 0x4ce0098b7901e2 0xb4c3b8880316f1 0x1a4a0c1c0130266)) (q (w 0x25ec56f88e50bf6 0x6ac29b844f0896 0x2c7c36186eb01ee 0xec00980090022) (w 0xb4c31d877d0f12 0x24321acc2df05ba 0x37c014875f03b2 0x130e00980090022))) (q (q (w 0xb4c3b88b7906b2 0x141409982db146a 0x24008801b0a1a 0x12a432f80dd0026) (w 0x12c280804708e6 0x60c49984ad0f06 0x3c4043808f011a 0x25ea1acc0210f26)) (q (w 0x13c02886930bfe 0x4409c813f0606 0xb7431d80130012 0x3741ac871b05be) (w 0x12b425487830cbe 0x14340c1893308e6 0x6c02580470a02 0x2de407880090022)))))) (q (q (q (q (q (w 0x1dc401087930026 0x21c047813305a6 0x12b44994183811a 0x13c0118783090e) (w 0x23c04680870276 0xa8c0ec8b7686b3 0x1d7c256890d0f06 0x7c06f80291266)) (q (w 0x1ff44bd835901ce 0x302c34a83570606 0x24008801b0306 0x1e4c0098b7901e2) (w 0xb74320863b0042 0x28d4169877105be 0x21c047813305b6 0x159c3cd4183811a))) (q (q (w 0x1e7c486854f0546 0x9c01484c30ebe 0x4c004801101be 0x1bac5b280f681bf) (w 0x196428080df0d86 0x131423f84730952 0x1df401d80470f06 0x2de4078801b0096)) (q (w 0xb7c16e863f05a2 0x1e4c32e82d30ee2 0x60c3ab867b0042 0x28d400980090022) (w 0x21c047813305b6 0x13e43d140df811a 0x1d7c32c85c90832 0xb4400480110026)))) (q (q (q (w 0x1e8a0ecc641154e 0x2ffc0ec849d06d6 0x1de43af886106be 0x12b43bd80cd154e) (w 0xb445bc80f101be 0x197416987710c82 0x1d5c33d80210f26 0x4c00480110306)) (q (w 0x23c09982db146a 0xc3a010c08d010e 0x1214499878f036e 0x6c5bc86410042) (w 0x4cc00980090022 0xc440468087011e 0x8609982d30ee2 0x2e8403540df862a))) (q (q (w 0x240c4b388d10676 0x4427b875f0362 0x1e2401d80130012 0x1e4c00d88d50efa) (w 0x37c3b880f1095e 0x4c00880090f1e 0x8206fc7a30042 0x37e06f80f1862e)) (q (w 0x8ea099c3130ee1 0x60e01080010cde 0x2cdc03c83410781 0x1db417b8a9905ea) (w 0xc543b882d30306 0x1dec3be87890076 0x4400d878f01be 0x8601080130012))))) (q (q (q (q (w 0x8206fc16d0659 0x1d92010c7a301e2 0x162a078cab10626 0x116c1fa416d8c0a) (w 0x1e7a0c1c04b008a 0x60c3c18a4d02da 0x1e7a0b6c04b0092 0x60e526839b10ba)) (q (w 0x5b40c185af0f05 0x2de438489e3072a 0x24008875f0266 0x8417880f10026) (w 0x33418a876481e3 0x4400480f10f1e 0x1e743d340f18026 0x1d9425984a10a3e))) (q (q (w 0x3c43c983dd019a 0x84025804708fe 0x8427487a281e3 0x23c04680f11266) (w 0x444de40f1810e 0x27b43c74133811a 0x3440a4819d03a6 0x2a7c3b282f70972)) (q (w 0x4c00480470022 0x1dc41698021008a 0x11c4b4416d81e2 0x13ac3af4183808a) (w 0x4c497816d03b3 0x5b601080090022 0xa8e51983170ec9 0x5b43bd80f10ee2)))) (q (q (q (w 0x5b600980110012 0x203c0bcc17906e9 0xcec47d88df00f2 0x1dc43be87890076) (w 0x24008892f01e2 0x5b43bc430f8026 0x12e449f416d861e 0x3bc07089330eca)) (q (w 0x2340438045008e 0xbdc0ec80d1011e 0x84078877105a6 0x1de400480110026) (w 0x764151877a83b3 0x1dc400980090022 0x60a0ecc77901e2 0x10620c1c4b9020a))) (q (q (w 0x14fc273832d0b8e 0x4cc26d867b10be 0x5240ce83750672 0x1d5c49987650972) (w 0x19450d80d101c2 0x11c008875f05ee 0x1e2401d80130012 0x23404380450efa)) (q (w 0x1dc41698021011e 0x1160ec816d01e2 0x180a099c1830631 0xc1c0f185850eaa) (w 0x1e0c1e38599147a 0x4cc3bd8a33130a 0x2400883750682 0xdb4010877d0026)))))))) (q (q (q (q (q (q (q (w 0x344022816303b2 0xb4c17b82f5004e 0xf9a099c0f10ee2 0x1e41a08a0d1602) (w 0x8b41e3859902fa 0xec51989850f06 0x84296877d0f12 0xbd4022816303b2)) (q (w 0x1dc416982f701a2 0xd04203414981e2 0x2de442c89710366 0x4cc0a489330306) (w 0x1e2401d801305ea 0x23c04680870efa 0x3c43b882d30042 0x1e4c043c04503b2))) (q (q (w 0x21a046c6870cba 0x184406e86870b62 0x1d92043c04b0092 0x1dec2508a330966) (w 0x21c3c988650a3e 0x4430880dd011a 0x1240098009008e 0x3c43b880210096)) (q (w 0x1943d340098b62 0x1df43c4803b0012 0x1c240ec80f10ee2 0x18aa004c021008a) (w 0x15d433040118baa 0x862ce80dc8027 0x184a01dc57507a5 0x15d41ea40458aea)))) (q (q (q (w 0x1262a780dc808f 0x372025c55501b9 0x161c06e40658c16 0x2362c680dc810f) (w 0x372047c58901b9 0x164406e40f18b16 0x5262ba877e8267 0x3720b6c5a301b9)) (q (w 0x169406e417d8b3e 0x6ce32f80dc8307 0x3720ecc65b01b9 0x181406e41e38aae) (w 0xc3e30680dc8547 0x3721acc3cf01b9 0x8e406e4237846e 0xdae4ab80dc8473))) (q (q (w 0x3721e7c9bb01b9 0x287406e43d3943e 0xf7653780dc87ab 0x372203cb8d01b9) (w 0x168406e44199732 0x12765ca80dc890f 0x372250cb9701b9 0x2a0406e43338666)) (q (w 0x135e5c980dc8987 0x372285c58f01b9 0x25f406e453f9456 0x15564db80dc8a9f) (w 0x3722abcba501b9 0x246c06e457791c2 0x161e63080dc8b0b 0x3720f3c1e701b9))))) (q (q (q (q (w 0x332406e45898e5a 0x16365e680dc8b17 0x3722c7cabb01b9 0x1a2406e45919362) (w 0x167e53080dc8b3b 0x3722d0c91d01b9 0x272406e45a38ee6 0x169e4b280dc8b4b)) (q (w 0x7ca06ecb3d01b9 0x245425241f38aea 0x16bc22e8b868aeb 0x10540708c2e88bb) (w 0x3343bd88f50012 0x1da22e4c78b0f1e 0x2bfa2ecc65d12ba 0x257449745ff8a5a))) (q (q (w 0xe441c985c91952 0x2bfa302c00906da 0x3343bd84150842 0x1812305c0090faa) (w 0x133428c81570bb2 0x110c0b38139018a 0x1b7c3a486db0de6 0xdec14d85370156)) (q (w 0x1d5c1ba81890e3a 0x182c57f81b70a66 0x1d0420a80cd0ef6 0x1d0c22140ab8012) (w 0x1054066877b15fe 0x5845dc41578012 0x1be446d809106ca 0x2a2453d8cc30602)))) (q (q (q (w 0x104c20a84f702ae 0x1dec2e4866f0812 0x55e004836d019a 0x1d5c0ab80d10155) (w 0x1892055c7d50c16 0x1a1c00084150bfe 0x241b680ab0f6a 0x2420a8c2e82af)) (q (w 0x1da4468806a82c3 0x2cdc068848d095e 0xe3418d82d305ee 0xe443a0871d0706) (w 0x2e840d880ab0f6a 0x1ae004890312ce 0x2f2c0dd8b3b0eb9 0x7dc24684bb0e96))) (q (q (w 0x237c47d833d01a2 0x240c14d806b125e 0x1c741c1838d12ce 0x5841c883930e82) (w 0x2ac3da85ff0036 0x1e2a035c009082a 0x2ac3da806b062a 0x586256849e80d7)) (q (w 0x6ee2868ac10a65 0x236a15fc009057d 0x2404b433d8012 0x17260048930812f) (w 0x211a1adc00906b5 0x2414345d98012 0x17fe0048894850f 0x2da302c0091131)))))) (q (q (q (q (q (w 0x2420440b78012 0xe4600483908813 0x253220ac0090829 0x24209460d8012) (w 0xe4e00483928827 0x21c21c6c0090719 0x2416046118012 0x184e0048b408583)) (q (w 0x1552312c00914ed 0x2408345558012 0x19160048ad2820f 0x2a4a32dc0091635) (w 0x2401b465f8012 0x19860048a7c806f 0xeaa344c009187d 0x2439943ab8012))) (q (q (w 0x11cc0d986588013 0x1b7e0288a108d57 0x1cc203cc17900f1 0x5e645688c10446) (w 0x23040bc86b51099 0x88e18b87c082f3 0xe6c2b084a7110d 0x1224503824f0a8e)) (q (w 0x1ffc2f4828d0ec2 0x7dc47588bd0402 0x1e54435889711de 0xd6c19844a78596) (w 0x65c0c683808663 0x129a2b0c12d031b 0x22b40bc88c101d2 0xaa41b442238446)))) (q (q (q (w 0x18b461d819b0c0a 0x31ea253c69d0d36 0x3bc3f088c10bce 0x77c34246e3915a) (w 0x1940c184a683bf 0x5e437181de894f 0x5e647a82231182 0x129a0efc4f71181)) (q (w 0x88e353866f03b2 0x1f02253c4f70fc1 0x1b8e1b68001153e 0x1a82375c8ed159d) (w 0x224375852906d2 0x18b42d784610116 0x2bfc2798a5d0c0e 0x1b8c353866f09c2))) (q (q (w 0xb142f4836d106a 0x21f21b4c4f70fc2 0x82c4f2801b0672 0x438b87c10432) (w 0x1a9c57f84f309c2 0x13dc3f08369156e 0x12fa00dc36d058a 0x1f043ca886b112e)) (q (w 0x181c4d480b88417 0x16ac2798aff136a 0x2e639888c30bc2 0x82c05c8c131179) (w 0x6c3ff87c101c2 0x1a9c33a8bfa8037 0x6c57f836d0002 0x19bc5fd8afe8037))))) (q (q (q (q (w 0x6c41a86e30d4e 0x6e0bc88c1094e 0x261c11981171599 0xc5c42640b9983e) (w 0xda625d865e8417 0xb2c2eb82a30c59 0x1062253c1830d6a 0x6c10544bf8762)) (q (w 0x13dc09b87e08037 0x5e4460801b0f82 0x6c188881a8037 0x3340ef88ac82f3) (w 0x77e0bc884d0f82 0x1a1461084e11999 0xf2c47988c10e62 0x2aa406688ad1182))) (q (q (w 0x1f040ef8179109a 0x77e256836a82f3 0x822105c18301e1 0x1a6a00dc1790036) (w 0x1784243417980ca 0x197e1ac81268413 0xe4a371c0490cb1 0x3ec24646eb8aa6)) (q (w 0x884023860d08e6 0x18408386a9041e 0x9a404b41078762 0x11dc10780368d53) (w 0x154443a8a450ad6 0x4ca379c5ab0baa 0x8dc2d341338bee 0x16a44a845a783c6)))) (q (q (q (w 0xbdc03c830a8df7 0x172203cc2d3140a 0x1f22384c3b10976 0x2da238ac0011472) (w 0x2b5c05180e5199e 0x6dc1bd82b915a2 0x6c210871481cb 0x1c54066840f0e2f)) (q (w 0x33427a88b2881f 0xdcc31b8a488e33 0x144c1a38bbd0b32 0x110441d8877154a) (w 0x12b408643478b62 0x22ec2398347111a 0x3c48c85370a66 0x182c2718ad70e32))) (q (q (w 0x33445988b704c2 0x6dc220883b100a 0x103c38a88cf0036 0x3960728836821b) (w 0x2cd4442837b0536 0x103c4678877021a 0x1c540db8ad115ae 0x2b5c072410d8036)) (q (w 0x221414d8b3515a2 0x28a072c1b706f6 0x1c5c3f4887b01c2 0x6dc56b8ad1021a) (w 0x1f42051c01b0e2a 0x43d8813709ee 0x28e051885310d2 0x309a086c34f0b39))))))) (q (q (q (q (q (q (w 0x15fa1a3cc210bbe 0x44a207c43b087e 0x26ac023847309d6 0x139c1d88891096e) (w 0x1106066888f0227 0x1c9a2cec34519a5 0x116c35689890bb2 0x182e113888e8bb3)) (q (w 0x229c30583171089 0x116c1fc80470bb2 0x16ac25e810700c2 0x182e57e801a8bb3) (w 0x3342bd80091089 0x17643dc8113111e 0x16ac17888a70c16 0x211422080a28013))) (q (q (w 0x110617887b9160a 0x11042ec83170001 0x21fc00486871146 0x62d5840f0b32) (w 0x444d8595081d 0x262d588a08003 0x103e00086371579 0x9c35e86cf00a5)) (q (w 0xbdc5488a9907ce 0x1974432888f05ea 0x21fc2cc84111126 0x10f421d84390076) (w 0x18fc42d807d0f0a 0x103c453854d0c7a 0x33444740278002 0x2a442ec87b8881f)))) (q (q (q (w 0x151444d80270c7e 0x12ec08344418002 0x16a4220888f0226 0x151444d82f1004e) (w 0x10e429740018002 0x6000860a804f 0x41e274852f0035 0x2fca089c59b1289)) (q (w 0xb2c15d89f109ba 0xe6c274888e8577 0xaec44d859b07c6 0x60c21d8439094e) (w 0x457e801b1146 0xaec2ce88448577 0xaee57e88a31592 0x194199896d0d41))) (q (q (w 0x103c3dc43338d5a 0x103e356855511e2 0x193411c8407012d 0x103c1e883d301e2) (w 0x238c19985ff108a 0xaec45380650d5a 0x6c1eb80010306 0xd6404642bb95fa)) (q (w 0x3c3a0408d8366 0x1f62199c019002e 0x13a444784f11436 0x1a4445343d38c16) (w 0x10f421f86630cde 0x1a9c35980a2880f 0x103e15189b28147 0x6a220c4331685))))) (q (q (q (q (w 0x73c00d44b7896e 0x1536358801a839f 0x6a2aac6b30035 0x12e400d44e989d2) (w 0x176635b801a8973 0x6a29cc5390035 0x72c00d44f189e2 0x13ae275801a8397)) (q (w 0x6a2ffc6ad0035 0x13bc00d44ed89da 0x139e273801a89df 0x6a22bc4570035) (w 0x147400d451f8a3e 0x1486290801a8a3b 0x6a29dc53b0035 0x116c00d453d8a7a))) (q (q (w 0x117e22f801a88b7 0x6a25ec4bd0035 0x12cc00d44b18962 0x12ae255801a8967) (w 0x6a0e9c1d30035 0x137400d44db89b6 0x137e26f801a89bb 0x6a28dc51b0035)) (q (w 0x70c00d41c5838a 0x7560ea801a8387 0x6a0e8c1d10035 0x14b4293401b8a82) (w 0x14a629685288a4f 0x1182295c52d0a55 0x14b427d44618a5a 0x13f629684fc89f7)))) (q (q (q (w 0x75a27fc52d09fd 0x14b426041d78a5a 0x131629684c48983 0x2d12051c6b50145) (w 0x16ac52f452d89d2 0x5be22a816e8a83 0x22a2305c4b50cbd 0x5ec507463d8816)) (q (w 0xa8633482a082f7 0x7a21d4c1ab0751 0x1ad41ef4005800a 0x197e26e833283d3) (w 0x13b419946919842 0x1ad40f486910ce6 0x41a013c43d004e 0x155a083c43d0872))) (q (q (w 0x194c386806906b2 0xff4041808100fa 0x3a0f4c40107fe 0x155e1fc83f7084e) (w 0x127c0a083930a46 0x1a41ac836b0c16 0x169432c83d50e1a 0xff4041808100fa)) (q (w 0x1ee4337840107fe 0x7a40138845019a 0x5064538107111e 0xfdc29183af0665) (w 0x1a41ac849f07ba 0xb9c3a0805b0e1a 0x1f40f4814105d2 0xffc1fe80830102)))))) (q (q (q (q (q (w 0x3343dc88a70802 0x9c4228107111e 0x78c11b808c80b7 0x16c25a857a811b) (w 0x41c44780cd0f72 0xda02dc027108a 0x106403482150c16 0x1c343dc804913aa)) (q (w 0x1f423f80cd0342 0xffc1fe80830102 0x41e01388450802 0x1ee20a0c28309d1) (w 0x223c0a081e9862a 0x16c0138845020e 0x7642ce88a680b7 0x16a013c027108a))) (q (q (w 0x204a013c02702da 0x204a013c02707a6 0x9c43f82bb03ce 0x20c040807d15f2) (w 0x16e20083ff07fa 0x1a141a286b51089 0x334c31b85650b9a 0x166c0fb8407157a)) (q (w 0x41e013887f00b6 0x6cc239858b0c49 0x12541cd8069111e 0x10f421d843907c6) (w 0xff4041808100fa 0xaec409840107fe 0x16c013887f0b36 0x2af431c8669105a)))) (q (q (q (w 0x41c15d88130602 0x20b202dc02710fe 0x204c21f82e50e9e 0x101c02d40698576) (w 0x16e013887f00d2 0x1a627085d70665 0x41e21d84390225 0x223c083858915f1)) (q (w 0xffc040802710fe 0x100403e808307fa 0x16c35388a6804f 0x3084034868480fb) (w 0x229c337802700fa 0x116c31a402780b6 0x204c14181e880b7 0x2112034c0270002))) (q (q (w 0x440980690622 0x13b432f4001804e 0x456483df0002 0x9e1ac81608003) (w 0x1a60be80491301 0x2912000c0011145 0x294c1d5407d843e 0x12b40d983590942)) (q (w 0x1eac06687ee8103 0x18fc182899c8107 0x640078156820f 0x2cea089ca95002e) (w 0x16ac2b541418c9a 0x1934217856a82af 0x55a0b0c5ab0bc2 0x193400b8019006e))))) (q (q (q (q (w 0x17840a086730ce2 0x40a6414182c2 0x55e000890e829b 0x27020b0c0011405) (w 0x4363417d8002 0x7a6000872e83cf 0x21210ac0010db1 0x436d40858002)) (q (w 0xa0e00086ca846f 0x1cfa15dc0010e69 0x436243058002 0xeae00086ba8667) (w 0x2b7a1e9c001124d 0x41a643d58002 0xf760008b24869b 0x2da21fbc00116bd))) (q (q (w 0x45da43fd8002 0x10060008baa87ff 0x2e9a203c0010ee9 0x4124442f8002) (w 0x10e600087108493 0x2d9a1e0c0010781 0x45b7443b8002 0x10fe0008b50887b)) (q (w 0x2db22bdc00111c9 0x4002458b8002 0xea600083a8800b 0x205a000c00100f1) (w 0x79a03cc21f044e 0x177c146459d8d82 0x1c840f4426384c6 0x9a2efc3a70b4b)))) (q (q (q (w 0x5e2013c1b308e6 0xa8c008417983b2 0x53c06981668023 0x18965228c2c82cf) (w 0x1fca31fc4d90a55 0x13b4089465f89ba 0xb04319469189ba 0x197428f869e8d5b)) (q (w 0x16e2d7805a8d63 0xfe2359c45f0035 0x16bc31646b788b6 0x1b1635388b28d77) (w 0x1a1461085d70cbd 0x179c65e465f9316 0x7140ea80968d8f 0x7561438630838b))) (q (q (w 0x2122365c3150f79 0xd6452946d98622 0xb1439546db8366 0x53c0a8857a8e1b) (w 0x1c5656785288e23 0x159a090c1210931 0x1b2a38bc203073e 0x1a3c649471994c6)) (q (w 0x165408f8b0d16ae 0x22d436583c707ae 0x1a4238cc8af0e32 0x23cc3388345110a) (w 0x2d6409e471b86da 0x1b1c26281b7099e 0x1c9e3de86850cbe 0x6dc2e68b850a6d))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c393865f0d0a 0x151418a87bd1166 0xf5c01d88af0b2a 0x10f238cc7191156) (w 0x1c6436c471b8132 0x1c9e27687f28e33 0x1cae32f86710ce6 0x22cc34886710cbd)) (q (w 0x1cb645a86d906da 0x1cb418884211091 0x108618a87bd116a 0xdec0db81a90a59) (w 0xad4165884912b2 0x197a396c3150f7a 0xc543de895911e6 0x4f2210c4210d0e))) (q (q (w 0x8ac126804d060e 0x17dc4d0858103ee 0x151431a86330b9a 0x1cb438c88830b5e) (w 0x6dc457859506ea 0x321c18a87bd0842 0xc543de8421036e 0x137439344218db2)) (q (w 0x1a1426786c68cbf 0x22d236cc66f02f2 0x22cc21086d90796 0x1cac1888849036e) (w 0x5e21e5c6cb1166 0x2445944218a3a 0x109c31543cb8796 0x218c00044278ad6)))) (q (q (q (w 0xcec1e588170f1a 0xcec00046cb9062 0x1c662cc8b4e8db3 0xdca393c2c10c61) (w 0xa417d472b8682 0x7ec2bd42fb8056 0x11a407684810e5b 0x1cbe241848908ce)) (q (w 0x1cce2cd839b161d 0x1cb62e885cf0e59 0x1cd62d7845b07f5 0x61c152899912e5) (w 0x28f44fd857f1326 0xf1c2a2839b045a 0x33418888548e7f 0x1f223a0c3150f92))) (q (q (w 0x27d23a4c33b13ca 0x233c61584e104d6 0x1fa40558749107a 0xbf408780ff0222) (w 0xc543e48741116a 0x251c5fd8c2a8e93 0x1d2e3a088b5119e 0x1f2427b89e50fd1)) (q (w 0x20f419d88cf062a 0x21543a088b50e96 0x279c3e4474b8622 0x1d5e1888855062a) (w 0x1d7618889c510a9 0x18ba3b0c6830e95 0x171c2248247048a 0x1d2461585370602))))) (q (q (q (q (w 0x1d7419c832f0ec2 0x1d5c41e82e5128e 0x22d41888855036e 0xc543e488cf0e82) (w 0x916467874b0e62 0x91441180a30011 0x1d062728c728e63 0x175c3a4c8f30d09)) (q (w 0x91441147418e82 0x15d23a0c7410146 0x1a122bac65705d2 0xe021a3c8f3068e) (w 0x115c1df474b86b6 0x1d762ec892c8eaf 0x23b0c0a3156d 0x2a42974765868a))) (q (q (w 0x26c04f85348edb 0x15f4226852e8137 0x19941848495054a 0x263409186390cce) (w 0x31e446985b50d2e 0x27e284848f1962 0x22226c3170f6d 0xc543d840098d6a)) (q (w 0x24dc3d644958622 0xd1434bc4950b6b 0x2adc1614771813e 0x1dce42782c38146) (w 0x8443bac5d713fd 0x1de618b87bd0d6a 0x31fc3c747738ee6 0x195417582ed0ef2)))) (q (q (q (w 0x2124379894a8efb 0x4c3b9877d0ef2 0x1eba009c687091e 0x1dc416980130abe) (w 0x4e04f834f068a 0x157e31b85791621 0x15e605188a1109d 0x1ad418b88a10f85)) (q (w 0x164c2ca86970af2 0xc0c183855f1942 0xd14284899518ca 0x4e0098465013e) (w 0xc0e3208303092d 0xc3431c857d1621 0x47c18184970936 0x4e04f85090026))) (q (q (w 0x18e458885f70415 0xc341158013092e 0x126c1e2809f0606 0x14ca2afc509023e) (w 0x9cc1c045938eda 0x9ce3d886b50596 0xce41a2855f062e 0x15e231bc509013e)) (q (w 0x209449c81830586 0x157c18182730c6e 0xce41a2834f0026 0x2084009c509013e) (w 0xd14188885284e7 0x14ba161c013013e 0xb0c139430387b2 0x111c2d8860084e7)))))) (q (q (q (q (q (w 0x18e43ac8b110afa 0x285424b849b010a 0x47c53f8a6d0ffa 0xd541ab85090f8e) (w 0xb4c4e18013013e 0xc5c429408584e6 0x4c04f83450587 0x116c3154013810a)) (q (w 0x57e0af832c813f 0x1f4c18b87650fa1 0x14b224bc3bd0ece 0x125c3d48013019a) (w 0x142418887d08a13 0x2840ab45098fce 0x4ec09c802b07b6 0x274c0748a3d11de))) (q (q (w 0x1f9a015c11f08ca 0xd5401580a18a5a 0x14243e6880f06ae 0x4c24b87a9023e) (w 0x4ee2ec8c108057 0xd941b381c7149d 0x19ec07c8b310c0a 0xae415b81e681f3)) (q (w 0x125e23f822687b7 0x11fc46b81410341 0x70c04b4509819a 0x107c1f141c383a2) (w 0x133c294441f8846 0x30842eb8a948847 0x89c411455f8d0a 0x18ec1914579902e)))) (q (q (q (w 0x12f435b431d863a 0xc145c0432380c2 0x18061ca89348afb 0x176e2f685db002d) (w 0x11c2191c5af0645 0x108a2f6c0c7023e 0x13dc40244238336 0x12e0258a548c6f)) (q (w 0x1bea31dc5ff0d61 0x5b404646978aa6 0x1ac60c28684811b 0xb5c16c82fb05e5) (w 0xb5e17a8b9f0dfa 0x180c153829d06e5 0xb6605187a4853b 0x1b8a179c5d900b5))) (q (q (w 0xc543f542fb8282 0x1b8e18b87aa8d6f 0x6a379c2df1611 0x7c237ec45b097a) (w 0x1c3c47d41f185be 0x1d66280841085bf 0x1fac3b6c3110fdd 0x124010856e8ee3)) (q (w 0x154c17586588ee7 0x13c02881608aa7 0x18fe0ca863e809f 0x682300c6010919) (w 0x77412c4779819a 0x11a40768481063e 0x120c24482990c72 0x2004651859b0612))))) (q (q (q (q (w 0x1fd416d87f10ed6 0x16c43e5833b17a2 0x89c40386a70ce2 0x116c31842598ff6) (w 0x1a9c12c8a9d0c0e 0x1d443fd8227100e 0x137427684e909e2 0x23ea12cc623056a)) (q (w 0x2fc36080f303ba 0x331424184850052 0x2c2c0f386e90dde 0x1ae205fc0cd0e02) (w 0xbd40ee85fd1532 0x1fc43b5855d0d6e 0x12061b6808305b6 0xdd441980a703cd))) (q (q (w 0xb6c54c82f5166e 0x120440086b70676 0x1fec04183090532 0xb6c1b687f10ed6) (w 0x13dc12c86230676 0x201412c87430f96 0x96410887ec84b3 0x8c09f4185830a)) (q (w 0x62a14cc3a70052 0x46e08d817f0a1a 0xd1431b89030f95 0x6142aa86a7100e) (w 0x1adc041417f8ff6 0x1a12041c17f06da 0x19d404181858146 0x62e12c87ed0f76)))) (q (q (q (w 0x286c3e584e51539 0x19d4342808302fe 0x201c35382590fda 0x11fc066818b0342) (w 0xd0c185408382fe 0x63a0c5cb0b02ff 0x63e54c86bd0512 0x201212cc5b90b6d)) (q (w 0x105c54e40838106 0x23d407086e28513 0x20c3f784f70f96 0x24ec35d43a7900a) (w 0x143604187708903 0x65626c81950a51 0xece1d981110919 0x1db21d3c3a70a19))) (q (q (w 0xd5c08d44d98106 0x28cc371411b834a 0x13643f583a70ff6 0xea2041c0830fde) (w 0x6ac07482d30f22 0xe9e0748c1486af 0x2062086c6690219 0x7fc35f43a984e6)) (q (w 0xd4c17a80c5099a 0x261c19088890d2a 0x2f42062c66905a6 0x13e454383538ce2) (w 0x143600988aa89b3 0x1efa2dbc0a31015 0x1a5a042c7c9010a 0x30e423045b9841e))))))) (q (q (q (q (q (q (w 0x18e622d87568c6f 0x19a419088890e21 0x1ade38a86a08d2f 0x166c1cd8afb0e5d) (w 0xc1235dc5d10b9e 0x180c4b987530a0e 0x2a8c2bf82a51542 0x1cb2283c5450086)) (q (w 0x5a40b584cd0182 0xf642b3820304fe 0x15142cd80430a0e 0x25ca13fc5d10b9e) (w 0x9f41bb81890d1e 0xfbc5518567054a 0x14cc13f8387070a 0x151402181b10a6e))) (q (q (w 0x9fe2cd8bcb0b9e 0x2bec3e984f710c5 0xdea13fc87704fe 0x158c2b3838784fa) (w 0x21e21f7c5450b36 0x119c2bd44cd854e 0x1ef2233c48308d2 0xdca283c7c71476)) (q (w 0x10c11b86bf899a 0x20ea371c1b9034e 0x13dc410890d0c46 0x141e28383bd12f2) (w 0xc1435e846f0906 0xfbc0d881b70dc6 0x9f42e785d104fe 0x7dc100820303f6)))) (q (q (q (w 0x166c02185670ac6 0x2f2c21d427f8a8a 0x1d4c217860306ee 0xfda1bbc3050576) (w 0xa1446a837b0372 0x10c1bb85cf0b76 0x9fc1cf8399070a 0xf1c2bf82a51452)) (q (w 0xa162cd89fb0a8a 0xfbe24c81870821 0x1af458f846d04b1 0x10c46a8249046e) (w 0xf1c2bf82a51452 0x2dac21785328493 0x7744d085cf0576 0x10c14282b90492))) (q (q (w 0x9fc1cf8399070a 0xf1c2bf82a51452 0xa162cd89fb0a8a 0xae43018b3507a5) (w 0xaee18283770ea6 0x6e42278b8b0159 0x146411b809b0572 0x26e0218745166e)) (q (w 0x2c7c56c80c704b1 0x1d3428c853306de 0xe1435e85f90506 0x9459b8bcb0086) (w 0x7ec04d86d71796 0x17e4142839f1342 0xe141cc82bb0b76 0x166c2a2804304fe))))) (q (q (q (q (w 0x151402182bb0b9e 0x166c13f83850732 0x69c0dc8236804b 0xd0c1a289728137) (w 0x2f2c20185450086 0x31e1ba80ad8b36 0xa040f283031545 0x80428341e584b6)) (q (w 0xdbc19f81e503ee 0x1c2c28286670d2a 0x6dc04d897307ee 0x100c06381a70372) (w 0xe6c2a28043004a 0x166c13f8399073e 0x6e6265852e804b 0x248a0f2c4c90a5d))) (q (q (w 0x14dc29781a7085e 0x69e0dc83050cca 0x9dc0fb8ae10a0d 0x173c2de88811342) (w 0x2c7c32181e5060a 0x15fc1ec81a7073e 0xe6c1cc8285004a 0x1514021827f070a)) (q (w 0xae411b40258b36 0x9404d837b166e 0x962a2859b0086 0x9415b85450d7d) (w 0xf642bf40258b36 0x69e4b380248137 0x31c29a868f0a31 0x2a8c4fd858107b2)))) (q (q (q (w 0x1d3401281b104fe 0x69c15c82b70506 0x31e2a2859b0086 0x96406180c902c9) (w 0x146429a83d90afe 0x9ec3608249068a 0xf4c2e789a103f6 0x2c7c141874d0732)) (q (w 0x8dc01281b1018e 0x69c15b82b903ce 0x10c13f8385073e 0x26a063c5450b36) (w 0x166c2a28537015a 0x26c59b80c68137 0xadc01281b104fe 0x960128903034e))) (q (q (w 0xc1204dc59b0e2d 0x245a056c5cf0ba2 0x89c39f40c78956 0x3262a2804308fe) (w 0x1a520b2c9551041 0x180c28886670692 0x268421f85cf015a 0x15142cd80430afe)) (q (w 0x1ce41c282b7078e 0xe6422987370e7a 0x11ac20841a7804a 0x1b3c36880ad1642) (w 0x6e62e78399070a 0x126c235811d07a5 0x2b208ec3c70822 0xa744b987530a22)))))) (q (q (q (q (q (w 0x6e4029811d0a1e 0x15fc4d083e70b9e 0xf1c2a2859b0086 0xe7c1cc8385056e) (w 0x126208ec935034e 0x1b4436080530232 0x2c842084053807a 0xe141e383dd00a6)) (q (w 0x79a029c03d0732 0x126c23686c10246 0x79a0d3c3c70822 0x1244360830b0686) (w 0x12620dcc64108da 0x69c0dc8259020e 0xf1c2bf803d00a6 0xf62cd8545070a))) (q (q (w 0x6240c38ad90e71 0xf9c21f81a708a6 0xf1c1c28399007a 0x158c2a2859b0086) (w 0x47410181fb04fa 0x942a2859b056e 0xf741f7843e807b 0x158c1f182430ba2)) (q (w 0x15142cd80430afe 0xa940fd8025078e 0xf1c2cd85450afe 0xf1c2cd899313f6) (w 0x4f2029c6ed126a 0x2a602883e70152 0x22bc46384f70fc5 0x69e0708c12823b)))) (q (q (q (w 0x23a0dcca9f18d1 0x796517826d0556 0x90e2c98c0b11cd 0x20a124c2a90d39) (w 0xd94197425b8592 0x40e081817684ef 0x20a13fc5d718d9 0x2c4c1164281858e)) (q (w 0x29ac041422d878e 0xb6c1a7898e850b 0xaa60e1801a853b 0xaae57584f10fb5) (w 0xa4e15584ed0525 0xe4a10dc21b0105 0x3343e142ab83c6 0x3c00b838e8577))) (q (q (w 0x10cc32242c98032 0x2f8432b847708ea 0x106466385888607 0xdbe26f82928693) (w 0x2f520afc35d02bd 0x9442de435d8b56 0x116c15442518bf6 0x252414f831c8553)) (q (w 0x184432c431d8696 0xad4643863486ef 0x1f1c27481bc873f 0xf4c51181bc87a7) (w 0x2fc18541bd8f8e 0x89404140bf8612 0xf4e0b684c2844b 0x109a1ecc4ed1881))))) (q (q (q (q (w 0xfbe01083e78bc6 0xf621fbc3c70dcd 0x80416b43d989ba 0x8ea16bc595004a) (w 0x175c49244198cf6 0x1a12213c55507b2 0x175c2768a8b0aaa 0x8ec04143d987b2)) (q (w 0x10be0de87b08477 0x4ca21dcbdf13fd 0x4ce60f86930456 0x17cc35a82c70521) (w 0x19d45458671058f 0x114e27c8a8a887f 0xe6c39786bb160d 0x3b4244446b8b36))) (q (q (w 0x53c12a857b074a 0xc8414e888902a2 0x1f0c33187630f66 0xd3c545841b0282) (w 0x1ea416d866f0f92 0x20c33a87af08a6 0x27fc3de40ed887e 0x1a12076c67101da)) (q (w 0x53e07686b50eea 0x2f4c25483eb175d 0x261c34981150bee 0xd3c3348687010a) (w 0x133c54683d9098a 0x3b435a8c2109fa 0x5461ec8687010a 0x30840a8847909f9)))) (q (q (q (w 0x21407686b50dc2 0x2160a783d90d0e 0xb9465481f30669 0x5461b68494829f) (w 0x2d82141c2830e75 0xf2c40b43af875e 0x194c4d1870887d7 0x2344d2860c887f)) (q (w 0x182c1ac806102da 0xa2c04144538366 0xa9415389488517 0x97612e8082854f) (w 0x29c2062c34f0189 0x4c1ab446f8ab2 0xce438d835a86af 0x126e50483008923))) (q (q (w 0x130e58683c50b1d 0x20a264c675065d 0xb140414217842e 0x86610c8082858b) (w 0x20a265c5ef0105 0x17ac04144fd8bd2 0xa5614a80828a0f 0x20a146c28d0105)) (q (w 0x1dc041450f8be2 0xa3e147808280ef 0x9b219ec2750679 0x9d4137426d84ea) (w 0x1ee13a807a84df 0x17d2039c0730105 0x1774041451184ea 0x99613280828acf)))))))) (q (q (q (q (q (q (q (w 0x20a12fc25f0105 0x256c041406f80de 0x163e4b080828aff 0x20a2c9c9c70105) (w 0x9d45174287850e 0x177647e80828b7b 0x7b22f1c6130105 0x29d404141ed84ea)) (q (w 0x84e10980828bd3 0x20a2f5c6810105 0x98404145ef93d2 0x135e26b808284c3) (w 0x20a2f8c9f70105 0x242404145f394a2 0x15062a080828beb 0x20a2fdc8e90105))) (q (q (w 0x1be404142bd857a 0x17962f280828c23 0x20a237c46f0105 0x15dc041461392be) (w 0x19163e280828aef 0x20a33dcbdf0105 0x2adc041453f8a7e 0x1afe3b080828d03)) (q (w 0x20a1a3c3470105 0x98c04146d1988a 0x1b5e386808284c7 0x20a07cc0f90105) (w 0x111404141d583aa 0xa461488082888b 0x20a0f2c27503c9 0x1064041427586ba)))) (q (q (q (w 0x106621d808286bb 0x19ea041c2c70105 0xaec42742c78ce2 0x8b62a2822c8577) (w 0x3c21dc0ab0f69 0x39c4ed467b802e 0xaec45740e7874a 0x89426585708577)) (q (w 0x11a406d8484844b 0x1b8626e8a948997 0x2e6a33dc0190cf5 0xdcc1ba8a49014e) (w 0x1b72053c5950a8a 0x33444140c38186 0x25643e346dd8f6e 0x1384279867a8dc7))) (q (q (w 0x13ee22c84fa8dd3 0x1722091c12302fd 0xa142b58bf1006a 0x171c14640358f76) (w 0xc3c11c858482ff 0x161627e8684850b 0x34e08c80d30271 0x46617480ff0bdd)) (q (w 0x44436886550bdd 0x1726151875c8b8f 0xc4408982c50521 0x1a14338867311e6) (w 0xc443e6429189fa 0xc5c51987a88bdf 0xc543d445ef8bde 0x1bbe22e80968ddb))))) (q (q (q (q (w 0x1a1236cc6d90f9d 0x89c3f486a70a12 0x1f9c2f787d108fe 0x179c26e87da8df3) (w 0x1be637c87e70bae 0x1f4c3b380010779 0x17bc3e880cd0f52 0x28141e086808e03)) (q (w 0x1f3c18a87cd1532 0x1f4c3b3833b0682 0x1be459b80cd0f52 0x89c3f487e70d4e) (w 0x1c042f787d108fe 0x54c336831e8bdf 0x8cc03f831d053e 0x1fe16a833b0612))) (q (q (w 0x6cc3f4802b0fbd 0x115c0ea415383b2 0x234305860c8467 0x77a14fc16d00c2) (w 0x2ac41341df88e6 0x2ae08480ff0222 0x1f7218ec4450a7e 0x12743f385ef0886)) (q (w 0x1f740558301047a 0x8f60a981830bde 0xcec3f388850a59 0x17bc11e82e50f9e) (w 0x8f63e883150f52 0x1f7c2fb8ca50d55 0x54c1a2802b0b1a 0xb9c0c185a70fd2)))) (q (q (q (w 0x17bc3ee823d03c6 0x1afc36c402b8fa2 0x1f9c0a9c7d30ece 0x8f63e8802b0f9a) (w 0x1f9a18fca050f99 0x1f8c0fb848715ca 0x1f3411e831f0402 0x17bc050402b8056)) (q (w 0x30bc1ce8a468143 0x14b211ec5ef0fba 0xd443f3431f8bde 0x1f342f787dd0156) (w 0xc021a8c7d1047a 0x1f3410f87e71416 0x30ba11ec351047a 0x197432c43518aa2))) (q (q (w 0x1f9c0a987d088af 0x14fe18a81538f9a 0x4fa2d3c44502a5 0x289c4cd86e501ee) (w 0x2924117801d02c2 0xde4184875f022e 0xb6c19d82e90616 0x16543e987670c22)) (q (w 0xac11e87e30a8a 0x54c2f7858f05e2 0x1f4429f87a9036e 0x11ba07bc5a70f9e) (w 0xbf42218263047e 0x1f9c07b80ab05fe 0x1f440a985ef0fba 0x28c207bc7e7063e)))))) (q (q (q (q (q (w 0x34408487a9036e 0x1f74239865d091a 0x140c2ef41538bde 0x8fe29b8533083a) (w 0x54a131c1b70dd9 0x98c11f87df095a 0x80c1ca8c2f0b62 0x30a42b285630f9a)) (q (w 0x1f5c2a285950fa6 0x3dc050802b004a 0x1f743e8823d0fc6 0x173404a40a18bde) (w 0x2863f3866f0142 0x1d9c2f782d70779 0x1f8c01587d101ee 0x141458a4153847a))) (q (q (w 0x1f4c38f83ab0cce 0x17443e880a10fd2 0x8f43f180f70b9e 0xa641c3893484c7) (w 0x942f785d104c6 0x3dc11e87e30056 0x1f440a987a9036e 0x6dc1a2837884c7)) (q (w 0x2843f481530f52 0x2ff409f42d78fa2 0x2cd411b81570d7a 0x7ec16b82b70572) (w 0x6dc13185651056 0x1d9c01281530f52 0xac2a285950fa6 0x1fa407b823d0fc6)))) (q (q (q (w 0x1f9c29687d10142 0x16bc52b402b8bde 0x1f743388c2e8143 0x30ba07bc7e70bde) (w 0x1f7407b86850bae 0xac3f386b50bde 0x3de0e285dc8057 0x1f1c45d8b5b1075)) (q (w 0x55e340829082a7 0x2ad20e7c1cf0055 0x13ac015423d81de 0x241c051834684c7) (w 0x233c122882305a6 0x1d0450d802a8523 0x22d446782451046 0x1cc446442458522))) (q (q (w 0xa7a122c8cf048a 0xa7e25a82918366 0x2ce211ac20f0469 0xec41b480fb08ee) (w 0x416082802a85af 0x155a17ec059071d 0x6cc1ac8291135e 0x12d403085af0942)) (q (w 0xbfe21082448523 0xba18fc6bb0e65 0xbe1f883f9075e 0x1a22087c10f0055) (w 0x4c45d43478c12 0xec52085d706d3 0x172c32b864b1346 0x9a43288655068e))))) (q (q (q (q (w 0x72c343852b0d12 0x214a0e5c417037e 0x72c2eb8ac30342 0x172c20b81c90262) (w 0x9a43288655068e 0x86415e41c98d12 0x91430280de8397 0x1a2413481c70392)) (q (w 0x72603981ca838f 0x195411c8183011d 0x1a241a381c70c96 0x1d462c41c7989e) (w 0x52415880de8397 0xa1416085ab049a 0x16411086890c96 0xb940b240df837e))) (q (q (w 0x7240e380df118e 0x86414540df8d12 0x5dc1958c77050e 0x6fe039810101be) (w 0x71e30283271781 0x7263288a690d09 0x86634381c7158e 0x66c19685c50d09)) (q (w 0x864295863f0146 0x3c172880b0ca2 0x37c272810109f2 0x86618b885309e2) (w 0x9140d085ab1459 0x175c27b86850d4e 0x4c427284f9001e 0xa1610c86510caa)))) (q (q (q (w 0x15bc007803301ad 0x16ac02c81cb148e 0x40409881a10442 0xcc5d6852681af) (w 0x13ac31f8177099e 0x195412280d70202 0x35e10c80df0cae 0xcc0e5c5ab0add)) (q (w 0xe742b842198062 0x20bc64742bd8caa 0x2b0c15e83b50772 0x19540bb84cf0656) (w 0x40432a82190ca2 0xb9441080d701be 0x255446340d7850a 0x6fc142882101ae))) (q (q (w 0x88460240d785ca 0x231a10cc6550776 0x13d40078219120e 0x6fc41082d1099e) (w 0x35e06b828505ca 0x1a9430384f5001d 0x138c328864b038e 0x22ec2578cb48433)) (q (w 0x8641228013068a 0x86606b80df0202 0x231a142c2271165 0x241c17a81f70ada) (w 0x187430b82d10caa 0x9140e3869f0d4a 0x192c4108219050a 0x37c08082e50ca2))))))) (q (q (q (q (w 0x7220dfc0d7037e 0x13e400781c70d4e 0x37c0df84e50202 0x161c01d84a88393) (w 0x32d418584b5022a 0x28c13983451032 0x72412281a106a6 0x195c32582d10262)) (q (w 0x13e400780d705ca 0x6fc27b81bf09ca 0x7261108a46837f 0x9140e385ff0d3d) (w 0x13bc0e4800e838f 0x71a0e4c1bf09be 0x6fc27581c90342 0x404328864b0262))) (q (q (w 0xb0c06bc0d701be 0x6fe0b1836e81bf 0x19442af82e50b6d 0xc5c06b80df09ca) (w 0x1a144aa889c81af 0x104c32887d50146 0xbac06b878b082a 0x1f5206fc2e505da)) (q (w 0xbac06b86510476 0x1e3a06fc0df05da 0x37c12283170eca 0x35c3c5871d0706) (w 0x35e17282ed05d6 0x37e337855517f5 0x71e26e84ed1839 0x14a0e4c6cb1091)))) (q (q (q (w 0x13b437040538736 0x2bca139c0df0433 0x32461e8799043e 0x166452583930f16) (w 0x71c00c800f002e 0x185426e84ed0526 0x3341ec84bd0966 0x5e406f847f04e6)) (q (w 0x722142c66f0aaa 0x1554302828509d2 0x37c374865e850b 0xaf425c865e857b) (w 0x9bc66142bd81be 0x286c54b82e506ba 0x23b400b80190cde 0x137427884ed0526))) (w 0xa1404580df057a 0x142c0df0432 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297273313695539206),(2,145658135095417907623300921830533836619780),(3,14942159955973048942596),(4,16980418753),(7,128657491853445),(8,9445791439210440949862),(9,8523620439),(10,139103925723293),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(16,15638241382),(18,3800484196077745479725),(19,999917329072070758),(21,1277980),(22,3726571090403085459461),(23,70126110225840185393356998),(26,70126147119328881762574380),(27,108312969625746),(29,13423403111),(30,255046176679795873351557554192),(33,57181517660167),(34,1144045712696524903),(35,14362927207),(36,15369789542),(37,9076856545638803193958),(39,22065331385368988333826057),(41,31133566489239492303003693),(42,1188989885118226436),(45,1153051260469248096),(46,534852968530387177594783252633),(47,118760746303633),(50,17114718310),(52,1062975420436652134),(53,9335011857087903858753),(55,86321394720812),(57,86321126219820),(59,112710479093804),(60,8449563639598209835060),(61,918813498284212269),(62,129208187396277),(63,5963726652485754801759678535794706),(64,968391031363510374),(65,9335106456322733195308),(66,76473634757987859889086488),(67,9076870068534930620518),(70,118210990202982),(71,9076870068534930358374),(73,139103590695093),(74,140204713132268),(75,11678236816),(77,454917443333496837),(78,837725059920863261),(79,9445804952208547586144),(80,1153052359980875921),(81,17249050677),(83,91882162774890302098808869),(84,3837251568588969656337),(85,959366237305086017),(86,14499631789826468495405),(91,12819243169),(92,2576118579381229308043735678894084),(95,16118613617136147868845635141909053446),(97,14757800630218742456341),(98,314466088864848203829618114566),(99,9076798001594171441248),(100,31435871794170939535073345),(101,46730989215763),(102,5704785945),(105,391830761713639443),(106,3556974611),(107,102816350970009),(110,140202900766822),(111,140204713009248),(114,38386973738388089041428505),(115,3837377677625611460613),(118,1139548707387277336),(120,1071984267951915110),(122,1703885825068828578298268649308164),(123,9445602264932655300652),(124,9408681737044121247788),(129,48967399359645882793426996),(130,117108257234972),(131,463918595274334231),(134,9076843043631986950203),(135,117110136283164),(137,9335106463470297022591),(140,1031441424804110380),(141,69825498177561),(142,125351037141020),(144,47834259308563),(145,47833118294047),(146,10256777031044749778962),(147,9076770979995400216723),(150,86871620378770),(151,117658348617879),(153,609134810942697999217453416507),(155,3557007385),(157,106115624075360),(160,16980599013),(162,486444289992597549),(163,16912687156),(164,11476983911),(165,1157551013483913380),(166,10967327741296256684259799148659867654),(167,5132068674100865874852148170408039),(168,12953493528),(169,1135024766325030974),(171,140754468380716),(175,986394433816969375),(176,19948973277232295430979588),(178,138550545522733),(179,265729972147265555),(182,15638012006),(183,1153052361860161737),(188,1153061709118423142),(189,8523096095),(190,31133492715769044853112836),(191,8818606645949653876780),(193,1908838),(194,139105000063029),(197,53330676432927),(198,1153027619291390103),(199,14499523684191474827270),(202,122609909063777),(207,17044376592404),(208,1026937271796375576),(209,12913288357932669026327),(211,454892702442692633),(214,46732801318917),(215,1139539913710534820),(217,16577650790),(220,1026922973178863641),(221,69827176439839),(222,83571407069208),(223,15704760416),(225,95668317397088),(226,106114550341728),(227,1139539362947268694),(228,1153038065725816916),(229,125909249589412),(231,106113677393948),(232,88520954880096),(233,106113677860960),(234,9445804952206936621100),(235,5940563246247708852321),(236,17114783846),(239,968391031363125350),(241,15235047526),(242,609136625364710828609026965549),(243,1783450743219552262),(244,1783483732595408962),(245,864796143493824639),(246,128654337433645),(247,9224480046622017118371),(248,2550308883),(249,125359560679527),(260,139103590187110),(261,130855172620390),(262,99517749026964),(264,140754468831419),(265,1058471818325942316),(266,1751925545827958790),(267,12148056108),(268,1139539361470873664),(269,15369281580),(270,138550613155986),(273,1148557009039655014),(274,9335083949869669720108),(275,116556756066369),(278,42540468498610611526863063246237769801),(281,77380034168477575533035564),(282,8560320671284668424328),(283,1765436344710070278),(284,11745419366),(285,140204713132076),(286,50033483751453),(287,2150175604651934382631417572229124),(289,21103969149529793234096130698632216582),(290,2080894),(292,77380661420849021798719663),(296,36876222476907902646214701),(299,1825629815405912092242252031639556),(300,61030076661810),(301,1153049061714173996),(302,102816082649132),(303,129204361715756),(304,102815277228076),(305,14294974492),(306,129205167022124),(310,837765199679471661),(311,1053937981793255469),(312,116558433640501),(313,1148557006086078528),(314,135805525598252),(315,9408965480314997956778),(316,140754468774089),(319,1139541012483833908),(320,12953460780),(321,1517738365204692998),(322,77078356052852334094966880),(323,11879563308),(324,139104127639596),(325,792727003912568876),(326,1062946280492531756),(327,8707655929794820931628),(328,968384433689403494),(329,128657490968604),(330,1062946280089681964),(331,7084364974254185283648),(332,97926090784102505085403161),(334,8523309098),(335,968384431071985766),(336,69822948196399),(337,16040943718),(339,7449518127),(340,77379443782593026330927200),(341,124804368728166),(349,1026937276159164516),(351,12953460894),(352,1450142),(353,16912687168),(354,1450028),(355,140754468823084),(356,128657491853511),(363,1031448573777617049),(364,1139513520598712373),(367,314456719431464750174481588230),(368,454910296507981849),(369,549493036313698323),(377,1062960025931481184),(381,9335160512713541959782),(382,896305396557430921),(383,9445858986051112845408),(385,5071211539049734932918414081597588),(386,1769972933713297474),(391,16040452198),(398,7859155248043235221548),(399,3726625148992850468870),(401,110514207400032),(408,9224241334399142150288),(409,1806001730732261442),(414,6420237143906712584237),(420,1139539363954753638),(422,1783460091014545414),(424,125909316837404),(427,314466089565856003826898903046),(428,118210990497894),(429,106115691405456),(436,138552827437153),(437,7969961829224621981798),(443,75566940541932514921898116),(452,69825498669118),(453,59380608049219),(454,108312768168068),(455,109412279795844),(456,116009349562500),(457,124805442584708),(463,9445795942801208647712),(465,9335110974766774091947),(467,3984951630217771130905),(468,963869284827406388),(473,7969952822025367494789),(479,954875284611965060),(480,16118228248874171040719107805424009222),(481,1026937276964839556),(484,179226167279687),(485,140751716917332),(486,179227241136199),(487,1031441426146426982),(488,14362935495),(489,1071980970558169190),(490,1765480877145587718),(492,139098422247448),(493,14610114067294798987270),(494,32039744327097051387052036),(495,17181941995),(496,9224480051020600803506),(499,9445804950009323208909),(500,1139541010738053148),(501,140751716122676),(502,1153051260469248145),(503,9445804948359854268518),(507,495452590638293065),(510,1338770269389075937576639440928772),(511,118479416344720865287602182),(512,262473817026188621641226010630),(514,4021867639112643133484),(515,544517586435401577992574348369483201396754),(516,112710814679172),(519,9445872505653202387046),(520,463922444504809545),(521,120407396073604),(522,129203489095812),(524,77380587633854579246202904),(527,490949539156009030),(529,122609909358689),(531,1148557003401723928),(533,1153052362061488304),(535,105563317854232),(536,116561655931021),(539,3837283095438648811537),(540,1807988108997664309254),(541,729666712316706881),(542,31132275104545097275015172),(543,1031449123533430937),(544,127558718431396),(546,102816485113900),(547,138554169262108),(550,109964115378200),(552,1513254010118275088),(553,7969961830873889448038),(555,9408965501757958013106),(557,14027399264),(558,110514207752337),(559,14026940512),(560,941364485729419361),(563,262468980806378809413255348228),(565,250089580413547524663139344390),(568,14647120165776485146642),(574,9224480046622621261971),(576,9445804952206466089004),(579,129757741351014),(584,477902588271589575270385000452),(586,12147228696),(587,8523522113),(589,6678523085578630799382),(590,1108014716520022118),(592,129207046316134),(595,139103993077862),(597,119311441764448),(600,119311441666144),(601,119311441272928),(603,119311307448416),(604,119311307055200),(606,119310501748832),(607,1139536614101950566),(608,977398781111894113),(609,8559861263434839998489),(610,977397680794959969),(612,1139515171880190122),(613,5704491027),(614,468430992672546863),(619,15368765484),(620,9445872502353324908628),(621,14698586208),(622,16980336736),(623,14698127456),(627,14295867488),(628,16980287584),(630,16980222048),(637,9298140914430640267361),(638,16980484140),(639,1135026966556278881),(643,15906480172),(644,139105065934913),(645,1071974922304405606),(646,963886877013450836),(647,130307497500716),(648,9298226494919463764013),(649,1135036311263821868),(650,69823350677529),(651,12913288357932669026334),(652,12913288357382577635358),(653,122610245099616),(654,140202699612256),(655,140202699579488),(656,140202699120736),(660,1004422578033639521),(661,1144036915529629793),(668,14967054432),(669,14966988896),(670,14966595680),(672,15369535532),(678,141304358510688),(679,8191322758109136601190),(681,9224480048271284723875),(682,17249050720),(685,12483289155),(688,9445602257234597961874),(691,130307900350508),(698,74356907868122320454705304),(699,1153052362329079852),(700,1144030865664778292),(701,262470491963644302907209203716),(702,311992929976338370547667189790),(703,1153060608398721068),(706,140754468945964),(708,1139536614034833510),(709,21763063050494030152540164),(710,1108016365787439206),(711,99516742271020),(712,1108014716520284262),(713,9335110950024809381932),(715,486445391383535689),(718,163421989087109479419942584324),(719,1071982619825324134),(720,626472017155182905445623824486),(721,1139538264443166822),(722,1463728159052103746),(730,98960341893144),(732,125908377215139),(734,131403116462125),(739,8707894644215712358444),(740,8707921676259642097760),(745,3984965149814423920645),(748,17248559200),(749,1139541013222342803),(750,1153027620230922284),(753,1058471817587605548),(754,1153047412648312876),(756,1126004372997955628),(757,15906586668),(758,14647120164676905934871),(760,8043699253276222578732),(761,1062946279619862572),(762,77380587633854029826261036),(765,1058473471150161964),(766,5704687621),(767,17249067104),(768,65289853518002668224421924),(769,1648386740300103726),(770,140200551866512),(774,70125667436400930001584260),(777,139103590694956),(778,9445881521098123182152),(785,4362559536),(786,8560320698775345209508),(795,633897239908289924001361887329),(796,954878033189175392),(797,1148555358362910816),(798,8634121187518869840077),(802,139104798384172),(803,1153061707574919358),(813,8449581680389965390002),(815,1139539362813050964),(816,7969961829224554684475),(821,481919248948936746),(829,1053962173263577153),(830,1130529414847176891),(832,140754468429868),(836,95668317429913),(840,1139539361471127648),(843,172881056208407446277950043467337009512452),(848,1153061708313116862),(849,463918595274424345),(852,1058448728246173840),(853,9224389968582357172326),(854,1153052362061512862),(856,1153060609606721580),(857,9445732883614561083488),(859,633902378359559146783848513633),(860,247607956756579826726766428164),(862,14499438098204019703812),(863,139100770705452),(864,14647012050793696116740),(865,14794586003383372529668),(866,141304358666324),(867,1139541012484096084),(868,15089733908562725355524),(872,8707894651364685422636),(873,3579051173861843435524),(874,9335119974269178806296),(875,1153051260939214892),(877,986407080079990886),(878,954873082366459969),(879,3837359656632313913361),(881,138552693424193),(883,60480052568134),(885,125909316288644),(887,905332389907382430),(889,67076786659347),(893,1031448573777617060),(894,9445732875368223940704),(895,3252517),(897,38387896264766051968630826),(898,55531042086932),(903,314456719431451236076594831366),(904,2150123604822501335320604474130436),(908,495452590436966473),(909,43827361287581155373293572),(912,3252549),(914,3252551),(915,1153052362329948318),(917,4362469423),(918,2211032737889233837254991509766148),(921,59380406591561),(922,972888033585070176),(927,311992325771710000214114377734),(929,53330676506653),(932,140754468831358),(933,9445602263283522601104),(935,8523726907),(940,1004359347591594057),(946,571993440922279942),(948,963859390498111574),(953,125907236061286),(956,1026937271796539457),(957,954852191243370580),(963,69825498456093),(965,810737003167514676),(967,864780198695960640),(971,292768063659679761),(972,139104127500388),(989,15906676780),(1002,138549337931908),(1010,9445872513890881675300),(1017,1053962173800874068),(1019,454910295165779973),(1020,540388671385284996306840201641253796888580),(1031,4161183766),(1034,14698586140),(1045,3984965150914137309189),(1049,119989614136321549866778630),(1056,1130522268021588116),(1071,135802438246554),(1078,7416383839136856023180),(1079,1062977069368344687),(1081,454892702778204165),(1088,3984960646213118894125),(1090,53330676531225),(1102,1139541013557887076),(1106,75566940577960761782386868),(1134,69825498669088),(1135,3959857172),(1141,140754468774052),(1143,3557064724),(1145,16980598910),(1146,434196),(1149,3959857188),(1151,905320293131681831),(1152,436895895246807060),(1153,53330676531229),(1154,6644285478),(1160,75318694191126),(1161,5839167508),(1167,53332622712861),(1172,8523595835),(1173,1153052362061512897),(1178,56631627382820),(1180,10268180532),(1181,11878793260),(1184,574473094970082794893888233608),(1187,16845856894),(1188,4161183782),(1189,1139539362880946240),(1191,1139515171880190106),(1193,8412580045369423429668),(1194,6778429485),(1201,12080128025),(1203,53330676416541),(1205,842270997188452415),(1210,29139474128901),(1215,140204713017537),(1219,8523309078),(1221,1157564206682996820),(1227,70124191539250145991589913),(1232,59380540940324),(1235,8449581680390569140357),(1237,129208187396292),(1238,486445941139087405),(1239,74357018553099709329178777),(1244,1044961022799683717),(1247,46732801245209),(1254,1153051262549885121),(1255,382835108740366361),(1256,13221142548),(1259,55531042054164),(1260,122602056712224),(1262,454910296507981853),(1263,16912916504),(1264,3800295016303744548899),(1265,5839167556),(1266,35738288889881),(1269,35738087735334),(1270,4362559520),(1271,4362559526),(1273,55529297059885),(1277,463926292795432998),(1278,47832916967449),(1279,1139539362880618520),(1282,434212),(1283,8255086612),(1289,29140413816857),(1290,3557081110),(1291,486444289992597540),(1292,5704687636),(1293,5704687645),(1298,12819161138),(1299,14351864145614343290884),(1305,5704687641),(1310,47834460635158),(1311,62870636594534725597626501),(1312,9076798001594171441305),(1314,129208187396260),(1315,15772459172),(1321,1108005919353659590),(1323,9445804950007443751057),(1324,9076798002144061104275),(1325,8560262142083443769353),(1331,55531042054180),(1334,436896996167753753),(1337,1004359347591520278),(1340,9408965512754617630815),(1345,1819510327638024226),(1346,2251600032976984778332598683672619),(1352,46732801359897),(1354,1053962173263904832),(1355,1053962173263806516),(1356,5704687635),(1357,1139541012483932224),(1358,139104127500332),(1365,9335119980317432512564),(1366,10256777042040805589010),(1367,139105000063169),(1368,47834460299289),(1369,1053962173263970376),(1370,6107602964),(1375,1926992330709070757955680631570436),(1377,130307497607301),(1379,141304223744064),(1393,1139548708125704244),(1396,1139541009933041716),(1397,138554170360012),(1398,3959676953),(1400,15906676954),(1401,8707894651364618567812),(1405,696387),(1414,47833453936665),(1415,486445941139349572),(1419,1022435876964696212),(1422,959369537115160729),(1423,1769950940862922756),(1428,1130522268021514388),(1430,38387305919409498479984711),(1432,1126004372997906579),(1435,6510092319),(1443,436896994557108244),(1444,69825498636368),(1445,140754468831467),(1446,140754468831443),(1449,896319142197739652),(1454,51682885673030),(1464,1112507869512106132),(1466,982944339723124794798035222532),(1469,16845996219),(1470,463918595274227737),(1476,1153052360450842800),(1492,14610258190179724689414),(1500,1139515171880214682),(1503,982944340424173133789904551940),(1507,3837359656632179630088),(1511,454910296507785241),(1517,3837377684774920298501),(1522,463926292661215268),(1523,9224435015574619676847),(1524,1112518866104737967),(1527,8707894644217054699668),(1529,1053968221517553861),(1533,140754468946155),(1535,986392784549593245),(1537,1153052362329686181),(1546,486444290798067732),(1547,9445881513402414268592),(1549,46734747541529),(1550,1053962173935091798),(1551,8523309094),(1552,140754468946125),(1559,15705219100),(1566,1053967671761666148),(1568,1053962173263577112),(1569,12818325536),(1572,1148522371134759059),(1575,139103925674117),(1577,79792941346134117385961476),(1578,968376734759198867),(1583,1134996177076560021),(1595,6899798442230055862412),(1600,864790645331607616),(1602,47833453600787),(1603,14026547232),(1604,53332622581777),(1610,71335183677961896250147016),(1613,2285845),(1632,8191327264457341788313),(1637,1220661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6404985451879 0x12f450d8615152e 0x13a40e387f30cf6 0x37c26e84ed0526) (w 0x9cc337855502f2 0x18ec35086470bee 0x9ce3378555050a 0x9ca029c0531879)) (q (w 0xe3c06e42738a72 0x6400780170726 0x19bc2aa81790a3a 0x30f206ec5e701be) (w 0x179c2f080df09ba 0x3742e689a1050b 0x19ec1c78322857b 0xb4600c800f002e))) (q (q (w 0x1852175c0df09ba 0x147427083eb0b2e 0x1dea193c66f0aaa 0x5c559806b0b2e) (w 0xbac1938019001e 0x173406f82bd0402 0x37414284fd0bce 0x30f2035c0df0432)) (q (w 0x1664116861f0ad6 0xaa40e18ab30036 0x1a6c24f860f038e 0xe4454a867b04e6) (w 0x5c1c78393071a 0x13a43f9800f0032 0x5e406f84dd00d6 0x14a06ec66f0aaa)))) (q (q (q (w 0x3c00b83930126 0x286c54b81570032 0x14e2aa87f30526 0x71c02982d11565) (w 0x15540bc80dd0cba 0x137433784e9152a 0x1a64393405381be 0x14ec03585210aaa)) (q (w 0x92431840dd80a6 0x11943ac41798c1e 0x13a43f9851f183a 0x3740bc805d1566) (w 0x14ec2aa866f00d6 0xe341c780530a42 0x19ec00b8019001e 0x37c26e8273152a))) (q (q (w 0x14e276806b0446 0xc5c029405d92fe 0x3760718a1880d7 0xa4c06e8311152d) (w 0x109c26e84e90cbe 0x179c02980df00d6 0x255413f405380ba 0x17627e889d0622)) (q (w 0x13a432f8bcf1879 0x16c55980090526 0xc5c1ec85550596 0x95434b405d80ba) (w 0x1ae1a782db053a 0x2ad202ec4ed00b9 0x173c2b240dd81c6 0x15541ef40df8a8e))))) (q (q (q (q (w 0x1a4202ec05d02f3 0x14c122805d02f2 0x158c101872c80a7 0x20fc2a2859512a6) (w 0x6cc1e8405d8eee 0x70e0c1863482f3 0x15ea029c4dd00a5 0xe9a0e3c25304aa)) (q (w 0x38440b42198b9a 0x1b8c429422381c6 0x9260708262845b 0x237a07bc25d01ed) (w 0x19a4099425385be 0x2232099c6490ca6 0x6fc015425580a6 0x9ce272802a837f))) (q (q (w 0xa16258851b0035 0x18aa141c28308a1 0x1e6434242938c6e 0xb4625d8452857b) (w 0x91216fc2870be5 0x112452d42eb8a3e 0x140408a8535027a 0x5b4013835906d6)) (q (w 0xc62193c4ad08e6 0xcae098836d05e2 0x6f2196c5ff0489 0x262c4594347862a) (w 0xd4e1b6831b0392 0x22cc0518347102d 0x22141b6831b0392 0x44a18dc33f06a6)))) (q (q (q (w 0x44e27284f9148e 0x6f219fc7870055 0xd1e1a28315110a 0x13640d080e50be9) (w 0xcfc1a388170146 0xc6c418867510c6 0x174c58f40e59166 0x14a18dc309120a)) (q (w 0x22ca072c8b301ca 0x97413b433f8d7e 0x9de02988b284bb 0xf6a19fc33f102d) (w 0x5241474353977e 0x3ac1a9833e86bb 0x2cdc47a8a0501b2 0x9dc40b802b12ce))) (q (q (w 0x22ca19fc78d10c6 0xb6640b833f05b2 0x39419fc6a70489 0xb6645982d90796) (w 0x72407286c50489 0x28fa072c2d906da 0x25c143815d09f6 0x1a240398c7702ee)) (q (w 0x313c14482de82bb 0x1eb4080807318ee 0xfb20bbc0e5019a 0x2044353827f0582) (w 0x7dc110881d14ce 0x4920e4c0e51042 0x62c18580f31936 0x278c241864108d2)))))) (q (q (q (q (q (w 0x72401c83950912 0x58c19c860500ae 0x40463b84e5003a 0x208407280cd0f5a) (w 0x206423184568073 0x1ada02bc9e30906 0xe426485bd0d4e 0x35c272800d0a12)) (q (w 0x1eb40808c7702ee 0xe641080e5019a 0x29140a58629147d 0x189c51f40f38aa2) (w 0x3cc01b856b0c52 0x340058689012e 0x9a4264400d8aa2 0x2a5c2a8800d17ce))) (q (q (w 0x1de42f084f90d0a 0x142463b8039048a 0x1eb406b810109ca 0x3641080e5019a) (w 0x253c26481590d51 0x6bc0d082450c0a 0xc40368033152e 0x2084272800d00ea)) (q (w 0x39406687ad01ae 0x1a9c13f8c16801b 0x15641c94031882e 0xe619a85cb02b6) (w 0x2cc05880311041 0x3340d08245012e 0x139454b403181ca 0x25c03888210062)))) (q (q (q (w 0x5613580148063 0x91c2b5406d9042 0x20644f18395035e 0x139462a85db0aa2) (w 0x34036878b04de 0x208407280cd0f5a 0x1b40b8833480db 0x142404b806f0062)) (q (w 0x3343d680d71042 0x17c43c5403181ca 0x13e403d826109ca 0x3124133878a80db) (w 0x22c03640718992 0xc4044806c80eb 0xc6006882100ea 0x132462480150f15))) (q (q (w 0x35c0d08245001a 0x208407280cd0f5a 0x1b627c8820802b 0x40a03ac5d71041) (w 0xe203dc32904d6 0x3340d082450c0e 0x2a5c03d807501ca 0x1394006850900da)) (q (w 0x1eb406b80310d12 0x39406680151042 0x541b28070802b 0x35c41081a1048a) (w 0x3407280cd0f5a 0x2ffc1348a96802b 0xe454b406d8992 0xab415984e50bc2))))) (q (q (q (q (w 0x3343d680d700da 0x3252036c50909f2 0x1874310809710da 0x1ec19a80390326) (w 0xe62a8868901ae 0xe42648b310679 0x1a1427c80d715e6 0x139454b8aab0aa2)) (q (w 0x17c42f1403989f2 0x139454b80390b26 0xc400a84f900da 0x142406687ad001a) (w 0x252006c0e51042 0x394284857915d2 0x8ea00ac8210aba 0x91441080318a12))) (q (q (w 0x39406680150342 0x192c1d080568073 0x1cdc34f864708a2 0xce40c482150d4e) (w 0x240c18f82b9056e 0x2074122803912ce 0x14dc28080150342 0x3401581b1123e)) (q (w 0x2084284876f019a 0xadc05f400d81ca 0x203431182db0676 0x20244f681b10ede) (w 0x44a00ac0e5001a 0x8ec122877900f2 0x202400a87430056 0xdb44108509001a)))) (q (q (q (w 0x29c03f400d81ca 0x1bd438987070676 0x1e840fe8833000e 0x7744f5401590ee) (w 0x91200ac0150d72 0xd4c3954039892e 0x1f5202bca050782 0x251c07c825d02ba)) (q (w 0x98462f80d7048a 0x1f1c50d802b044e 0x52036c0e5019a 0xb5447d8a990bfa) (w 0x3450d806d1076 0x5643b87a101ca 0x6b454c8b3700ad 0x1e8443b801500af))) (q (q (w 0xe200ac0e5001a 0xc607280150062 0xe601f80411429 0xc457d80e500ae) (w 0xbd2006c0e5001a 0xc60d68a99177e 0xa2a01fc40d0c79 0x159c33d404184ca)) (q (w 0x1b041ed40578a1e 0x1c653c824480db 0x39409880570da1 0x10fc16b4057819a) (w 0x1e6029885280eb 0x39203dc0e51091 0x1de4072407f844e 0x2563dd82748117))))))) (q (q (q (q (q (q (w 0x1f2053c2c50bc9 0x84008407d8b56 0x2c616582f28023 0x282041c40d0105) (w 0x19fc23e40a1859a 0x35e3258574817f 0xfba079c4bd0551 0x152c12840f98092)) (q (w 0xf615c803c8203 0x20aa081c675029d 0x2bec23341138a8a 0x52e1c2823e824b) (w 0x912001c0030009 0x19dc12240058cba 0x57633c8244829f 0x9120b8c1d90489))) (q (q (w 0x19412241778d5e 0x62e303824480cb 0x9120c9c60f0489 0x149412241a186be) (w 0x6be2918244835b 0x9120e4c3610489 0xd9c12241d986c6 0x89e1b28244842b)) (q (w 0x91211dc54d0489 0x1a84122423f8a42 0x94634e8244848f 0x91212ec69f0489) (w 0x1a9412242618d36 0x1163438044848b 0xaa134c6870a55 0x564015415b82b6)))) (q (q (q (w 0x9ae27c802a82b3 0xaa03bc0770055 0x13dc01540fd81fa 0x7360e6802a84df) (w 0xaa085c10b0055 0x5d4015407380e6 0x5ce0b9802a82eb 0xaa037c06f0055)) (q (w 0x137c01541c18382 0x9d60b184fe8057 0x1920b1c16303ad 0x9420ebc5f707ee) (w 0xb045c442a98326 0xb360c180868567 0x2a5216ac9fd1095 0x3f43c742d784e6))) (q (q (w 0x9ac16b40fd8216 0xb5e0cc82688217 0x27cc41242d9894a 0x664270826885bf) (w 0x27a0ccc1df004e 0x4542a7409f82da 0x19410542698a02 0xc9455f869485e7)) (q (w 0x5b452b43258cd2 0x7dc14082948653 0x10d41358a6708d6 0x207413f83358836) (w 0x203440b8a971022 0x2774135433d8ede 0xa0421481c286bf 0x2ce05984608387))))) (q (q (q (q (w 0x80427e857f052a 0x60c1658a6703ee 0xd7e02986b506be 0x30f41b0ca1b04d5) (w 0x70a1afc58906be 0x1fcc45786c712aa 0x1ad42c4833d06be 0x2acc1b088828387)) (q (w 0x70e2c4833d0386 0x70a19ec1831399 0x9ca0e1c4a70622 0x1e0418b87b706ae) (w 0x70c441805310ae 0xd7c188881086bf 0x38c18885b486bf 0xfac0e1827306da))) (q (q (w 0x275c40e43618d6a 0x1ad41f585890622 0x2aba1b0c36106be 0x9ca1b1c1c30ce6) (w 0x51445743659436 0xd8c2e684fd06ca 0x16240e1835f06c2 0x19d40dc80ec828b)) (q (w 0x1a142e68a168387 0x157435a83170386 0x1f0a0e1c26f0402 0x129c1a48137062e) (w 0x168c151829286bf 0x14c1a485e10042 0x11fc1af811c8547 0x47635a82a3028a)))) (q (q (q (w 0x70c13781370899 0x310208ec145023a 0x30bc2708137062e 0x47434082c70106) (w 0x1092041c6b5028a 0x19e2e880670732 0x1384571827f0d09 0x20c188811d89e6)) (q (w 0x3072041c6b5028a 0xb442b041458026 0x4c165876903be 0x19c400b800f0032) (w 0x20c27984e100a6 0xb5c01341c38d6a 0x175c0a2802783be 0x138427981c30d0a))) (q (q (w 0x70e04180530d6a 0xe020a2c14500a5 0x1584254819b0322 0x1174165829f012e) (w 0x5140d983d3061e 0xaac1c7838d0812 0x20c35a8391082a 0xa7e2f3833c828b)) (q (w 0xa7c00742c788aa 0xa7e0b686b5081e 0xa7c22a83df001d 0x51604186b5028a) (w 0x1ad41ef82c70031 0xb1c00b429f8106 0x51404186b507be 0xf0c3774145853e)))))) (q (q (q (q (q (w 0x4ae2b0800b0256 0xbc18b84c10a9e 0x3c4187861b0c32 0x20c13c816d00a6) (w 0x1344342840b0386 0x51435a8673099e 0x294c25a812a805f 0x4ba078c2cb0816)) (q (w 0x25a044c089062e 0xb2c0788089031a 0x6ac04287ae8113 0x13041fc84490a6e) (w 0x14c0af83170482 0x13f420b81ed04e6 0x3c635a86730d0a 0x25c02f83170981))) (q (q (w 0x8e404484a901e2 0x20c13c816d00a6 0x1ad426784d10386 0x7ba017c02f028a) (w 0x286c40c405f83c6 0xc44044c0131156 0x9cc0d981c300a6 0x9ca017c145005e)) (q (w 0x70c02983110112 0x20c0178359028a 0x179c22c8630805f 0x5c15582cc8107) (w 0x20c253800f0592 0x76415f81c9012e 0x1940b888f304a2 0x98426786b5005e)))) (q (q (q (w 0xbc032817111e6 0xb2404340838d6a 0x19340ae814f0113 0x43c18040f182e2) (w 0x4be33d8a948257 0x2220a2c193048d 0xcb407882ff02e2 0x14ec0cd86ac8113)) (q (w 0x60c0b8826104a2 0x116c2ec892a82bf 0x72404b418d8b5e 0x33442941c383b2) (w 0x136c11641ed885e 0x16fc2198053025e 0x22ca0f7c311062a 0x8e626d802b1436))) (q (q (w 0x176429e81450389 0xbac00280c6828b 0x1b042368120818f 0xa9430182030eaa) (w 0xf1c38c89a103ba 0x151406388bb13f6 0x21dc446815f0076 0xcb42e680530f42)) (q (w 0x14442d885c30b7e 0x14c46380530866 0x982090c4db0bd6 0x22ca120c2eb000a) (w 0x9e644688c70e66 0x48602985cd0242 0x8e657882391041 0xa7e090805303de))))) (q (q (q (q (w 0x14c57884db1165 0x9642be42ab8242 0x28f438c8187020e 0x36c208839702fa) (w 0x11944f183c70052 0x21dc44688bb1226 0xac17f82410f42 0xcb402984c709a6)) (q (w 0x2baa06dc2ab053e 0x10cc06d810780a6 0x4b206dc1210baa 0x12a42598247032e) (w 0xb241758005093e 0x70c0974121802e 0x14e425e80b5048e 0x18cc1c683f107ea))) (q (q (w 0x2b0c1648019002e 0xcb421985d50b52 0x4ba05ac0db08b6 0x18cc1f88281097a) (w 0x3c1c682c908b6 0x14442d78019002e 0x2d406d832d0866 0x7240a2401780a6)) (q (w 0x16bc06d40b5838a 0x6c25b822c825b 0xacc11f8247016e 0xc8c029845b065a) (w 0x116c1968633008e 0x170c196815f01b6 0x70c11f8246816f 0x18cc05b82cf057e)))) (q (q (q (w 0x116c1968017025a 0x63406d401781b6 0x4b60d48262816f 0xfca0a2c0531175) (w 0x116c25e801b0286 0x1ec4f18395045a 0xbfc0238145016e 0x5c26784d309b6)) (q (w 0x5e06d832d00a6 0x193c0ae814f0241 0xcb421980170482 0x16fc2198106802f) (w 0x119460d401b802e 0x22ec41087c7016f 0xfac09b87bc820f 0x214c05a8285020e))) (q (q (w 0x136c02981ef08b6 0x6c26780f30056 0xcb400b819301b6 0x133c26d80f30dc6) (w 0x36c00b81930036 0x39200bc053065a 0x208200dc1bd019a 0x22cc0f683111436)) (q (w 0xac26d801700a6 0x214c1888238816b 0x1734029827900fe 0x1bf206dc4db002e) (w 0x14c42980db03a6 0x5c26d807f099e 0x176442940b5816a 0x14c26d807f016a)))))))) (q (q (q (q (q (q (q (w 0x5e424e40b5802e 0x7d206dc1830416 0x123408480ab01ae 0xdca06bc4ab08e6) (w 0xf7420887190d1e 0x2082072c545007a 0x39444088bb01ae 0x7dc0fd83950732)) (q (w 0x15144d081130ac6 0x16c43d080db0076 0x35e029888d0b36 0x1e5c15b817b046d) (w 0xd1418d837306ea 0x1e8442980d70456 0x14c446859b10ee 0xc444d6882081af))) (q (q (w 0x9e42cd826301ae 0x17ac00b85cd111a 0x17042df8af1118e 0x10cc05a8aeb0b8a) (w 0x16fc0c640d780a6 0x14c21980b515d6 0xc540b240d781ae 0x2bc4463805301b7)) (q (w 0x39602980b50bd6 0x98c0728515085d 0x2bc406b88530116 0x2d60298017016a) (w 0x98a06bc1a913bd 0x35c18a87c7036e 0xa6206bc34506ea 0x39649a89a10ba2)))) (q (q (q (w 0x13a06bc0d70115 0x2ac09f813903b6 0x1804193404f81a2 0x17a40554107895a) (w 0x9e36d80268213 0x10ba0a1c2e70419 0xd1c029415f862a 0x42422240d781ae)) (q (w 0x5e648180528213 0x22c1a2890304dd 0x1d94410417b80a6 0x35c0bd87a110ee) (w 0x2f1c1cc840682f7 0x10f402882490712 0x123c169854517b6 0x6d4227853682fb))) (q (q (w 0x3840be83d504c6 0x47c05483d482fb 0x5f445d89fd078e 0x35441986c30d7a) (w 0x2f6c45988770f42 0xbd40fe88f50a8a 0x1f1a0bec8c705a6 0x214c0be8187862e)) (q (w 0x5ec161417d82f6 0x28540038a82831b 0x47c43981fd06aa 0x3541698a0513fa) (w 0x231c43b87a11176 0x1e0be818d0f8e 0x1a4c1f286650801 0xc2c1c482a5026a))))) (q (q (q (q (w 0x46c1ea83fd1292 0xbdc07082630dbe 0x1b2439483cd0d7a 0x6343e380d503fa) (w 0x1e8446382051166 0x5f4003848f10ee 0x61a003c2d305ea 0x5ec429800705c2)) (q (w 0x2a440c34007918e 0xbb40ad833081ab 0x1cc1ad85e90faa 0x994223413580de) (w 0x12b459481350516 0x20ec13180131176 0xb0c3e380e10e1e 0xbdc06880d51166))) (q (q (w 0x7dc44688770f42 0xb4c42982010502 0x231c0bd8007140a 0x3561a886fa800f) (w 0x4d6032817704a1 0x5f6043824107a1 0x54c41d833b10a5 0x636032825082a7)) (q (w 0x4ba0dec3c90dcd 0x8a40e541c58316 0x9420e4c6550776 0x192c13685bd055a) (w 0x72e17382e50ca2 0x33403d81b70259 0x74e1ba812d86da 0x74c0f6c33b1075)))) (q (q (q (w 0x1a120e9c96305ca 0x35c0078289067e 0x19440e984f309c2 0x10ec1b680cd00f6) (w 0x4c44b182e705d2 0x136c3a1883a83a7 0xeec02b8225102a 0x10ec172865503a6)) (q (w 0x258c09882e705d2 0x15e1b680cd00f6 0xb9c17481c90875 0x4c41b680cd00f6) (w 0x310c12841c992c6 0x194432586830b7e 0x172c19f81ca83a7 0x35c00781d30316))) (q (q (w 0x194432a84f309c2 0x4c417382e90876 0xdb4066807b12c6 0x3e0e48057025a) (w 0x4b400781ed06e9 0x532007c96305ca 0x15e1a5834d16ea 0x15ec388866d0641)) (q (w 0x19e225806681af 0x7b41a289470bd1 0x322421c412d8672 0x104617414d86f6) (w 0x6c409687d500e6 0x6b40fb814d050e 0x290450281270a02 0xc5400a8821095e)))))) (q (q (q (q (q (w 0x143d081ed0686 0x10da020c17b1176 0x3d40f38967089e 0x28145ed88f51066) (w 0xc5424c882108da 0xf1c1a18307045e 0x4c4020873f13f6 0x15740bd88770f42)) (q (w 0x13341eb803b004a 0x422020c5950a8a 0x4b60f68109928e 0x1f1c371832b1042) (w 0x5ec19c80250082 0x3c24d40418aba 0x6b61958821036e 0x4e42e780290295))) (q (q (w 0x87c46389a1126a 0x22ec08f81ad03ee 0x20840db80cd000a 0x7cc19740298656) (w 0x87410f84770cb2 0x5842c5813c8297 0x1c8407281fb0406 0x6b606682b907b6)) (q (w 0x3c0d689670255 0x16f412241ad836e 0x9d426a84cf066e 0x16e42d6844101aa) (w 0xa40a581ad118e 0xd0c1a089470212 0xcac41081ed068a 0x1e843e386e3001e)))) (q (q (q (w 0xa6446833910ee 0x356259823f1981 0x1940e180f10269 0x6ec121414b82e2) (w 0x6ee19f8156835b 0x4220e4c3150575 0x2fea084c339068a 0x13842798c3d067e)) (q (w 0x724463817b11e6 0x73404b41c986da 0x10ac22f814a8397 0xc320e9c0650c66) (w 0x56404b41ef823e 0x140ca41598662 0x6564a3824704a2 0x7260e48311109d))) (q (q (w 0x20720f9c6730d09 0x30f413581c91436 0x13cc61e41f583e6 0x2d2c0fa88af03e6) (w 0x7d611789e083e7 0x1f0c0e48a331039 0x13843cc420d862e 0x1ad410688af03e6)) (q (w 0x364075835283e7 0x447a8a050686 0x23cc27082bc81d7 0x724029800d02f6) (w 0x207405181f3109e 0x8ec0e941c98392 0x231a0e9c2cb0306 0x8fc07941c98392))))) (q (q (q (q (w 0xca4215814a81e7 0xaa20a5c17702da 0xbfa0b6c947044e 0xf643e341f382ba) (w 0x24604880f2841b 0x3ce0a7818b0481 0x139c07984db025d 0x8de4a381ec8453)) (q (w 0x8ca0eac01703a9 0x128c2f581210252 0x14120864f02ba 0x48607984b305d6) (w 0x19ea094c5bb0c05 0x15da0a7c15d029e 0x29cc105423380ca 0x47c19c822b048e))) (q (q (w 0x7be16989fd03de 0x116c03280910565 0x15dc0f985ea8417 0x22342cd81d70192) (w 0xb1400b805a8193 0x1ec45d80c9002f 0x7ce066820c8193 0xcb4064423980f6)) (q (w 0x7460e886b28193 0x19404b803b01a9 0x5c09081d10326 0x32419684b305d6) (w 0x1e411c81c900f2 0x356196820a8193 0x7cc06480db0391 0x15ea064c07900f6)))) (q (q (q (w 0x14c06441d1845e 0xc7408486a28193 0x164421583e083e7 0xbfc0b880650306) (w 0x8e613180c88417 0x91c11f853b03a9 0x117c0ea423f865a 0x8fc1138215012e)) (q (w 0x4a433541d5865a 0x151411887190c06 0x7b44f7822b05e6 0x1b243ad81d51076) (w 0x7f410282f701b2 0x22ec1e881d7140a 0x22343d0887705a6 0x48401d80648253))) (q (q (w 0xcb400b8129018e 0x1e40e488210472 0x25540e441218192 0x7240b281208253) (w 0x27a090c7c7062a 0x27e1968065016a 0x8a445d81f302a5 0xcac410888d065a)) (q (w 0x4240f641d58262 0x75419680168213 0x5e03c81210192 0xcb415a803d0415) (w 0x91c5398170807b 0xf41b8833904a2 0xf440eb8153128e 0xcb40078131111a))))))) (q (q (q (q (q (q (w 0xfe201ec8bb023e 0x116c04f80471222 0x47c01e84b70b5e 0x6a419682291176) (w 0x72406480170472 0x14c03c81210262 0xf60e78380802f 0x2baa023c09d1011)) (q (w 0x92c079825b0056 0x117c4fe80bb1176 0xc5c3e3823b00de 0xce4188882105a6) (w 0x5c1be837f0386 0x2764f9883a8057 0x68404e81b90055 0x1f1c18888210392))) (q (q (w 0xf2015c017062e 0xac09b82cb0476 0xc4418b88210f8e 0x1a1200bc053002e) (w 0xae4798ac707d2 0x2a7201ec00504a1 0xf4a04ec68504e6 0x5c40c6409f80ca)) (q (w 0x2ec21182608177 0x138454d40c980ca 0x62414141218d0a 0x5e41d0891f0a6e) (w 0xadc15c831f161e 0x212a0a9c1b112ce 0xa5c18041898522 0x38c48041438286)))) (q (q (q (w 0xbf4126418d8356 0x2f40f8822b05e6 0x7560b880650b1a 0x214c00b83150029) (w 0x85c58e40158f8e 0x7f40ea80f483af 0xbdc50281f7040a 0x1f1c43b87a10306)) (q (w 0x23fa0eac2d308fe 0x3d444681f100c2 0x7dc10281fd0082 0x75450288f50002) (w 0x21dc3d083151042 0x3d6162847f0f8e 0xd0c4a380710299 0x414d833903da))) (q (q (w 0x6c443b87a112ce 0x1c6032814702e2 0x160424982590c05 0x8ac50a8aad0b06) (w 0x1bc403085af049a 0x1b04361888d0eaa 0x7f406c83410082 0x23d400081f7040a)) (q (w 0x21dc3d082d3140a 0x1062ca85450f8e 0x20ec02081d71041 0x1f1c07a80710e86) (w 0x5c0e48015058a 0x4241ba401590a6 0x1ec1958821036e 0x5c4298015019a))))) (q (q (q (q (w 0x1061d08b0e802b 0x5456384fd0e91 0xcfc358800c80e3 0x5447980710376) (w 0x6244214015802e 0x72406d801480e3 0x12b4040848c81b3 0x56c10e408188e6)) (q (w 0xdd40f6830112d6 0x208408781b7001e 0xa41ba40db8656 0x1f1c06d86e28053) (w 0x36600b885301b2 0x36400b826f0019 0x23cc3f240db862a 0xb7a07ac33f0402))) (q (q (w 0x9840cd8097044e 0x5c403280bb0142 0x23cc533884301ea 0x202c06c833f0402) (w 0x1ec0e4801501b6 0x36e18a80d904de 0x1a1413985d7025d 0x364479833f1842)) (q (w 0x255408e40d981b6 0x340e48015067e 0x540e48165002e 0x16542e6815281b7) (w 0xad422480bb0c6a 0xdd41bd85370672 0x23cc0d880cd0ec6 0x30403640cd867e)))) (q (q (q (w 0x5ac021838b0302 0x7ec101827b02d2 0x15140d883751342 0x1b60d8837b0b2a) (w 0x66c04084e10a51 0x2ec2c682610156 0x23cc2d7817100ca 0x13cc0e24081867e)) (q (w 0x173415a84e10c5a 0x1ec040806d06f6 0x6c419f8315019a 0xc5406d40818b5e) (w 0x6c41eb80288183 0x140411b82448053 0x6c448185330672 0xa403280cd82e2))) (q (q (w 0x36400a80810182 0xa600b81c901b6 0x36405d833902f1 0x2ea2040c33f11e6) (w 0x11fc13e80e50e42 0x1b743db837b06ea 0x204012806d0f02 0x72406c80150362)) (q (w 0x1b60608029002e 0x9403280250199 0x540e4806d111a 0x96014801701b2) (w 0x5401289551015 0x14c2014c3150392 0x1d1402a8519014a 0x8bc00140558d9e)))))) (q (q (q (q (q (w 0x15435e830503f6 0x132c2428ab50c82 0xe841d2813f033e 0x6ac41f8ab10912) (w 0x5c07187770b2a 0x3641eb80290f62 0xe01281c9002a 0xc036c12100f5)) (q (w 0x214c01288f3067e 0xb6c16a4003804a 0x89c15888250a16 0x98419c819b012e) (w 0x23cc19f80bb0142 0xc429806502e2 0xe01280290f62 0x722014c2e70719))) (q (q (w 0x1ddc06c8015063e 0x1b401280031086 0x214c01288f3067e 0x5618b8003804a) (w 0x72a012c11d102d 0x5b41c0825d0322 0x1b60bb89470342 0x206342827304fd)) (q (w 0x202052c18b152d 0x3064aa88f30d6a 0x29631684e10149 0x35c0b4806300ad) (w 0x2a5c2d881670e22 0xb6c406876f09c2 0x67c35e805480af 0x2ac42658ab5027e)))) (q (q (q (w 0x4741f58223179e 0x1ad44d081fb0406 0x1eb40d5880d0ede 0xc00a80c112aa) (w 0x152031c1c9002e 0x37409f83a5015a 0x2f3c55880e30912 0x7ec0fa40ad8356)) (q (w 0x16bc408802d00ae 0x2b440b84f3014a 0x6ac40686b515da 0xb62e885cd0596) (w 0x173401682111011 0x25543d686b500c6 0x540e480030182 0x99c2de402d802e))) (q (q (w 0x734197819502b2 0x1b41c0864b10be 0xb2c0bb81a1128e 0x1f1c4f9883b034e) (w 0x5c0e4802d1042 0xc18880150006 0x11244ec8246805b 0x16bc05086330386)) (q (w 0xa02bc2cb02ee 0x20c00140638622 0xb2c0a5402d805a 0x2232050c06500db) (w 0x4d40ec82bf0296 0x2232056c06502e2 0x2082036c06500da 0xb60318129005a))))) (q (q (q (q (w 0x45408f81df1175 0x23cc35a809c8183 0x25a04ec003005a 0x2bac2ee825f0382) (w 0xa3403780770386 0x70a03bc5eb052a 0x22ea066c3390e36 0x25c08f8193007a)) (q (w 0x6740e081cd0272 0x1dc0ae80cd0bba 0x21dc4e781f7040a 0xb4c45987c701d2) (w 0x864119403d9042 0x22cc140803d00da 0x5dc18b88210f8e 0xb400181c9013a))) (q (q (w 0x23cc35a8584807b 0x15204ec02d0006 0x63c09f819f047a 0x12244e7839b03fa) (w 0x1fdc05b81ab01de 0x72443b87a105a6 0x22cc18b87c7002e 0xc01e809d1042)) (q (w 0x1ad447986b0807b 0x300a02ac02d0006 0x22ec0d780770bd6 0x15c446803b03de) (w 0x25c0ce8193048e 0x3342ee81cd0382 0x1f1c169887710e6 0x17aa02bc8210502)))) (q (q (q (w 0x72402b8233102a 0xf402a8015002e 0xa00ac003005a 0x61a00ac01502ee) (w 0x15e001803d00aa 0x58c2f580af0529 0x1412e8191035e 0xa041c08b471176)) (q (w 0x6840bb80e10262 0x23bc0dc81f7128e 0xc00b805701c2 0x15400a8821005a) (w 0x1b9a001c063007a 0x11242fb852f165a 0x20442d786350c5a 0x2f9406f85cd0ba2))) (q (q (w 0x165402986b51342 0xb2c00181c90106 0x1ad43318080802b 0x1c8c2fc81bc802f) (w 0x5c37986bd0af6 0x205c2a2880d0ede 0x202c04186b5023a 0x14c00981c902f6)) (q (w 0x6b200bc0031042 0x5c20186670a0a 0x2084029880d0ede 0x174402040178006) (w 0x165c2e78124805b 0x5c10181fb0736 0x1dbc00a81fb0406 0x165408e8817005a))))))))) (q (q (q (q (q (q (q (q (w 0x208435a81c90106 0x4a4001817b1016 0xf609b842e802f 0x16d2020c1370f8d) (w 0x4a4001813102f6 0x3942e885a480ab 0x20344d080df002a 0x202c41080830b2a)) (q (w 0x560e4800302f6 0x940d580e30da5 0x1543d686b50406 0x5ec4058821002e) (w 0x9600181c90252 0x11c1a782db0d2d 0x17342e8809b0422 0x944d080df002a))) (q (q (w 0x151435a880d0ede 0x1543d681ab11ba 0x20840418595002e 0x4a4001817b1016) (w 0x69c0e440158392 0x15400b8015041a 0x960298820802f 0x57c00ac015002e)) (q (w 0x5418980178006 0x1a1413986d4808f 0x1f1c35a80ed1842 0x552023c017008e) (w 0x1bdc06586f30cd2 0x37c07383330af6 0xc9202ac0030392 0xd3c1718987038e)))) (q (q (q (w 0x32a02bc66905b6 0xccc2bd86f702aa 0x173c127870280c7 0x17e43498339065e) (w 0x209433a80630cca 0xb9c02a820300ae 0x34407e8ab503b6 0x151408d8777107e)) (q (w 0x7240018595005a 0x307c1c481d080ab 0x1de334834f05c6 0x40c5f4819703d5) (w 0x11ec0ad8bb9019e 0xb94180810b1902 0x39c2e68077104a 0x1ddc41f89a101be))) (q (q (w 0xb42a280131096 0x1540e480030b2a 0xd3c1c4805680ef 0x80c18082e5104a) (w 0x15403b81f703f6 0x20fc2a28595005a 0xc0e4811b0eee 0x261c0998268805b)) (q (w 0x42a02ac34f1252 0x299c42140578942 0x724009884b00ae 0x18a02bc02d0006) (w 0x210c0868c150b9e 0x2ad4382808d03c6 0x1ddc41f80d101fa 0x212c0d981c90236))))) (q (q (q (q (w 0x2092031c0030026 0xc0432a82e5021a 0x7dc0fd820300c6 0xb40d9818300ae) (w 0xc0e480131096 0xb4137807a805b 0xc0bd8853008e 0xb600a8311002a)) (q (w 0x5a023c35900a9 0x5200bc02d031a 0xb40c6801702a2 0x14141508a84802f) (w 0x24a416d829d0e9e 0xc0bd849480ab 0x321c1fd4057802a 0x18e1ca85af095a))) (q (q (w 0x173c332810107fd 0x18c421840100a2 0x76c02e80230d7a 0x4fc3c78117009a) (w 0x34407f81110272 0x212c3bb883f00f6 0x6ac0e488dd0026 0x7dc0a140238006)) (q (w 0x11cc25681070766 0x190c346830880bb 0xb7411784710a66 0x37c05e840103d2) (w 0xc040fb8c8112a6 0x19c035882505ca 0x8c02e88430136 0x20fc03d85450b2a)))) (q (q (q (w 0x2374009884b0eee 0x8e00181ab0392 0x2094172804b1295 0xc9c421806700aa) (w 0x212c23980230366 0x6ac00a81c90026 0x5c03d802d00ae 0xc0bd8853107e)) (q (w 0x22ca00bc0150622 0x1e2011c3cb0d6a 0x54001817b0622 0xabc0224015802e) (w 0x8ac4a0824c802f 0x17dc3738581078a 0x1842d784b50902 0x210c42584fd0146))) (q (q (w 0xc045801510a6 0xc5c0e485950a8a 0x4c00a808b1276 0xc5c038402d8006) (w 0xc009808b005a 0x42c0fb817e805b 0x28c1ab89bf0902 0x214c421842f09fa)) (q (w 0x12e0018039002a 0x191404286bf0f5d 0x2a4400a80030f8e 0xb413882d30096) (w 0xc00a808b1276 0x275c3878824805b 0x20fc146810b04ca 0x2774169801510a6)))))) (q (q (q (q (q (w 0xc01c8a6703ee 0x15618b804b8392 0x1eba02bc7330391 0x1ad40b980850e96) (w 0x1bc00187c70c8a 0x15414a82e1002a 0x7dc02b85cd0096 0x72401689dd14ce)) (q (w 0x54001808b1276 0x1cc0ba8142805b 0x13f410b8295031a 0xc429880b085e) (w 0x79a025c0151276 0x6d40d287250462 0x16045a485370792 0x1b5c2fb84490dce))) (q (q (w 0x1dbc3d688110902 0xbc0ab85450b2a 0x540e484fd0d6a 0xc4441040558006) (w 0x24e4025805500af 0x38c571808080ab 0x122457d87ad066a 0xbc0ab85450086)) (q (w 0x166c00a84fd0d6a 0x15c00181c90736 0xb402a89390096 0x20c2016c0030116) (w 0x120435f85f70e9e 0x5427e80030116 0x10e03d86b507d6 0x294c025c2d9093d)))) (q (q (q (w 0xec2628b4d0a1a 0x1ad401783170086 0x22cc03d84fd0c8a 0xb60018015005a) (w 0x7dc07b80b50519 0x3840dc88ef0922 0x21cc2ec80150502 0x21dc13182d30392)) (q (w 0xbe02988210f8e 0x10e02984db15d5 0x136c02185eb0b91 0xbc0c1801509ce) (w 0x5ec03c83170622 0x4dc131402f8006 0xc04580788087 0x18e18b8055805e))) (q (q (w 0x18c033ca330419 0x9602a8311004a 0x96012802f04ed 0x15623f802f805a) (w 0xb6012826f0059 0x1544594063830e 0x17b4061813880d7 0x1c62d981e880df)) (q (w 0x1ce00a8513185d 0x15943fc841f00e1 0x166c2a481dd078a 0x140444680b90952) (w 0xe241538115022e 0x307c4c38929008e 0x20ec334834f0e9e 0x1e8402a81b300e6))))) (q (q (q (q (w 0x21cc00988bb08e6 0x2084001802505a6 0x18c0e4806b0622 0x11c2ca8006808f) (w 0x72418888210006 0x9bc43b8007805a 0x1e02a800710c6 0x1c001817b10a5)) (q (w 0x154003807b04de 0xb602b8852800f 0xc4401686b50239 0x542028536808f) (w 0x1c0d5800311ba 0x16c44a54063804a 0xe8c4a5406b80c6 0x1c421680b280e3))) (q (q (w 0x13f40c18295051a 0x66401280151276 0xc01280131096 0x16bc4cb805c80e3) (w 0x72401280070356 0xc2202ec015042e 0x77432185810d16 0x1bfc037820703c2)) (q (w 0x15400a81e90666 0x6ac00188dd0026 0x16542a28025000e 0x1994381406f8392) (w 0x174421839900de 0x158c146824f0292 0x1ac27e89a10226 0x94009884b1276)))) (q (q (q (w 0x202c00a82170006 0x1c40e485950a8a 0xb400a880b042e 0xb60018047085e) (w 0xb403d8023102d 0x107429b402380aa 0x2522016c0630ac6 0x2234115805107aa)) (q (w 0x1e840c180c1049a 0x19940164047809a 0x15142ca8643080e 0x1b040fb813f008e) (w 0x15446e8a6d04ae 0xbe40fe86c30d7a 0x72416988730f42 0x6ac0018139022e))) (q (q (w 0xa0400380e1004a 0x6e2012c7c7002a 0x9400a80070d7e 0x28c20c402d8046) (w 0x54012802d01da 0x1c001803d0046 0xc5c003c02f0046 0x8c18a880a8047)) (q (w 0x541294007800e 0x1afa012c00305a6 0x94412402d802a 0x8c3bb8853005a) (w 0x5ec0014007800e 0x1c188883e8047 0x1afc43b40258046 0x542ad8025101a))))))) (q (q (q (q (q (q (w 0xe01180070006 0x3c180400789ae 0x844dc821f0286 0x5608780030092) (w 0x84011c065010d 0x9600181710092 0x214c1a289e50029 0xedc0a786aa802b)) (q (w 0x942b783cf07a2 0xc0248021043e 0x214c0078015004b 0x56098882100ae) (w 0x942b782e90051 0x12401089b9043e 0xc5421787b10006 0x5600a882100ae))) (q (q (w 0xa010c5ad0005 0xeb400140258762 0xb610f80028053 0xa017c5e10005) (w 0x1eec001403d8b56 0x1362a88002808f 0xa028c5730005 0xeec00140558ada)) (q (w 0x1762b4800280af 0xa031c3b70005 0x884001406b876a 0x1c6107800280df) (w 0xa039c56f0005 0x24c00140779372 0x21647580028103 0xa045c2130005)))) (q (q (q (w 0x2fcc001408d95e2 0x25e4d380028127 0xa04dcbef0005 0x1504001409d8cb6) (w 0x2ce2fd8002815f 0xa05bc16f0005 0x19f400140a7814e 0x30630980028173)) (q (w 0xa061cac30005 0x12400140cb890e 0x3362cf80028093 0xa067c2090005) (w 0x1f400140d19356 0x46008800280fb 0xa06bc6250005 0xf9c00140098012))) (q (q (w 0x36e0a0800281b3 0xa034c0690005 0x16e400140dd85f6 0x3863b9800281bf) (w 0xa072c5530005 0x3e400140e78606 0x3be368800281db 0xa04ac0950005)) (q (w 0x8d400140f58436 0x3e6112800281ef 0xa01ac0350005 0x464001407580ea) (w 0x3fe2e3800281fb 0xa080ca470005 0xfc0014103897e 0x41e3758002807f))))) (q (q (q (q (w 0x392001c2a30005 0x2e41bb41098cfe 0x31445d883b0366 0x1e8400a80490026) (w 0x1f1a02bc05708ea 0x15c00a80438086 0x1240c180d700e6 0xb4c3e380071426)) (q (w 0x3442234057802a 0x1aac07282ed006e 0x6cc086883b16f6 0x11fc00988bb08e6) (w 0x10c0c18049007e 0xb4c3e380571426 0x10e18b8037802a 0x10c3d0876510a5))) (q (q (w 0x122c2c74043802a 0xda02bc0fd071a 0x20c4054073819e 0x36c40c86ab001e) (w 0x4c502802d0092 0x20c21740b983ee 0x14c01b80730172 0x5740564037806e)) (q (w 0x1f1c1958853011a 0xf42034c3d700d2 0x984043808d035e 0x60c07680f10526) (w 0x5c4024817700ca 0xcac429803700d2 0x214c0e987c7002a 0xdc3e380150656)))) (q (q (q (w 0x3bc02b80f880d3 0xcfc001405789fa 0xdc03480738206 0x3c041883e806f) (w 0x12400988670d56 0xdc3d9887701b6 0x1cc01b887700a6 0x32a01bc03710ee)) (q (w 0x21dc0214069805a 0x2b65a986aa8087 0x2fc08480970825 0x2b41e840b988ea) (w 0xdc03a80770b1a 0x1940c18049010e 0x172a03bc94702e2 0x6bc06b88a500ba))) (q (q (w 0xbbc07d8a59091a 0x11cc355805f03ca 0x23c07883d1095e 0x1940c1803f010e) (w 0x1d40b880370092 0xdc00a82f100ee 0x12a00ac0070086 0x12425781b30b42)) (q (w 0x28c001403f806e 0x2e404b803e8007 0x12425781b308e6 0x1984404403f806e) (w 0x9c23983150006 0x5401f8037095e 0xdc03a8002804f 0xc5400a80270752)))))) (q (q (q (q (q (w 0x1cc00a8053006e 0xe540704015802a 0x3a44df848903ee 0x5441088b30f8e) (w 0xe540284027862e 0xfe0348026806f 0x20ec33f82e50cb1 0x60c046810d08f2)) (q (w 0x9c01f81b30092 0x1fc429403f86d2 0xfe00a803f0087 0xbb406e404b8106) (w 0x1c4037878f08f6 0x60c0868825019e 0x4c42581b30092 0x54025803f001a))) (q (q (w 0x12e02480808027 0x2ea009c03f0026 0x10ac07880cd144a 0x60c03281770596) (w 0x8a01fc82105a6 0x12403683d707a2 0x4c01f818302e2 0xa601480508047)) (q (w 0x8e18880830045 0x5401fc00d10a5 0x27c064405d8046 0x36c0b88049158e) (w 0x202c0018015001a 0x4c02e8015001a 0x5411640038046 0xc01183150027)))) (q (q (q (w 0x8c02580028047 0xc05a80b10007 0x8c00a80428047 0x1f1a025c0a10047) (w 0x354009405d9522 0x4e00180230096 0x1a4c04c82a702c1 0x4ec19c835b101e)) (q (w 0x23bc50381ff03f2 0x21dc10680e9039e 0x1c00a88211166 0x2062003c3170006) (w 0xd3c261810d0366 0x8e02487ad1012 0xc01180671165 0xc5c0038183002a))) (q (q (w 0x5f2003c0150086 0x5c40248065065a 0xcb406c80f08047 0x8e011804900ca) (w 0xc0c18013000e 0x9c50d807a800f 0x1e00a8821000e 0x116c05b80110111)) (q (w 0x1940c1832d0046 0xc4402140118092 0xc0088007002a 0x28f2001c00300a6) (w 0x1341f040078346 0xa2008c64d0caa 0x4e07a80210a0e 0x3444208b7101cd))))) (q (q (q (q (w 0x9425d81050136 0x10441040158042 0x9401080348047 0x3fc08340218976) (w 0x9627e805701fa 0x28140fb8101088d 0x2084169805d1042 0x142011c3170046)) (q (w 0x2401140278126 0x8e03880d68013 0x22003c00716b9 0xa618c80098622) (w 0x36c40580a30241 0xbc0c240358012 0xb4180404181b6 0x2403e894a8087))) (q (q (w 0x126004802910a6 0x3c1a289e50255 0xa40168009085e 0x24085404b8092) (w 0x10bc014807d031a 0x12c116801b00f6 0x12c00d80790012 0x2054049401b8012)) (q (w 0xf407a80af0166 0x2413788528097 0x240158852809b 0xac50d880a8057) (w 0x24024807b0036 0xb44e8805080af 0xbc071803d00ae 0x12403d802b10a6)))) (q (q (q (w 0xae004801b0f62 0x292024c4b70139 0xa202bc33f09e6 0x10e015800f0086) (w 0x1f1a02ec029021e 0x4b202fc05d04de 0x6c400d83750672 0xac014802500be)) (q (w 0x37c0558300804b 0xac0078029005a 0xadc027804280cb 0x6c443b888d12ce) (w 0x17c012802900ca 0x138401340258056 0xf403e8025005e 0x27fa012c029005a))) (q (q (w 0x9e3e3802900fa 0x7c2ce4025804a 0x8bc118834301a6 0x2c3409e81390152) (w 0x1e8443b811f16fa 0x5140298599078e 0x31c00181a904aa 0xa400d80490076)) (q (w 0xac02e800f004a 0x212007c0270006 0x6c116802d067e 0x3e004800f0052) (w 0x21bc38c401b8262 0x1541f185430892 0xb1405780f5072a 0xf1c2cc8047007a)))))))) (q (q (q (q (q (w 0x8c1c6401f8006 0x49c40a848d020e 0x1423984af012e 0xc00780150076) (w 0x314c0ff89748047 0x3a00dc01b07ca 0x9bc4464025862a 0x321200ac00f002a)) (q (w 0xd0445d83c1078e 0x281447a8b370046 0x1e8408287650002 0xf4007800310ee) (w 0x54026804b1042 0x12bc4d7400184de 0x18c008801f1176 0x25405780f500aa))) (q (q (w 0xec023888d007a 0xc00780090042 0x18c2708010802b 0x5404a80af0182) (w 0x2401a88528023 0x21dc0758966802b 0x4400a88210f42 0xd1402b40118002)) (q (w 0xf44b382b51206 0x440178001002a 0xf41cf837a803f 0xbc00f80a30362) (w 0x9400080150022 0x35c0498b168003 0x426d84b90202 0x2082008c03d001e)))) (q (q (q (w 0x14c00881f7140a 0x14c4108ccb0002 0x1ea000c0250002 0xfa008c0010012) (w 0x93200ac0090002 0x3d402c803306ba 0x3da00fc00f0006 0x105c1df804500c2)) (q (w 0x4001800f0816 0xa3c20680168043 0x40018431077e 0x4c0458018802f) (w 0x18bc1968021002e 0x7c1c68639014e 0x3d416280af002a 0x4e0008047007a))) (q (q (w 0x14c00681851015 0x24023801301b6 0x1ac39a40138002 0x560078059097a) (w 0x183200bc00910a5 0x3c25e8061002a 0xcb407981be802b 0x131c06180508033)) (q (w 0xf1c00d8007072a 0x289c36680191176 0x7e40188a990e8e 0xb4c00e806f140a) (w 0x21dc3ea85991436 0x1fc00a803904aa 0x40018011007a 0xb0405a805a802b))))) (q (q (q (w 0x76007832d0122 0x131c00d808d006d 0x1d1c51385170d9a 0x11941e381230822) (w 0x7fc45d80311532 0x166450d8a050032 0xe443b825505a6 0x540ed8071003a)) (q (w 0x44001807f007a 0x208400b800d0002 0x202a009c0010026 0x56029800d0082) (w 0x4e00080090026 0x29a00cc00100fd 0x7e00080af0c72 0x3c2598005024d))) (q (q (w 0x64196801e800b 0x5c00680130016 0x234028400b8002 0x6c0038395098e) (w 0x289c35e86cd0e8a 0xbd40fb81f903fe 0x22ec1698599078e 0xe4002887704aa)) (q (w 0x2f401e801d0076 0x4001801100fe 0x34009800b1042 0x2400a8001002e) (w 0x250002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h56 h58 h59 h60 h62 h64 h84 h92 h94 h110 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4011,(R u1 Z5 1),(R u1 Z5 1)⟩,Z882,(R u37 Z1880 37),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z315 7),Z4104,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1097 u30 30) u150 150),Z2126,Z3186⟩,⟨Z477,(R (R Z1339 u94 94) u122 122),Z2382,Z3493⟩,⟨(R u7 Z719 7),(R Z1656 u94 94),(R (R Z2616 u59 59) u179 179),Z3915⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4032 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z906 84),(R u37 Z1909 37),(R u120 Z2894 120)⟩,⟨⟨(R u7 Z339 7),Z4123,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1145 7),Z2218,Z3261⟩,⟨(R u27 Z509 27),(R (R Z1470 u30 30) u157 157),Z2418,Z3635⟩,⟨Z761,Z1729,(R u84 Z2677 84),(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4066,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 (R u84 Z1004 84) 92),(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z392 1),(R Z4151 u62 62),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 (R u84 Z1215 84) 120),(R Z2272 u124 124),Z3322⟩,⟨(R u92 Z580 92),(R u27 Z1558 27),Z2486,Z3706⟩,⟨Z787,Z1761,(R u101 Z2732 101),Z3953⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4084,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1054,Z2059,(R (R Z3050 u91 91) u124 124)⟩,⟨Z452,(R u57 Z1253 57),(R u110 Z2361 110),Z3388⟩,⟨(R Z647 u69 69),Z1588,Z2560,Z3868⟩,⟨(R u1 Z819 1),Z1837,(R u120 Z2790 120),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u20 20),(R u101 Z1890 101),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z320 71),Z4108,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1121,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3225⟩,⟨Z482,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2388,Z3506⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1677 1) 37),Z2642,Z3919⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,(R u1 Z44 1),(R u1 Z44 1)⟩,Z910,(R u110 (R u101 Z1933 101) 110),(R u120 Z2903 120)⟩,⟨⟨(R u7 Z343 7),Z4131,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),Z2222,Z3293⟩,⟨Z526,Z1487,Z2430,Z3651⟩,⟨Z770,Z1735,(R u120 Z2685 120),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4070,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u84 Z1013 84) 92),Z2011,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z405 1),Z4157,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u120 Z1224 120),(R u37 Z2287 37),Z3327⟩,⟨Z594,Z1563,(R u57 Z2497 57),Z3754⟩,⟨Z796,Z1787,(R u101 Z2745 101),Z3959⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4088,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1064,(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨Z456,(R u121 Z1271 121),(R u110 Z2367 110),Z3415⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z1600 u91 91),Z2586,Z3898⟩,⟨(R Z833 u145 145),(R (R Z1844 u44 44) u164 164),(R u120 Z2794 120),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R u65 Z25 65),(R u65 Z25 65)⟩,Z895,(R u101 Z1896 101),Z2843⟩,⟨⟨(R u71 Z330 71),Z4115,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1126 u94 94),Z2183,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z486,(R u92 (R u84 Z1431 84) 92),Z2395,Z3545⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1703 65) 101),Z2646,Z3923⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z935 27),(R u101 Z1938 101),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z363 71),Z4135,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1172 71),Z2254,Z3300⟩,⟨Z546,(R Z1496 u94 94),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3666⟩,⟨Z774,Z1752,Z2700,Z3945⟩⟩,⟨⟨⟨Z159,Z4074,Z159,Z159⟩,Z1027,(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨Z440,Z1235,(R u110 (R u101 Z2307 101) 110),Z3353⟩,⟨Z609,Z1568,(R u121 Z2519 121),Z3818⟩,⟨Z802,Z1813,Z2772,Z3965⟩⟩,⟨⟨⟨Z288,Z4092,Z288,Z288⟩,(R Z1073 u69 69),Z2086,(R u121 Z3136 121)⟩,⟨Z460,Z1288,(R u110 Z2371 110),Z3427⟩,⟨(R u110 Z687 110),(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2592 u122 122),Z3904⟩,⟨(R u65 Z854 65),Z1865,Z2798,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4026,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z902 84),(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120)⟩,⟨⟨Z334,Z4119,Z334,Z334⟩,(R u7 Z1135 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3254⟩,⟨Z497,(R (R u92 (R Z1443 u91 91) 92) u124 124),Z2408,Z3609⟩,⟨(R u71 Z749 71),Z1724,(R u60 Z2655 60),Z3927⟩⟩,⟨⟨⟨Z87,Z4060,Z87,Z87⟩,(R u84 Z950 84),(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z370 71),Z4142,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1196,Z2262,Z3317⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1553,(R u110 Z2462 110),Z3690⟩,⟨Z778,Z1757,(R u37 Z2714 37),Z3949⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4080,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1046 u5 5),(R u120 Z2053 120),(R (R u121 Z2945 121) u122 122)⟩,⟨Z446,(R u57 Z1245 57),(R u101 Z2317 101),Z3382⟩,⟨Z628,Z1577,(R u121 Z2532 121),Z3824⟩,⟨Z808,Z1819,(R u120 Z2783 120),Z3969⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4100 u62 62),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1080,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨Z467,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 Z2375 110),Z3469⟩,⟨(R u7 Z710 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2606,Z3910⟩,⟨Z869,Z1869,Z2817,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4012,(R u1 Z10 1),(R u1 Z10 1)⟩,Z883,(R u37 Z1885 37),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z316 7),Z4105,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1098 u30 30) u150 150),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u110 Z3198 110)⟩,⟨Z478,(R u27 Z1353 27),Z2383,Z3495⟩,⟨(R u7 Z720 7),Z1659,(R (R Z2618 u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4033,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,(R u37 Z1911 37),(R u120 Z2896 120)⟩,⟨⟨(R u7 Z340 7),(R Z4128 u62 62),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),Z2219,Z3262⟩,⟨(R u27 Z512 27),(R (R Z1471 u30 30) u157 157),Z2420,Z3644⟩,⟨Z764,Z1730,(R u120 Z2679 120),(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 (R u71 Z1997 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z396 1),Z4152,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1220 84),(R Z2274 u124 124),Z3323⟩,⟨(R u92 Z589 92),(R u27 Z1559 27),Z2488,Z3750⟩,⟨Z791,Z1763,(R u101 Z2734 101),Z3954⟩⟩,⟨⟨⟨Z261,Z4085,Z261,Z261⟩,Z1056,Z2064,Z3105⟩,⟨Z453,(R u57 Z1254 57),(R u110 Z2362 110),Z3390⟩,⟨Z652,Z1589,(R (R Z2562 u58 58) u178 178),Z3895⟩,⟨(R u1 Z821 1),(R (R Z1839 u44 44) u164 164),(R u120 Z2791 120),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z891 84),(R u101 Z1891 101),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z321 71),Z4109,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1123 u94 94),(R u110 Z2161 110),Z3226⟩,⟨Z483,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2389,Z3519⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1678 1) 37),Z2643,Z3920⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4053,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R u101 Z1934 101),(R u120 Z2906 120)⟩,⟨⟨(R u7 Z344 7),Z4132,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),Z2250,Z3294⟩,⟨Z532,Z1490,Z2432,Z3661⟩,⟨Z771,Z1749,(R u120 (R u84 Z2686 84) 120),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u84 Z1016 84) 92),Z2022,(R u121 Z2938 121)⟩,⟨⟨(R Z410 u137 137),(R Z4160 u62 62),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u120 (R u84 Z1226 84) 120),(R u37 Z2290 37),Z3328⟩,⟨Z599,(R u27 Z1564 27),(R u57 Z2499 57),Z3756⟩,⟨Z797,Z1788,Z2748,Z3961⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4089,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1067,(R u57 Z2076 57),(R u57 Z3123 57)⟩,⟨Z457,(R u121 Z1279 121),(R u110 Z2368 110),Z3417⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z1604 u91 91),(R Z2588 u122 122),Z3901⟩,⟨(R u65 Z843 65),Z1849,(R u120 Z2795 120),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R u101 Z1898 101),Z2858⟩,⟨⟨(R u71 Z331 71),Z4116,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1127 u94 94),Z2185,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z487,(R u92 Z1432 92),Z2401,Z3547⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1704 65) 101),Z2647,Z3924⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4057,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z940 u20 20),(R u110 (R u101 Z1939 101) 110),(R u120 Z2910 120)⟩,⟨⟨(R u71 Z364 71),(R Z4138 u62 62),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),Z2256,(R u120 Z3304 120)⟩,⟨Z547,(R Z1497 u94 94),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3668⟩,⟨Z775,Z1753,(R u37 Z2703 37),Z3946⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4077 u62 62),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1028,(R Z2035 u56 56),(R u121 Z2942 121)⟩,⟨Z441,(R u57 (R u27 Z1239 27) 57),(R u110 (R u101 Z2310 101) 110),Z3359⟩,⟨(R Z621 u5 5),Z1569,(R u121 Z2523 121),Z3820⟩,⟨Z803,Z1814,(R (R Z2777 u56 56) u62 62),Z3966⟩⟩,⟨⟨⟨Z290,Z4093,Z290,Z290⟩,(R Z1075 u69 69),(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨Z461,Z1296,(R u110 Z2372 110),Z3443⟩,⟨(R u110 Z693 110),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2593 u122 122),Z3907⟩,⟨(R u65 Z856 65),Z1866,Z2799,Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4027,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z903 84),Z1905,(R u120 Z2889 120)⟩,⟨⟨(R u7 Z336 7),Z4120,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1137 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3258⟩,⟨(R u27 Z499 27),Z1447,Z2409,Z3610⟩,⟨(R u71 Z751 71),Z1726,(R u60 Z2661 60),Z3928⟩⟩,⟨⟨⟨Z88,(R Z4063 u62 62),Z88,Z88⟩,(R Z969 u91 91),(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z386,(R Z4145 u62 62),Z386,Z386⟩,(R (R Z1205 u20 20) u56 56),Z2264,Z3318⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u27 Z1554 27),(R u110 Z2463 110),Z3696⟩,⟨Z779,Z1758,(R u37 Z2716 37),Z3950⟩⟩,⟨⟨⟨Z182,Z4081,Z182,Z182⟩,(R Z1049 u5 5),(R u120 Z2054 120),(R u121 Z3036 121)⟩,⟨Z447,(R u57 (R u27 Z1248 27) 57),(R u110 Z2356 110),Z3384⟩,⟨Z631,Z1581,Z2537,Z3825⟩,⟨Z811,Z1822,Z2784,Z3970⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4101,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1088,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z470,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u110 Z2376 110),Z3472⟩,⟨(R u7 Z713 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2607,Z3912⟩,⟨Z871,Z1870,Z2819,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4015 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,(R u37 (R Z1888 u5 5) 37),(R u120 Z2833 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4106,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1100 u30 30) u150 150),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R Z3206 u94 94) u122 122)⟩,⟨Z479,(R u27 Z1355 27),Z2385,Z3500⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2619 u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4050,(R u1 Z41 1),(R u1 Z41 1)⟩,Z908,(R (R Z1931 u46 46) u166 166),(R u120 Z2899 120)⟩,⟨⟨(R u7 Z341 7),(R Z4129 u62 62),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),Z2220,Z3263⟩,⟨Z515,(R Z1473 u157 157),Z2427,Z3645⟩,⟨Z765,Z1732,(R u120 (R u84 Z2680 84) 120),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 (R u84 Z1007 84) 92),(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z398 1),Z4153,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 (R u84 Z1221 84) 120),(R Z2275 u124 124),Z3324⟩,⟨(R u92 Z591 92),(R u27 Z1560 27),(R u57 Z2490 57),Z3752⟩,⟨Z794,Z1765,(R u101 Z2736 101),Z3955⟩⟩,⟨⟨⟨Z264,Z4086,Z264,Z264⟩,Z1058,(R u57 Z2067 57),(R u57 Z3116 57)⟩,⟨Z454,(R u121 Z1268 121),(R u110 Z2365 110),Z3412⟩,⟨(R (R Z673 u30 30) u142 142),Z1594,(R (R Z2563 u58 58) u178 178),Z3896⟩,⟨(R u1 Z823 1),(R (R Z1842 u44 44) u164 164),(R u120 Z2792 120),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z892 84),(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z327 71),(R Z4112 u62 62),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1124 u94 94),(R Z2167 u122 122),Z3227⟩,⟨Z484,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2392,Z3521⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1692 65) 101),Z2644,Z3921⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4054,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u27 Z928 27),(R u101 Z1935 101),(R u120 Z2907 120)⟩,⟨⟨(R Z360 u136 136),Z4133,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1169 71),Z2251,(R u120 Z3298 120)⟩,⟨(R Z540 u91 91),(R Z1494 u94 94),Z2435,Z3663⟩,⟨Z772,Z1750,(R u84 Z2689 84),Z3942⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,(R u84 Z1019 84),Z2026,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z418 65),Z4161,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 (R u84 Z1227 84) 120),(R u37 Z2291 37),Z3351⟩,⟨Z602,(R u27 Z1565 27),(R u57 Z2503 57),Z3757⟩,⟨Z798,Z1791,Z2753,Z3962⟩⟩,⟨⟨⟨Z284,Z4090,Z284,Z284⟩,(R Z1070 u69 69),(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨Z458,(R u121 Z1280 121),(R u110 Z2369 110),Z3424⟩,⟨(R u110 Z682 110),Z1606,(R Z2589 u122 122),Z3902⟩,⟨(R u65 Z849 65),Z1852,Z2796,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,(R u101 Z1899 101),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z332 71),Z4117,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1128 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z493,(R u92 (R u84 Z1434 84) 92),Z2404,Z3548⟩,⟨(R u71 Z746 71),Z1712,(R u60 Z2649 60),Z3925⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z944 84),(R u110 (R u101 Z1940 101) 110),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z366 71),Z4139,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,Z2258,(R u120 Z3305 120)⟩,⟨Z548,(R Z1498 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨Z776,Z1754,(R u37 Z2710 37),Z3947⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4078,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1032,(R u120 Z2049 120),(R u121 Z2943 121)⟩,⟨Z443,(R u57 Z1242 57),(R u110 (R u101 Z2311 101) 110),Z3372⟩,⟨(R Z623 u5 5),(R u27 Z1571 27),(R u121 Z2525 121),Z3821⟩,⟨Z804,Z1817,(R u120 Z2780 120),Z3967⟩⟩,⟨⟨⟨Z291,Z4094,Z291,Z291⟩,Z1076,(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨Z462,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u110 Z2373 110),Z3445⟩,⟨(R u110 Z696 110),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2594,Z3908⟩,⟨Z859,Z1867,Z2804,Z4005⟩⟩⟩,⟨⟨⟨⟨Z35,Z4028,Z35,Z35⟩,(R u84 Z904 84),(R u37 Z1906 37),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z337 7),Z4121,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1139 7),Z2197,Z3259⟩,⟨Z500,(R (R Z1468 u30 30) u157 157),Z2411,Z3613⟩,⟨Z758,Z1727,(R u120 Z2674 120),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4064,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 (R u84 Z998 84) 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z387,Z4147,Z387,Z387⟩,(R u84 Z1209 84),Z2267,Z3319⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1556,(R u110 Z2465 110),Z3701⟩,⟨Z780,Z1759,(R Z2722 u181 181),Z3951⟩⟩,⟨⟨⟨Z185,Z4082,Z185,Z185⟩,Z1051,(R u120 Z2056 120),(R u121 Z3037 121)⟩,⟨Z450,(R u57 (R u27 Z1250 27) 57),(R u110 Z2358 110),Z3385⟩,⟨Z635,Z1582,Z2541,Z3854⟩,⟨(R u1 Z814 1),Z1830,Z2786,Z3971⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4102,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1089,(R u121 Z2109 121),(R u121 Z3149 121)⟩,⟨Z472,(R u92 Z1317 92),(R u110 Z2377 110),Z3488⟩,⟨(R u7 Z714 7),(R u92 Z1637 92),Z2613,Z3913⟩,⟨Z873,(R u37 Z1873 37),Z2821,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z885 u20 20),(R u101 Z1889 101),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z319 71),Z4107,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1102 u30 30) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211⟩,⟨Z481,(R u27 Z1358 27),Z2386,Z3505⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1672 1) 37),Z2641,Z3918⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4051,(R u1 Z43 1),(R u1 Z43 1)⟩,Z909,(R u101 Z1932 101),(R u120 Z2902 120)⟩,⟨⟨(R u7 Z342 7),Z4130,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1149 7),Z2221,(R u120 Z3292 120)⟩,⟨Z523,Z1485,Z2429,Z3647⟩,⟨Z768,Z1734,(R u84 Z2683 84),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u84 Z1011 84) 92),(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z402 1),(R Z4156 u62 62),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u120 Z1223 120),Z2276,Z3325⟩,⟨(R u92 Z592 92),Z1562,(R u57 Z2493 57),Z3753⟩,⟨Z795,Z1773,(R u101 Z2742 101),(R Z3958 u62 62)⟩⟩,⟨⟨⟨Z267,Z4087,Z267,Z267⟩,Z1060,(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨Z455,(R u121 Z1270 121),(R u110 Z2366 110),Z3413⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1595,(R (R Z2565 u58 58) u178 178),Z3897⟩,⟨(R u1 Z827 1),(R (R Z1843 u44 44) u164 164),(R u120 Z2793 120),(R Z3978 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z894 84),(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z328 71),Z4114,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,Z2170,Z3231⟩,⟨Z485,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2394,Z3524⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1698 65) 101),Z2645,Z3922⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z932 27),(R u110 (R u101 Z1936 101) 110),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z362 71),Z4134,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),Z2253,(R u120 Z3299 120)⟩,⟨(R Z544 u91 91),(R Z1495 u94 94),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3665⟩,⟨Z773,Z1751,(R u120 (R u84 Z2692 84) 120),Z3944⟩⟩,⟨⟨⟨Z156,Z4073,Z156,Z156⟩,Z1023,Z2029,(R u121 Z2940 121)⟩,⟨⟨Z436,(R Z4167 u62 62),Z436,Z436⟩,(R u120 Z1228 120),(R u110 (R u101 Z2304 101) 110),Z3352⟩,⟨Z605,(R u27 Z1566 27),(R u121 Z2516 121),Z3816⟩,⟨Z800,Z1799,Z2760,Z3964⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,(R Z1072 u69 69),(R u57 Z2083 57),(R u121 Z3132 121)⟩,⟨Z459,(R Z1282 u91 91),(R u110 Z2370 110),Z3425⟩,⟨(R u110 Z685 110),Z1614,(R Z2591 u122 122),Z3903⟩,⟨(R u65 Z851 65),Z1853,Z2797,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4025,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z901 84),(R u101 Z1901 101),(R u120 Z2887 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4118,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1132 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z496 27),(R u92 (R u84 Z1437 84) 92),Z2406,Z3550⟩,⟨(R u71 Z748 71),Z1723,Z2650,Z3926⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4059,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z947 84),Z1958,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z368 71),Z4140,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,Z2260,(R u120 Z3310 120)⟩,⟨(R (R Z567 u28 28) u140 140),Z1499,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3689⟩,⟨Z777,Z1755,(R u37 Z2712 37),Z3948⟩⟩,⟨⟨⟨Z178,Z4079,Z178,Z178⟩,(R Z1044 u5 5),(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨Z444,(R u57 Z1244 57),(R u101 Z2313 101),Z3373⟩,⟨(R Z625 u5 5),(R u27 Z1572 27),(R u121 Z2529 121),Z3823⟩,⟨Z806,Z1818,(R u120 Z2781 120),Z3968⟩⟩,⟨⟨⟨Z293,(R Z4099 u62 62),Z293,Z293⟩,Z1077,(R u121 Z2100 121),(R u121 Z3142 121)⟩,⟨Z465,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u110 Z2374 110),Z3446⟩,⟨(R Z699 u94 94),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2604,Z3909⟩,⟨Z864,Z1868,Z2806,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4029,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z905 84),(R u37 Z1908 37),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z338 7),Z4122,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1141 7),Z2217,Z3260⟩,⟨(R u27 Z503 27),(R (R Z1469 u30 30) u157 157),Z2414,Z3632⟩,⟨Z759,Z1728,Z2676,Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4065,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 (R u84 Z1001 84) 92),(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z389 1),Z4148,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1213 84),(R Z2270 u124 124),Z3321⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1557,Z2471,Z3703⟩,⟨Z785,Z1760,(R u101 Z2729 101),Z3952⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4083,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1053,(R u120 Z2057 120),(R u121 Z3039 121)⟩,⟨Z451,(R u57 (R u27 Z1251 27) 57),(R u110 Z2359 110),Z3386⟩,⟨Z641,Z1583,Z2551,Z3866⟩,⟨(R u1 Z817 1),Z1831,Z2788,Z3972⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4103,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1095,Z2117,(R u121 Z3150 121)⟩,⟨Z476,(R u92 Z1328 92),(R u110 Z2379 110),Z3491⟩,⟨(R u7 Z716 7),(R u92 Z1638 92),(R (R Z2615 u59 59) u179 179),Z3914⟩,⟨Z881,(R u37 Z1879 37),Z2824,Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
