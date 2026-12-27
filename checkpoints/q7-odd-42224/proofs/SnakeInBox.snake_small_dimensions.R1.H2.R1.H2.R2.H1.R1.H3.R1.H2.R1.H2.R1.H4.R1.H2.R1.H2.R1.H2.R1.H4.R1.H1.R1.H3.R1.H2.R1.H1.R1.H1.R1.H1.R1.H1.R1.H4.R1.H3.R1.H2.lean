import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469629980) (lf 155653) (lf 155653)) (lf 1035923583015338118) (lf 7315496973) (lf 132507057873125)) (node (node (lf 5435957257) (lf 131953878499386) (lf 5435957257) (lf 5435957257)) (lf 62126769446959) (lf 122060287959238) (lf 7986798679)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864792845361676440) (lf 121510733455517) (lf 3350935)) (node (lf 53328528744465) (lf 1613893) (lf 1062977070777794724) (lf 3195229))) (node (node (node (lf 1237127) (lf 117659019165736) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 1712335) (lf 1957999)) (node (node (lf 29138736029715) (lf 139650862661696) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 123709622493385) (lf 114248139091603012690067514)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 1826911) (lf 3211543)) (node (lf 106113677861009) (lf 12027736546106405347394) (lf 66527500754985) (lf 3342703))) (node (node (node (lf 110512261177481) (lf 117659287601196) (lf 110512261177481) (lf 110512261177481)) (lf 59926403964965) (lf 132505178546321) (lf 140203773452463)) (node (node (lf 99516339658901) (lf 136352864600136) (lf 99516339658901) (lf 99516339658901)) (lf 483379) (lf 6376104027) (lf 17114833137)) (node (lf 121506572181645) (lf 139100905906333) (lf 140202699612375) (lf 3326245)) (node (lf 29139809902627) (lf 110514274869385) (lf 132506789388489) (lf 1695879))) (node (node (node (lf 647185) (lf 15302295604) (lf 647185) (lf 647185)) (lf 8707709976289488437388) (lf 121510599237781) (lf 16175177961)) (node (node (lf 117658348609670) (lf 16913129596) (lf 117658348609670) (lf 117658348609670)) (lf 101167217803412) (lf 53332555767885) (lf 16712081601)) (node (lf 14966579351) (lf 1040415) (lf 15101305049) (lf 3227973)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 7449960491) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 15302098972) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 14027432077) (lf 139104396091621)) (node (node (lf 2951695242168969035784) (lf 12885450816) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416605713) (lf 999917878962077846) (lf 16712016089)) (node (node (lf 7969822190145161560200) (lf 131956428636256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120665752) (lf 123709890928797) (lf 3178765)) (node (lf 87046200935750735069642768) (lf 11953868503918561476612) (lf 61029808136231) (lf 3244383))) (node (node (node (lf 22541666164741) (lf 131952670539816) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609451) (lf 1712209) (lf 69826572574823)) (node (node (lf 15944596496389) (lf 15033172035) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 119311307448473) (lf 8389607532)) (node (node (lf 144131132739452940) (lf 138555109113976) (lf 144131132739452940) (lf 144131132739452940)) (lf 103916399599773) (lf 53332690001951) (lf 3195163)) (node (lf 8265006124671624741008) (lf 1035945575865442438) (lf 62129453998121) (lf 3277179))) (node (node (node (lf 1155085) (lf 131952938975276) (lf 1155085) (lf 1155085)) (lf 3984712917445207425036) (lf 6107603027) (lf 62129856946281)) (node (node (lf 98966516727957) (lf 14228774996) (lf 98966516727957) (lf 98966516727957)) (lf 3959840787) (lf 4501428942933745877018) (lf 17114800353)) (node (lf 8117414157133615939724) (lf 8523358267) (lf 9371950412022486253726) (lf 3309867)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 128108474212521) (lf 1867911))) (node (node (node (lf 1187975) (lf 138550545711156) (lf 1187975) (lf 1187975)) (lf 385067) (lf 118761551593620) (lf 974899)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (lf 319511) (lf 53332555702301) (lf 1144052859925168320)) (node (lf 35736342749213) (lf 4362469408) (lf 1892581) (lf 3342663)) (node (lf 1368103) (lf 1794255) (lf 16040943787) (lf 15302066200)))) (node (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 468400752277372936) (lf 15906611405) (lf 139104396091565)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 136903762043093) (lf 8523849851)) (node (node (lf 10404224882845128286226) (lf 15436906598) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12617998506) (lf 121510330736797) (lf 3244303)) (node (lf 123705863954589) (lf 125908377247941) (lf 4353927054535982366758) (lf 3211625))) (node (node (node (lf 40133852274697) (lf 98967589650476) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431523) (lf 62128917192777) (lf 110620845065368920025317422)) (node (node (lf 46730922074117) (lf 16643981379) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607913) (lf 136904298930329) (lf 16980484285)) (node (lf 414348759850450956) (lf 106115557138589) (lf 105784551419033653416149022) (lf 3178785)) (node (lf 2886000675) (lf 57729796874311) (lf 136904835916005) (lf 11275395112))) (node (node (node (lf 9887797121270329483268) (lf 102266661453876) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 95119232770189) (lf 102157552558725185994768402) (lf 62129856913457)) (node (node (lf 1677910035) (lf 1867855) (lf 1677910035) (lf 1677910035)) (lf 3557179412) (lf 122060556427418) (lf 17114603713)) (node (lf 2214846487) (lf 8523358255) (lf 53332555735073) (lf 3309873)) (node (lf 10773132750418941878276) (lf 630851) (lf 136904835670185) (lf 16912539772))) (node (node (node (lf 1433759) (lf 109963645616186) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 52232641372183) (lf 67078128812082)) (node (node (lf 17593863946248) (lf 136353669906516) (lf 17593863946248) (lf 17593863946248)) (lf 136902151184565) (lf 68725718556701) (lf 3187075)) (node (lf 53330676293663) (lf 106115288670369) (lf 1892515) (lf 3260747)) (node (lf 3154452519) (lf 5436448837) (lf 62129722712109) (lf 139648178307096)))) (node (node (node (node (lf 2483200005) (lf 102265856147496) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 663631) (lf 130307497500845)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 8523833451)) (node (node (lf 120407194837147) (lf 17047519358) (lf 120407194837147) (lf 120407194837147)) (lf 12550750362) (lf 9298167940976811344028) (lf 3178773)) (node (lf 123705863938201) (lf 125358554316997) (lf 66528037642343) (lf 3211631))) (node (node (node (lf 9740205143287027277828) (lf 109962706092076) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 129205167022243) (lf 101553310987325458780586000) (lf 140203907735787)) (node (node (lf 46732801122309) (lf 116561655005256) (lf 46732801122309) (lf 46732801122309)) (lf 434227) (lf 9150562459341049888920) (lf 8523735135)) (node (lf 88521223348365) (lf 139101174472861) (lf 140202833862875) (lf 3326241)) (node (lf 1351843) (lf 360328107062231048) (lf 132506789404841) (lf 12886007872))) (node (node (node (lf 112160656195725) (lf 12080242740) (lf 112160656195725) (lf 112160656195725)) (lf 8707709976289488486564) (lf 50583239802948) (lf 508967238281003056)) (node (node (lf 5838725143) (lf 16107044943) (lf 5838725143) (lf 5838725143)) (lf 101716973625493) (lf 53332555816989) (lf 16980517089)) (node (lf 253975) (lf 1040443) (lf 53332488618016) (lf 3326271)) (node (lf 99517413499043) (lf 876623) (lf 7449976939) (lf 94568200896536))) (node (node (node (lf 2214731789) (lf 117660227125306) (lf 2214731789) (lf 2214731789)) (lf 26941189365801) (lf 531472590289027094) (lf 991351)) (node (node (lf 101715094446217) (lf 15302574166) (lf 101715094446217) (lf 101715094446217)) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3260675)) (node (lf 35736342732817) (lf 869298094524989600) (lf 15906676933) (lf 3227987)) (node (lf 6912598055) (lf 6241755205) (lf 62129722466349) (lf 102265050841116))))) (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 286725) (lf 286725)) (lf 1384489) (lf 14027432133) (lf 139104127639781)) (node (node (lf 3288604689) (lf 136351925076026) (lf 3288604689) (lf 3288604689)) (lf 35737416605737) (lf 999917878962077846) (lf 974951)) (node (node (lf 7969822190145161576596) (lf 139652339056726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116998273120764072) (lf 139103053766813) (lf 3178761)) (node (lf 53330676293657) (lf 46734412161093) (lf 1892455) (lf 3277149))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 1695943) (lf 62129856929895)) (node (node (lf 46730922074131) (lf 13422362691) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607919) (lf 136904298930389) (lf 2072701)) (node (node (lf 18143888236565) (lf 136355548954736) (lf 18143888236565) (lf 18143888236565)) (lf 103916399665325) (lf 53332690034775) (lf 3227927)) (node (lf 123708011454617) (lf 12027736550504854511682) (lf 57731273269289) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 123156845821996) (lf 110512261243017) (lf 110512261243017)) (lf 26941055082509) (lf 8855378520966094717072) (lf 8855513644349823500462)) (node (node (lf 117108525703317) (lf 138551887888456) (lf 117108525703317) (lf 117108525703317)) (lf 417827) (lf 6241869851) (lf 17114833121)) (node (lf 6936696433977169445004) (lf 532539) (lf 140202699579551) (lf 3227943)) (node (lf 29140078338083) (lf 128107132035269) (lf 132506789388457) (lf 14228185172))) (node (node (node (lf 647199) (lf 126455917625396) (lf 647199) (lf 647199)) (lf 1433647) (lf 120960776315076) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 68725987057749) (lf 16711950529)) (node (lf 999887088878043286) (lf 11732696719620588290078) (lf 15101305041) (lf 3342661)) (node (lf 125906229469349) (lf 1695949) (lf 549499634927362090) (lf 109961363914776)))) (node (node (node (node (lf 1327238) (lf 126454307012636) (lf 1327238) (lf 1327238)) (lf 216195324652584968) (lf 14832738501) (lf 132507057823949)) (node (node (lf 11879456905) (lf 109964048269376) (lf 11879456905) (lf 11879456905)) (lf 62126769446957) (lf 122060220711062) (lf 16712016057)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 123709890863261) (lf 3195149)) (node (lf 87046201075363972919820304) (lf 117111747322053) (lf 531485236149411910) (lf 3277151))) (node (node (node (lf 40133852209157) (lf 136350717116456) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318601250) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 29139004497941) (lf 1867843) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 136903762026649) (lf 8389607516)) (node (node (lf 414348759850500116) (lf 139654620758136) (lf 414348759850500116) (lf 414348759850500116)) (lf 139100906021037) (lf 69825498701855) (lf 3244315)) (node (lf 1335331) (lf 1646665) (lf 66527500509225) (lf 3342715))) (node (node (node (lf 24740957888517) (lf 136350985551916) (lf 24740957888517) (lf 24740957888517)) (lf 486415151055323148) (lf 5704933395) (lf 62129856946257)) (node (node (lf 116558702772373) (lf 14362001487) (lf 116558702772373) (lf 116558702772373)) (lf 1482805) (lf 14967087323) (lf 17114800321)) (node (lf 8117414155484147122316) (lf 532527) (lf 1843297) (lf 3326251)) (node (lf 29140078338053) (lf 8560262138234951729288) (lf 136905372803273) (lf 15436144742))) (node (node (node (lf 1302673) (lf 139650057355316) (lf 1302673) (lf 1302673)) (lf 385063) (lf 120960574849172) (lf 1007699)) (node (node (lf 18143619751945) (lf 15302557780) (lf 18143619751945) (lf 18143619751945)) (lf 64874541793302) (lf 68725987057693) (lf 1144050660901912768)) (node (lf 53328528793629) (lf 106115557171361) (lf 1925349) (lf 3162443)) (node (lf 25841275035683) (lf 1925339) (lf 1925291) (lf 126454038577176)))) (node (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 468400752277356552) (lf 14832738445) (lf 132507057627309)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (lf 62125695639569) (lf 119311441764505) (lf 8389615723)) (node (node (lf 10404368998033204142098) (lf 16107995248) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12617998490) (lf 139103053717661) (lf 3260687)) (node (lf 106113677910169) (lf 116561924391109) (lf 16040911047) (lf 3228009))) (node (node (node (lf 40134926016521) (lf 102266124582956) (lf 40134926016521) (lf 40134926016521)) (lf 129204227498147) (lf 53331750363153) (lf 110621361578709332567638062)) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607889) (lf 136903761928345) (lf 139104060407996)) (node (lf 121506840682651) (lf 139101174472885) (lf 105785658228184424664121374) (lf 3211553)) (node (lf 225203073663139875) (lf 44535120453641) (lf 128108608659657) (lf 11543830572))) (node (node (node (lf 95118293082253) (lf 105565196386356) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125901) (lf 1744981) (lf 62129856716849)) (node (node (lf 2080579607) (lf 1867983) (lf 2080579607) (lf 2080579607)) (lf 29140413874196) (lf 1810525) (lf 16980582641)) (node (lf 270367) (lf 8523358239) (lf 53332622934096) (lf 3244351)) (node (lf 95119098552483) (lf 745549) (lf 9150666052579047833768) (lf 17046757502))) (node (node (node (lf 927837191354318982) (lf 12482895930) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 65427317907479) (lf 8523817079)) (node (node (lf 17593863929864) (lf 138552693194836) (lf 17593863929864) (lf 17593863929864)) (lf 101716973658265) (lf 68725718491165) (lf 3195139)) (node (lf 18143888220177) (lf 12953526449) (lf 1925283) (lf 3293515)) (node (lf 56628003282983) (lf 6241787981) (lf 68726792478765) (lf 92369446043676)))) (node (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 647239) (lf 139104127393965)) (node (node (lf 3025491222364862709779) (lf 131954281152576) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91882494649641645491191824) (lf 136903762043081) (lf 8523833435)) (node (node (lf 120409073885339) (lf 131956831289446) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 9298167940976811278492) (lf 3195157)) (node (lf 106113677893777) (lf 1630279) (lf 62129454243913) (lf 3244399))) (node (node (node (lf 9740205152083120300036) (lf 11543371820) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 140203907735783)) (node (node (lf 83418980732527781374738436) (lf 123158724870216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 9150593986187843141784) (lf 572024230805094494)) (node (lf 121506840682645) (lf 103915996946589) (lf 123710025195679) (lf 3178789)) (node (lf 1400995) (lf 468414498119122952) (lf 136904835915977) (lf 1105987))) (node (node (node (lf 112161729937549) (lf 116560312827956) (lf 112161729937549) (lf 112161729937549)) (lf 8707655931444491223180) (lf 50583239802900) (lf 508967238280806448)) (node (node (lf 10256777031044749778962) (lf 16107823216) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 846777897163456660) (lf 68725718605909) (lf 16980517057)) (node (lf 778271) (lf 8523309103) (lf 15101321437) (lf 3350935)) (node (lf 125905692565667) (lf 745539) (lf 8255283307) (lf 98966247473176))) (node (node (node (lf 5435957261) (lf 123157785346106) (lf 5435957261) (lf 5435957261)) (lf 35737416622125) (lf 531476438915268630) (lf 8523800679)) (node (node (lf 119309428007061) (lf 126458199326806) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184553) (lf 123709890978005) (lf 3285391)) (node (lf 53328528777233) (lf 565315) (lf 15369543845) (lf 3277139)) (node (lf 10847144907794660253730) (lf 7315497029) (lf 68726792233005) (lf 105563585773596))))) (node (node (node (node (node (lf 286739) (lf 117658213859356) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 14832771277) (lf 130307900350637)) (node (node (lf 5436088337) (lf 138550948364346) (lf 5436088337) (lf 5436088337)) (lf 26941055115281) (lf 122060287959190) (lf 974935)) (node (node (lf 7969822186296669536392) (lf 15302656096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116998273120764056) (lf 123709890928845) (lf 3211529)) (node (lf 53330676293649) (lf 46734143692805) (lf 61029942616135) (lf 3342685))) (node (node (node (lf 1630343) (lf 15302197288) (lf 1630343) (lf 1630343)) (lf 58827831861283) (lf 1827023) (lf 69826572574827)) (node (node (lf 29139004465171) (lf 14227767363) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766697) (lf 123709622493337) (lf 68727732019293)) (node (node (lf 51129237069837) (lf 138554572243056) (lf 51129237069837) (lf 51129237069837)) (lf 103916399665309) (lf 69825498701915) (lf 3277079)) (node (lf 8264866511433774596240) (lf 127008023060679) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 756688309946753158) (lf 15302230060) (lf 756688309946753158) (lf 756688309946753158)) (lf 216197523944275980) (lf 8855446076609906966672) (lf 9372026984762365821102)) (node (node (lf 117110136316053) (lf 139651399532616) (lf 117110136316053) (lf 117110136316053)) (lf 417811) (lf 8255168603) (lf 17114833089)) (node (lf 8117288054694580748428) (lf 4362559535) (lf 8265145767599913156766) (lf 3309863)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 136904835899593) (lf 14362402902))) (node (node (node (lf 647215) (lf 131953475846196) (lf 647215) (lf 647215)) (lf 3288719399) (lf 990910679573102740) (lf 1007735)) (node (node (lf 18143619768341) (lf 17047347326) (lf 18143619768341) (lf 18143619768341)) (lf 417831) (lf 53332555767837) (lf 16175079617)) (node (lf 1318945) (lf 1581121) (lf 15101272225) (lf 3211591)) (node (lf 125906229502117) (lf 1794253) (lf 16040960235) (lf 13892780056)))) (node (node (node (node (lf 872488965) (lf 131951865233436) (lf 872488965) (lf 872488965)) (lf 468400752277372964) (lf 15906480325) (lf 132507057823917)) (node (node (lf 14026940553) (lf 12885549120) (lf 14026940553) (lf 14026940553)) (lf 62125695672337) (lf 123709622509781) (lf 16711884985)) (node (node (lf 32437673631771) (lf 138553498501216) (lf 32437673631771) (lf 32437673631771)) (lf 549471593488007194) (lf 139103322218653) (lf 3162383)) (node (lf 88521357631641) (lf 125907840344261) (lf 531485236149411878) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 138549740404776) (lf 40134925950981) (lf 40134925950981)) (lf 96218878664867) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 46731190542357) (lf 15435874371) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 136904298930377) (lf 68727664902236)) (node (node (lf 414348759850500108) (lf 139654889193596) (lf 414348759850500108) (lf 414348759850500108)) (lf 139100906021021) (lf 69825364451415) (lf 3277083)) (node (lf 2617548835) (lf 44535120453701) (lf 13282160193960348811304) (lf 10201653272))) (node (node (node (lf 42334217805837) (lf 138550008840236) (lf 42334217805837) (lf 42334217805837)) (lf 486413501586505740) (lf 6107619411) (lf 62129856946225)) (node (node (lf 116560313385109) (lf 14362992726) (lf 116560313385109) (lf 116560313385109)) (lf 29140480991253) (lf 14832853147) (lf 17114734817)) (node (lf 8117414157133615890572) (lf 532511) (lf 53332690051153) (lf 3178801)) (node (lf 10773096719422698307588) (lf 8560262142083443769480) (lf 136905372803241) (lf 16107233392))) (node (node (node (lf 1302663) (lf 105565599039546) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 1761367) (lf 1007667)) (node (node (lf 17593863946260) (lf 126458065109076) (lf 17593863946260) (lf 17593863946260)) (lf 106115288703145) (lf 68725718556749) (lf 1135043461647171776)) (node (lf 35736342749209) (lf 12953559225) (lf 1876131) (lf 3195211)) (node (lf 2751782947) (lf 128657491869900) (lf 1941613) (lf 131951596797976)))) (node (node (node (node (lf 1409392645) (lf 94569274638376) (lf 1409392645) (lf 1409392645)) (lf 6789194545579406164104) (lf 15906480269) (lf 139104127590605)) (node (node (lf 5570207763) (lf 123158187999296) (lf 5570207763) (lf 5570207763)) (lf 62126769446929) (lf 123709622509769) (lf 8389615707)) (node (node (lf 10404369013426501148690) (lf 16644866168) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103366643761306) (lf 139103053652125) (lf 3293455)) (node (lf 88521223381137) (lf 125358017413317) (lf 1071984270166769830) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 105564659515436) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 62127843385361) (lf 110621361574202983892762670)) (node (node (lf 29139004465157) (lf 17046683715) (lf 29139004465157) (lf 29139004465157)) (lf 8855234388183685070992) (lf 9150593986187843240136) (lf 2089087)) (node (lf 121506572230805) (lf 106115557073053) (lf 105785658223678075989245982) (lf 3244321)) (node (lf 11208532131) (lf 57729796874309) (lf 128108608659625) (lf 12080701492))) (node (node (node (lf 112710479126669) (lf 12080144436) (lf 112710479126669) (lf 112710479126669)) (lf 130303739076749) (lf 51132995624981) (lf 62129722499121)) (node (node (lf 5838675991) (lf 15435874383) (lf 5838675991) (lf 5838675991)) (lf 3557064724) (lf 53332555817045) (lf 16980582625)) (node (lf 6375612447) (lf 483375) (lf 53332622934048) (lf 3277119)) (node (lf 99517145063587) (lf 876621) (lf 9150666052578913616040) (lf 85772107743256))) (node (node (node (lf 1187857) (lf 13893058618) (lf 1187857) (lf 1187857)) (lf 1071953480082866342) (lf 531476438915366982) (lf 8121147495)) (node (node (lf 101715094462613) (lf 139652204838996) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280873) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 35736342732825) (lf 12953526433) (lf 128658297356450) (lf 3342667)) (node (lf 6912548903) (lf 7315529805) (lf 68727060930637) (lf 94568469331996)))) (node (node (node (node (lf 4630814725) (lf 13892911144) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 778319) (lf 9298240007368016167116)) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 119311441666201) (lf 8255266875)) (node (node (lf 119857371906203) (lf 136354877866086) (lf 119857371906203) (lf 119857371906203)) (lf 106115557187757) (lf 9298154428528259072156) (lf 3277077)) (node (lf 123705863938193) (lf 56630687899719) (lf 62129454243881) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 13892943916) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064422562) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 83418980840614172431630340) (lf 15302459464) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 3557187619) (lf 9150593986187708924056) (lf 17114710238)) (node (lf 121506840682637) (lf 139100905971885) (lf 140202833862871) (lf 3227941)) (node (lf 1351717) (lf 468418346611163144) (lf 136904835915945) (lf 13422878792))) (node (node (node (lf 253969) (lf 117659824472116) (lf 253969) (lf 253969)) (lf 8707709976289488486540) (lf 46734747664404) (lf 508967238012370992)) (node (node (lf 118208171548823) (lf 16643981391) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524836) (lf 51133398294557) (lf 16980385985)) (node (lf 10671579287) (lf 8523309087) (lf 15101321377) (lf 3178821)) (node (lf 125906229436579) (lf 876611) (lf 7315742763) (lf 102264782405656))) (node (node (node (lf 2214731785) (lf 15302344762) (lf 2214731785) (lf 2214731785)) (lf 35737416622121) (lf 122610110881991) (lf 8523800663)) (node (node (lf 119309428072601) (lf 131955757547606) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184537) (lf 123709890977949) (lf 3293443)) (node (lf 53330676293661) (lf 581699) (lf 128108474179749) (lf 3342675)) (node (lf 127005338443943) (lf 7315628109) (lf 13429788193594314408012) (lf 10469531676))))) (node (node (node (node (node (lf 1161964990027153412) (lf 123155772080156) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 22542605918217) (lf 15906513101) (lf 139104127639725)) (node (node (lf 5436219409) (lf 139650460008506) (lf 5436219409) (lf 5436219409)) (lf 62125695672361) (lf 118761685827734) (lf 2039929)) (node (node (lf 7969822190145161576584) (lf 126458870415456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116994424494424216) (lf 139103322218709) (lf 3227913)) (node (lf 87045020344130017658339344) (lf 11953832472922519257092) (lf 57731273252903) (lf 3211615))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 1958095) (lf 62129856929839)) (node (node (lf 46732801122323) (lf 14362001475) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 136903762026697) (lf 68727664902236)) (node (node (lf 51129505521685) (lf 139654083887216) (lf 51129505521685) (lf 51129505521685)) (lf 139100906021045) (lf 69825498701911) (lf 3326231)) (node (lf 8265006124671624773776) (lf 1035941177416278150) (lf 66528037642281) (lf 3219847))) (node (node (node (lf 900803498022609030) (lf 126455380754476) (lf 900803498022609030) (lf 900803498022609030)) (lf 486415151055323172) (lf 5839167571) (lf 1974385)) (node (node (lf 117110136348821) (lf 14227767375) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 6107586587) (lf 17114800369)) (node (lf 8117414157133615939732) (lf 4362559519) (lf 9371954918371161129118) (lf 3195179)) (node (lf 24741763391493) (lf 7969930299079227113608) (lf 136904835899561) (lf 15033491552))) (node (node (node (lf 1216014783430770704) (lf 136351522422836) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 401455) (lf 120960776315028) (lf 974931)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (lf 417815) (lf 68725987057741) (lf 1144052860462170336)) (node (lf 18144022470681) (lf 4362477601) (lf 8302034753247350751392) (lf 3227975)) (node (lf 1026915284316102818) (lf 1925325) (lf 15906726059) (lf 116558433779736)))) (node (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (lf 468396903785332744) (lf 13758931085) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 13893107776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 119311441764553) (lf 136904768684216)) (node (node (lf 32437539397651) (lf 139653010145376) (lf 32437539397651) (lf 32437539397651)) (lf 103366643761306) (lf 139103053717709) (lf 3211535)) (node (lf 106113677910173) (lf 125908377215173) (lf 531481937547149350) (lf 3342687))) (node (node (node (lf 22541666230281) (lf 139649252048936) (lf 22541666230281) (lf 22541666230281)) (lf 102816082665643) (lf 53331750395921) (lf 69826438324327)) (node (node (lf 29138736029701) (lf 16107044931) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 123709622395033) (lf 8389492828)) (node (lf 414347110381682700) (lf 106115557138605) (lf 69825364418591) (lf 3326235)) (node (lf 2885984291) (lf 57729259987013) (lf 132506789404901) (lf 10470088732))) (node (node (node (lf 9887797112474236461060) (lf 139649520484396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 486415151055273996) (lf 5839151123) (lf 62129856913489)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 3557179428) (lf 14967070875) (lf 17114734785)) (node (lf 1302559) (lf 1040449) (lf 53332690051105) (lf 3260721)) (node (lf 10773132750418740527108) (lf 647245) (lf 132506789159081) (lf 16644104312))) (node (node (node (lf 1433735) (lf 12482797626) (lf 1433735) (lf 1433735)) (lf 909359) (lf 47834326425623) (lf 679987)) (node (node (lf 13745371906056) (lf 131955623329876) (lf 13745371906056) (lf 13745371906056)) (lf 106115288703129) (lf 51132995575837) (lf 3162371)) (node (lf 53328528793625) (lf 12953559217) (lf 1925351) (lf 3244363)) (node (lf 56627600613411) (lf 1679437) (lf 68727060930667) (lf 138548666662936)))) (node (node (node (node (lf 2483134469) (lf 98967321215016) (lf 2483134469) (lf 2483134469)) (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 139104127590573)) (node (node (lf 1812127763) (lf 15302393920) (lf 1812127763) (lf 1812127763)) (lf 91880723694654925561987088) (lf 136904298930391) (lf 8389615675)) (node (node (lf 102815008792731) (lf 16913301628) (lf 102815008792731) (lf 102815008792731)) (lf 103366643761306) (lf 9298167940976811344076) (lf 3326223)) (node (lf 106113677893785) (lf 125358554284229) (lf 1908841) (lf 3309933))) (node (node (node (lf 9740061028098951421956) (lf 11543273516) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 102816082649251) (lf 62128917192721) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 13422420040) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827497287824) (lf 9150593986187843240088) (lf 8523833455)) (node (lf 121506572230797) (lf 139101174472877) (lf 123710025195735) (lf 3277089)) (node (lf 11476967587) (lf 468418346611163204) (lf 132506789404873) (lf 12483354682))) (node (node (node (lf 112711552966797) (lf 109963242962996) (lf 112711552966797) (lf 112711552966797)) (lf 6936768500368374268044) (lf 46734814781461) (lf 508967238281003088)) (node (node (lf 5838659603) (lf 15436734566) (lf 5838659603) (lf 5838659603)) (lf 103916265447573) (lf 68725987057755) (lf 16980582593)) (node (lf 253979) (lf 483359) (lf 53332622835744) (lf 3309887)) (node (lf 125905424130211) (lf 745551) (lf 1925227) (lf 92369177608216))) (node (node (node (lf 1140957193) (lf 116560715481146) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 531476438915366934) (lf 8121147479)) (node (node (lf 101715094462601) (lf 123159664394326) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280857) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 53328528777241) (lf 12953460897) (lf 15638241477) (lf 3178833)) (node (lf 6912532515) (lf 5436448781) (lf 68727060930605) (lf 98966515908636)))) (node (node (node (node (lf 1122439) (lf 116559507521576) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 909391) (lf 8855504637150434525356)) (node (node (lf 15944596496403) (lf 138551351017536) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849709) (lf 136903762043033) (lf 8255135803)) (node (node (lf 119859250970779) (lf 138553901154406) (lf 119859250970779) (lf 119859250970779)) (lf 106115557187741) (lf 9298167940976408625308) (lf 3326229)) (node (lf 123708011454621) (lf 12027664488512367419458) (lf 66527500755017) (lf 3309935))) (node (node (node (lf 110511187435657) (lf 116559775957036) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 83418980840616371454885892) (lf 131954818023496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557187603) (lf 1794139) (lf 17114833145)) (node (lf 121508719763613) (lf 139100905971869) (lf 123710025162911) (lf 3309861)) (node (lf 24741763391523) (lf 468418346611146760) (lf 128108608430249) (lf 1105999))) (node (node (node (lf 385041) (lf 123157382692916) (lf 385041) (lf 385041)) (lf 8707709974640019669132) (lf 50583239688212) (lf 508966138500743216)) (node (node (lf 86871620378758) (lf 16644694136) (lf 86871620378758) (lf 86871620378758)) (lf 103366442524820) (lf 68725718605853) (lf 16712081633)) (node (lf 14966579355) (lf 1040431) (lf 123709890961617) (lf 3195205)) (node (lf 99517413531813) (lf 876635) (lf 8255299691) (lf 105563317338136))) (node (node (node (lf 3288473609) (lf 126456320278586) (lf 3288473609) (lf 3288473609)) (lf 62125695688745) (lf 122610110881943) (lf 1040503)) (node (node (lf 6789122479188201341064) (lf 136353804124246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 139103053766869) (lf 3326211)) (node (lf 35736342700049) (lf 680003) (lf 130307497435301) (lf 3178845)) (node (lf 127005338427555) (lf 6241755149) (lf 13429734148749316948012) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef2575c0b71531278615789e095872bac44b494387ce250a55dc4d315ea2aec58186cf1036170c57b8b01037a0e04561858096072aec367889688af115c3384aff8bee1aba55dc4d315fe070c0e586ab0d5e2ba42fd85f7014e23644578aba96031aac335845895ff134c57b4afd888e11e257dc5f712252be6218865e95ef28dc1674af5946e256a105c0270415147e2b489068a33147c1f2851895e7241c2b4890495e319a41684aef8d221aaa576c7b700e52bae2b4889895d328dc1684ae78bd208ea0e9c00b03a608c412b4ae5889a148c23a4ae380a606540a64ae18d2a1a4c1f04adf8f4a1bbc00347618f461d8256ec0b3016e061a56dca3f0aa615540a88431086e0e1c0c3875f0f4e1cca56cc4e30cbe10c41f88a4a8e0f1e8c3834ad78826145a56ac68312412b4e342890295a3104c02c49919322019a555c0b715560b42567c51308d52b3634b8acb89d61aaa564c2ed05b52b1e3ba83e0958b0c8c1714ac38bda1aba560c2b905d52afe3e9857512312af6247846695771a54349894695730cc416d4ab7816603ca55ac1bd04292ace25985d100860f2a529c4e308b514de1d2853714a52ac6335845a955f034c0688950955b10c41df42d385a62aae337845a955314842454297873a163a0cec297033a019a553c70f00cd2a9614183689547031416f4aa1818e0b7a54fc05704bd2a762e28918953705f41b44a99888e116a54bc1e305da0b7254ac1e505c52a4e0568a8095231b544874a8f88621562546c76f07c12a2e2a780ec9513060c0764a87893e1a3a542c29106d12a0e1458368950305dc53e4a7f8702117a53ec03501e519d633a892094f7047c0a34a79813a053253bc25f021608841864a75838e084a3b8c7830df70f8437d877094e7015c1304a7183ea163a537c03501dd29b6195823504bd29ae15d895a94d316a421883bc94cf16d410b4a6583ea168c1074a6389fe11aa530c0b305a9297e266811c94bb0bbc52dc31b05b92966389879d0ea9295e00380bb0dde1e9438c4a5583b6002a529c56f07d914de29b848094a306f416742b38f5e0aca527c57100150ace2ba8808836b010c0da42a385660a8c039460f8c1e0fb2526c3a50901292e353866b0d2a1a4c22d845907c202e43b5c3870ed61e943ae46f18de21dac1f041f983f207dc4a84a498626133c35e4a478d221aa2522c5e50c8a09cc1884a438cfe18a42ce893a9483057c2678546947f111c23b4a3d85a219bc22e4a3b895e287a51cc231062128de33686aa946b150c0394a33942a285a4fdc22f1441100e4fd84029463134c2354a2f8c52195a516c5ed0d6528ae1d2848a861f0c3c0c78a29845e01ca513c76d07c12896191831294470d644504a21822e01ca502c0c31409287e0cc8100943b121c3e2470187c21c043ba4237862208dc0054a1b92c60c4250cc963062d285e4b58072942b08bc1884a13895228460618100848b091412785dd0455283e1188314941b138c2ac4a0b8956030c0824a0984620962503c32d062528162898466940715cc1f64a01904a15a441349ff867a27f60ec82e293a7274c3f449fb93ca0f2c1e6838d08890e661cc83c693f313c44fbc6970d5527be33586aa880727bc20141b5843a06d410f49f5894e1a3a4f9c5c9112d27c63dc8575112d27be1e683cb071611124f6c2b905a527ae0d184b1020d27a612b8259082a01624f3c7b90ae9279621084230799278e3d9857510892786150807293bf21843da857493bb075416e4403879a0f2c201839893b7068c08049d9888e11724ebc07313ab08b400549c1896627024e9c5690fd5274629e84848e531e9c39449cf8f9a002a4e6c7cf0015272e269846693930a940ef82ed0429271e4e382a5054e226a4e3c835056221224e2c7b50015270e41287b10ae927062e2868e937f07842e48218937b1ecc00549bb83a6002a4dcc4e508bd1d1e3d3874693670be44d949b78fd226d63d6857493670a9410a49b18c2e1aca4d7c2f305f2214a4d6c7c3119201ca4d5c7b9001526a63db800a934f1b0c44a49a583c60b724d1c5690751268644b81a31209267e158821c933b0314254810493370bbc179881a933323a447a86c911e1265e0af811c932b102c1ca41b5836a002a4c9c06707c22646387898f8f4e1db24c6c3eb0a35262e28484668afb1a242be846893130bdc4c3c4ab0d1d26160f282dc8ba715a42e94983818a0ccc16f4981894a119a4bfc04904c125f6272817d0aa925ee0ae80de92f3149c2aa497782ea0da24bac61712e7144c35949718a1613f41f641d783ae002a4b7c4f10d5525b6033803b0e1a1e94381496b822e0c4a4b4c0c705c5259e19282e292cb1a0c2c649638462002a4b0c4d30d5d257e3b4871780ce1c0438b495d89d615524adc1c5059d2566029808e92af17b43564955888e19c24a9c2bb05a115d62b6800a821f06e42ba410d826204ac025810f021a254600380670de61e9c38746f7800e1bdc37a494f85760b3a4a6c2b9059d252e15c82d0929302741714947800e0f8437a87a30edd251617982e092870fac28e49418d2e1aa249fc0070e021bfa49ec0670532067638687a50e9906460ce819100e524ee0fa858c92731a1406a84788c5707e4315858c926f10b42748558926b1364291855492670e3c23149318b32244a497c3431105) (q (ReplayFast.packedGroup 6 0xc7c41b8b17075600fc1578815161a2104422849d15b60bac0678a7f02012c462698537109219e415c89f710661a8c2298519063e20ec58b868706f21b9c17c86b5102a169c4228a7f1622127456d82eb019e05640808027166a0842588c53709a620dc1d58b0d10812b6e0fa89a294ff04d418949a38ad2211a2a1c6a308a6258458b85190a6e06d419a8b2d13460a9414e86790a85286650c80728a8709dc3518453165214642698543004e007c0398a1913ee220440c85a704222b6c43e45438d46114c5948b310756134c2a180210f7600943d88b0d0f8a127408083c7013a29fa2a1c4d313ee09dc3518453165214641d580731432220440c887b10de21cc2d38b0d10f2127406e8101013a04d422d845f02c619ac56c85210a86154c443864b0d752c3615c8a9916220b3a50cc1171431268e29b8961036a1a8c2298b29165a2cc428c8335162e038c1d584d30d0e0de437382f90d6a268c01087bb003e00943e687b10cf20ae42d3814102021f2424e87c513ee27cc54c838101722c441e485b30f9607d4175820f041a036403f827f06c600e43838752934725843518453162e14dc0da8519066a0de417c86870dce2cb451086791346009c269853712c206d433c86b508a61a8c4fb88811032169c43e8b3310f22cdc2d98b0c966f27dc4398819057221fc0fa82eb0422056459ac27f052629661b18a5900cd1c4e3ce8712966727dc40c85a710fa21bc1d58a9916222b6c1074b1196221aba4d1c6a308a6258429b81b5165a146419a8b1714420de417c8b291662134c0a089f71102206415c887d1346127408080cf05d62b6e0fa856910fd268e35184531442134c4fb887b0b4e21f415c886f0a32038c090887913e62a641c080b9134616cc43f81f505d62b6c1f88b330aa52b6e56d8b3388e2163a4d1cb2913460f22598c40508892cbe21b82930cb92cb635184530a320cd458b82a9007e014c31ec08f080a145c2668141028508de2b4887c836b134c34384530d460b2c3728519036a18f41558335046e007c02086a308a6146419a82ab09a6050418785b68083066c0208661860e0de231ec7d9016627b40de845b08be19ac1c086a70bda21142e08580846f1b940da86a308a61464269868705960aac19a82370c7a0c1c1bc86cf027a04ec33087ad0fa602cc34889ed0d4e06f44abc5ed04c1198615584530d460c3c35184530a320cd415584d30882198413081bd13ee0b4c05987dc8c7b1a8c2298519046e0aac26985cf0882008c3d68219016606f416944418d46114c28c833509a627dc0a0830f0fba02cc4f6845b08be06f433583810d4e17b42c0887c861f146419a8b290cc604cc187414189a602740a082d308b606f4335895704c108de155819b088106d635184530dca2ca428c84d3036a007c31e89f710660c7c11b89fb92d60a8a11bc6a308a6146426989f710660c7c00f8b1f0a2e104c01f8b1716520de407c8143022e08dc039463d8dca06d400f803f0d46114c58b851909a60aac19a8a210b6f1b3c10ec9f7164d06d64f184530dca06d43518b170a320aac19a89fb043a0084080809d028227b40de82610c1a1f2210ec6a308a6146458b82ab066a1b3c31e85b70d46114c58b82ab0a320cd42208a2101c61b3c10e86a308a6146426989f71032221c43f82b90d2207d435382eb0bda21f4067810102822cae52a82609443146433181351431198e58f86630822145a31ec6a308a61464269863d144202740a0866105a62c2e0de82609443134c31e809d161516de2db8b0c93f71a8c22986e50a322c5c1558335093a19e41bc86cf01f618f43e987c50d220ae44aa463d89a619e44fb86a308a61464220863d0b82198443e86639652146458f85170826050c4fd825c8c7b134c229863d10f621e44ac844713e6154c23a838108520e6c1e4463d9652146458f8517080a102c220863d07520f2231ec6130826198c0a1863d14412c2e169845b08be06f4335844707021a9c2f68b0a96530f8c1f4851692b321ec443852710f111062208958836b0ac42e782f903692c9e3558691110d2c9655587f49647008400f87af14761eb257bc0b3153127ce223845892c3258440d89f3016e1fec29b8835111e134c57b8b218a1613f41f689f710da0ca455d4af793e602dc3fd8537106a223444483ab09a6114c35189f710da0ca457b8a4b07de145c58fc4cd06252bde4f988890756134c57b8b11814e02e40e08763160127ce44483ab09a627b40e081c908be116c335844b0d4e1d8e00383fb0dfe0e1c3ad876292c327cc26989f710da14dc41a8961129602dc3fd850b16210c5e09b83169623223c05b87fb09fa0ca41f68abb846a0c424b0c4d313ee21b44b08537106a1a8c44b84530a320ca40f085810816145c26687b9143125862f689608a6f2aec58884d315de14da58ec56910492c6e2698aee96331f2c005453789a60ae4580838112321abc4ad82cf0bda20bc0de85c30b01087633986770cea23943f889030b6e14dc58641b5843a008c0da4b17832e068c28c4b119576134c5888aef124d2c5648d8b138ad2244a588c4d315fd2c3624e83a5161a145c26584808ceb19cc33a4b0f8ad2225a29bc4af074a14dc586c40b080a0f12585c58111f12c260e28824960f008c0128594960b0ae44ad4b0392e21fca57ac7b10b56) (ReplayFast.packedGroup 6 0xb4c22d845f037a07240e0844b0702160400385af0de621fc3d381f506c21c8406d82ea882716ac4fb887310de21ec43c844713e62a641c18385014e0c3c4ac85290d9e220454786ab15c21dbc3b687a30f4e1bd4399800715ba07040f68033041d0c3e2a983ad08e90ad63518453162e146419a81d385f20de20a0c03f01ee074c0a0429f8f8a148424141d3854a0aac13b84d303a61f1c3de87cd15ea10c43e485530cba148431085690f9618a435e87d283a71a8c22982a9053a146419a8b291431050601f80f708a61a1c14f84bd0282008401287c70f5a02cc52984471439050635184530a320cd40a0868705960c3c0cd805306f2074c183429f81ee00fc15c86a308a6146419a84d3053e0be415a87bf0f761f1c3de87b108ae19ac52984590172029c1c18ae1163e1dbc28b87a30822104c53986f504ba06f400382210ab707b40d94457856a134c14f82f90f8e1f2422986870d462c5c28c83350282008400f8101096a1ec457a87bd0f7e14dc35385ed08ae1f342188a8f0aa605542908b1f0dce145c53986bd037a1884169865d04fe0a4c03382ad15b9115e23687bd05721a8c22980e30a320cd426986470d9e1f4c22b85af0f960d841af8b1f0a2e29cc0de82d3014e14fa22bc46d0f7a0ae4229836106be115c0de82d3014e110429fc1f505d62994106803301b60a6c392879d0e9d115e53983930b0111062b487ca856b1a8c2298519066a2c5c5108b1f00a6145c208800b0462097214fc6a308a6146419a8b1706f103de01f853709a6222444687b9111622544fb886d01ee1f7c05989ed14a6117c44b81bd0cd611241c08383070a1a9c2f685810b2e0a7c13b82b5103600d453781c1156e08440c081f1155d0ad62cb8679111a22244e385b5151e17bc44c816f03020f843158990853f1a8c229829e81ef1a8c34380f70dd9061e0338187055b1c343d28730853f146410ec32912c6096207bc6a308a6146426989f710da0ca43dc8b2901ee0ab414f8a1881ef1a8c229851909a627dc43683290f722ca40a088970c1a087419480f6843b183428c83290f72198c0298b2a836b18340f0858081ef04f40ca818d1452097201fc53709a60eac4b081b5007e03dc33c821d106e20ec41e88490fb202cc22089710bae0b4c22d845f0cd6112400e82b50d4d0876269821d08832aac22087d5101a1ff440087f301660b4c22d81c9038219ac2258449000e1a9c37f85ef0bea1c02220caab0faa02cc169845b08be06f433583810d4e17b429f8808843b134c22082a508ae08744b8856b0f91087626982a508ae156c10e44578fca115c0598495153223322adc2a9053a0cd40398117062a08d44b84441866a067c34382cb0882198222bc2b90fca207457b88cd0ab6234a220c4d308ae110436889f70fba221c059869105a6117c35381bd070217b443e853f8b92160222bc42108461f94059845b08be111c1c088cd092a234c2e483c488830cd41f440f789a603dc5928845107a15ac4b840f78cf2115c26981b5095e03dc152856305520a74555880d0f5e1fcc03982b90b4e1b443b586910882201406e853f0ec6120a22bc4d3036a12bc07b82a50ac60aa414e845709a627dc44088190f6e01cc2c886d1110d16462d389f7095e1a44220887901ba14fc241839b074a164443f4563903a0ae436888e50d22234c2ad84411199156e21184250906033c17581f50ad2235a22bc0f7053a0aa419a80e31432048431e40f789a6115c07b831d155627dc3fc40f78d46114c58b81b506f20be436885630ab603da3b5c813046f02dc16840f78d46114c11b8943095e134c555880d1606204c15c85a70d22202422088050ec6120c06780f705d60f340fa85b310151d8e1cd83a5101616460fa86290b21115e22b821c8c7b2c8c4b881350a8708d418a421d8da20872244caef11c9110615c844088af1a8c2298b170ac60cd41bc82f90ab61b440da8141095e134c15c83e90846236c40e88e50b4e234c22b80f709120e041e285b311ae07d428ec6290b19122621189f30906233222bc4af1476279406785b305d607d446b444193e6115c54c43e9957625c210ec4d304390f8e1d28488846f0f8c1f4851c808308dc43f403f8a6e25840da83ab09a600fc0208837107621243ec80b313da116c22f866b0892007435385ef056b17d4138c76b07c104ee0598ae880831a8c2298b290a320eac2698041056a063c09d8277054a0a742a1807282771a8c2298519056a04ec09e816500820eac26984410f5a09c43d880b3156e150c10482d28883134c4fb86a308a6146419a830f0fba220443d886f10e602cc50682d3085a06f44ab8a4a856b010426989f70d46114c28c833516520eac15a8277054a0a742a18a170fba220443d886f10e6110440c45438f7e1eec3e387cd0f5a1ec4220c0b30b4e0b4c22d845f003a0704225876315b10ad602084d313ee1a8c2298519066a1a1c165837902820c1c13884410cc6172443e4271803e008c4df87c880831a8c2298519066a1a1c165819b0552014c020863c807f1a8c2298b290a3214dc4b081b50756134c58b8543106e1ecc4248679057227dc419831f162209dc01f8a7f102a0ad42d38b0d04e2210418a8845093a2b6c09a82eb0422033c013810094ff0c7c1508a16807f134c33c82b913ee20cc35184530a32))) (q (ReplayFast.packedGroup 6 0x98412c887d00a60464066814681f30cd407ac68705960de41838453059626ec10e408f846e00fc04780f50b2221d207ac2b90cf2108421280f50ace1b4424c88e5119a1a444aa40f5884a109c34386a301ea1af437340f5866a234c306800b14aa2822047c237066a00fc1bc82f901f21b4437280f7011e19e407a41ff83ea083a07ac2b9028a1a4407a816393ee158c4a940f58c7a03d44f6887d013a174a07ac1bd14e6096443e8119028e03d4005822d046601cc0b183ec82331bfc4eb408f8cf217b404782b90bda04640a2866307d105162c88886823317b44a989ed1032221c44081c903821a441f4887d09b613b428c8361023205240a3825301ea002c0b1807304c6051429086bb0c4218a413a81ff10fd058e29d81628233133c08c814504c601ca0a2c5a710e621bc21a84290ace12bc24c8871062e21e2047c06b00a6023c0a48429023e12fc0a2886f10e6206444388810b4e0fa432b84ed0c5a0d8421a46638d22158a31ec05315c6098404e81bd13d9115e2d38912862f111c18b89d8886b195c32f86250526264a18bc435075a019c23c871101ae1bda07cc237066a0de417c803f01ee03e422b863d062e138c29b887d0ba6027407d80f51532002c52a887904b212141168a348ba705340a380570dfe174c039445781ee18f434386a3046e0cd43738679007e0de417c80f701f2038c271866313ee221c22b809d029a051c02b887d0dfe1bd403946ff82320fb40058a550466096237ac0f709c627dc11b833506f20be443e80f90ba7275452a825888af138c4fb8a53088e115c43e40f981f21b3c2f685d3128221ea2e9c5ed09c61ab44fb866b10de21cc40c88810b4e294c22c80b9014e2b6413f8293001606ac00386ff0de61d6c3d387750e1e2b84033842d141a05542a9431780d6014c5718149013a03ec07a810b023e133c242831710f621e42718a9881f317b434386a30dce174c27189f707d2221a047c05315c603e404746ef8a421af2356c4e30d4d198e0298ae304c202740de82d28c7b164443d45d38c1a2412169c4e305a514fe53b8148843b087429f85d28c57001c0e686ef0f4a1cea18bc69705760c5a09ec4f1027908de11b87fb0c0b02dc4a5453f865214fa2e9c329019a05322dbc113061908de11b859110d9051634b82b905a202740a2810b062f0c3435482cf044217b418b459193ee1a5c15c867905a2158e22a86708a7f094c188453789c627da28cc6190c0a0fb228bc3e10c621db43d3879889130f9c11d441390ea2bb21f4c6910d590c5e0de825a856b02cc16842a989a627da150c329146508de3dc80f78652286a01fc53701ee0ae401f82370fe900fe29b80f7107a00fc4b8856b10890a7608e8312827b02dc57440f7827a00fc36884d313ee2c9c2698aab063a03dc3e083e90f5d053e57787d281ef134c55580f716361b4440940f78da203dc269848905520a7418e8a188283174c2c040f78da20c7426980f711ca1a4435385ed11a62cac09b831281ef0c740a08971046a03dc12e414189a617b4353869112e2181448c413d807e134c4478aab16421fea07bc329062d00fe01f853709a61a1c22986a3165203dc4218839108a050425e87d9016627b4529845f037a19ac22383810d4e21042f68581027a20e43d985c30b6a21241d38431090214842a9413d902a00d4537813d019e212453481438736121a0a0c6a308a6146429b88351086134c4fb8833063e20e43d98121165205040a18277029e20542d582a1109210c42a9865d0a420abe31086bc85430c7c4fd414f863e0a841578a16828714dc26988350d46114c58b80e310760de436782f9109220542d28431151e154c0aa85210d7a188432e827f0526061a0a0c5371086134c41c88450cf220d442786910d4e0504420814f04ee050c42485a50862197431489a282871a8c2298b170a32210c26989f710660c7c3d98b2905620a8c40a811701ba04f40b1809d09962b5c0a1414f8a6e134c42786a308a620d458b851913ee20cc18f868703a620543738537107216ac26988430cf2050434886a701c6211415c883b106e191c09e80a70b6e14fc4d14141888e27cc293830e827b16ac2f688450cf220ec41b89ed14a6117c0de81c90382112c22483810706001c2c086ff0b5e1d6c423877503ea16342ec83e081ef19e4351845301ee00fc59484d30d0e27dc0a0887110f61edc4378873027a0aac152829d0552220440c80730862053c2a982b50fba02cc54c85910d6a1b9a15ac13d04ee134c01f89f7028221c407b82ab1102169443d84310cbe17b42a985210d46114c28c8b290f6e0aa414e8073031e0a9440c887d066a104c06e8163099a145c52a83e7153e15b411e413d8282134c01f89f710fa1a8c229851901ee0cd4594868705960ad43ee80b305a6116c0de866b0d4e17b41308a73027a145c265866113ee1f74059845f07020b4c0de845b0cd61a9c2f68581088e21e422984bd0f6e16d41d38480856b00fc35180f70282134c4fb887110f60ae4439886f0d0e0ad440c841308da158c44086e708622a3c35a855302aa16442db82ce855b0ab403345b7814e02e40e080070d562c0437f86950d260e0c380459185a6116c0e481c10896112400385350dfe1d6c3c7456389a603dc0a085b68a7f0d841af853e88af27dc40c82b910de) (q (ReplayFast.packedGroup 6 0x28d453686b313fe0a1c3d449ff94da29fc36289ff109d29fe3fd82e3106a29de12a814c8f5302b419e8a6d013a1ea2536c333067e1fea3d4c6b30f521b1448c86c505c607743a049ff93fe1d023d4c5ed0ff60b8c0a681bd009209541278834867b02b404e818312aa0da4141833d05c60cf43598a6d0f521b044244a6d83ca09540a68808800329043be8359000200bc4238a55134e29a60bf80f28003000452a8343134d295636286dd121d269e4d388a09453288449386d9121d288636186c11211276620c841f0cb90cf619e833f0fe9223630b89128eff1d841c3462783060512000c679000209c60b7822582b203b20f5c2c70ce100061a18000828b106420e8556800326fc5258145146a169c000827f0c4e07ac37e842d09c2197c1fd845e83d7169c112827f137e292c0f5866b08ba14c41648270844b09fc01a8431042209b432e41eb8f0e09fc2d389bf044a111c22585330ab6023401481ea8c4f189c32c85ed0be21acc199833d106907ae4df8a4b158e1bc43ae81ea8ab707c410841eb8e2a26fc525893f03d608441068035070e26e40898a20844b09fc4df8a4b08ba14c411282c90ce20b1c37b8adf151a1d74313865d08620e1a164c029003a084a112c2c90ce1051647186c5111900064df8a4b154e0004335869d0a621bf2000c2330f162a9c31a875d00020b0452585a70e5226fc33884470a66023437e8225005203bc079817702260c342ee85e10cae1544174814508bd089639489bf14960334112855b15260e1c4dc455b822628842ad408d885a13842a94001800a0004164808c8a63116c1fc845c89ef28a431a82330efe1e2c298844713b2116c1fc84f694970dfc1bd845c948b09dc1064a4186b22904059886b14661b0c360885f12aa2192520c34312a628ca51aca3511421b0444d4a358d8a1b6c4934a3390d61b1442947a98f52213a046c7a3011928a622484c108b502260c08088944f112426a85250991288616381af0619287619c86b2943718d4553875d019a112c22d845d07f20e1a50cc2ad031502360468aa6942f107c20e86ba8f470dfc3384089805e0a4c21b80888233197c32c842d0f45023608c80cc808b0f2c1e2808d008927ee48b856d0ebd27ae42681d90ebd275e2d48af893ab18a433d86ba937f112426a845a9323264448a49bb804e03ca301c6030d65268e110824a932315b44e6498f91da15a4475497b869223d24b8c7f510862104223892a92c707144224961868226c21a9c35106a618ca4acc43b0de21dda4abc18302ea201a4aac2911287060c1b4492f8a4e1aea495c0ad09ca116a46bc34910d5233619c814c913b13542708ac68f47189437e477d8efa1e8a447c569123d220e319887f8dfe0e8243cc91d10eb15a448a48718a4a14ac4c94847805e0604079481d806a16a410947e58ad22472111c2230365026e22580d101351f66225845a8f871b5c35f88a08f6f02ac16847af83b20b723d5c1ab0ebd1ea6359861712311e9e21689928f4b00d453447a38f46227449488830d8a0d6449547a38f461e9444f86cb06b224b23d2c6d70d7e288a3d1c86d0dae22123cec2870cbd1e4e55781f104f208423c6c1ed037e083a3c0c41b12be0e8a3bec92f06860d3c44286bf110d05760ae80e08ef722a446789508ef30a042f789928eeb108c39889508a7314e426841d3854a074a3b9c2bd057e1bda3b7c40f08d51db6208840d08d51dae35786a909be13cc3498a8c8ecf042407f849301c1098e34282628ec71f1c005475f8fa2002a3adc7ad00151d663e1800a8e9f1f14005474b8f5e002a3a1c7c900151d063e9800a8e7b1ec4005473b8f7a002a39cc7c107d91cc63df800a8e5f009400544238f76002a1d4c42307510e9e21183a68747106c1d143a188360e821cfc41b073d0e8e1be83a287430df41d0439f86fa0e7a393c75b0eb11c8e3ad874a8e3f1d6c3a0471b8eb61ce238ac75b0e5d1c4e3ad87268e231d6c38f43e18f1a0f82033c78d00cd001e3c680068c631e7431844518f461142387c7a30f251c363d187428e171e8c39e47018f461c8a37fc7a30ecd1bf63d38a26819b1e9c06646f98f4e1e0237ac7a70ebd1bce3d3871a8d431e9c38546358f4a18d2331c7ab0d4119163d486a088a31de422846438efa114231ec77b08a10f863b983e080cf1c5403346358e1a019a319c71100cd001e37e80068c631be40034517883e145a213c4271489174e3038a6c8b230bf44f5445186fe11422a4c41f0c6510ee20c843a870f0dec1c34547883e18c229ac41f0c6914ce20e85348a6310742984443883a14ca1c4c37b071110e620c8438808b007c0224047803e011a210c42108851116210844481c3008407040df8042037a2a2c4270c8508060118200884b10942a3453b884e191221ac4250a910c5e2128544860f09cc57342d3884a290213ac02112f504f655886aa807f04f401f82b284c7111c11bc0d508ed08ce3898066845b138c355421d857e0af40e486f6828b00741074119889619c207cc0b312a5023e0598af0807f00fc11b83350b22286c43a405381aa0baa01fc03f00a608dc368814506b20ae404782b50fb903d61f0898f0f0d03363798006807f023c11b8335007e03d2029c08f046e0cd401f8453059603e42c887dd10f602cc1698a53037a19ac35685ed14e6) (ReplayFast.packedGroup 6 0xb72596c1f505d52cae0bb80ec932b26542334b2983c62b22593c46b0afe1aca592c4a908d12c8618c8311063e047258fc2eb0c62056458dc72501b52c66248848092bf0bd44af4b1794721d7a4afc1df06460b72385c381078d055e0e4870a826304ac098815700a21a8455341f38b1a162c0f9895f073d2c56061846696230e542314b0d805202a40794b0385860b140664af9871e11a2570c3310ff124be33e892e941b17dc354435d852225da020c43703022832003c35706aa18ca000c0070b42010400385a1131e0004003835d0b42169c58a86e50a6e2bca3b8c8cf0ee10d7600080070b42169c1ae4ad98ad22ac62b68b1886bb0d745614a1788a219c24bdc4490ce113d627a88d091af1ff44c9464395ae2ac427ac56d0e61130e1748210800f001c113427d8506250a113c87d0ada26a2003c007136d02262718aee800f000404484f5114a231c42d827d05761a5c5358953059e27dc35480a1015e07041fe80070dee1d2454684c3061a09a4113427d8576229434b83df04fa224446b88ef0dca1b3c47488f50ce6291c4a982cf0bb2028405781c10d7619c449f85270c8509f646388a504fa23a450b897b11dd285e34b88d78bde1aa213ec2bb03060b441b480a1015e0a3c13e8347059e1c2e55381c1019913d634b84f501f21aac43284e310be1b9436688d710a513d634b84f501f21aac271885f0da20d6443544f581f21c2c42940898002022450b88ef15b21b3c27a497b8d9a25ea56cc3431121285e34b8a170d56138c56c47978ea20a6a2ffc5ff07c21e5a0a4c14912092b6656c86e50da20d644934ad992121b3c1ac890e942f0d744f84113861a055c089435d8d2e1aac271835c93cf22d44c94949915e264a3b8c8a913251c6e147853f82fe0da21aec34901ce05241ae856d0e810d76366835b8ada273a0a4c56d0ec5039e48989050d9a2462044c0010d2e052407388910d5217dc41f88eb065e07944a486970d5217bc2fa86ab118e229404484df09d62b1c47486d111ea0d6c46d835d0e2d022634b86a90bee20fc47581e5065e17bc2fa85ed0d56231c4528803058214fc024808911d21b4427ac35911e9022604484d709ea2c0c0b780f28ceb05bc2adc0d301e113d6581899304fe156a0a8c77109e9039e34b8ae70d521aac2fb85ef09e2138c26d8151014602c457689e70cf20b044ff8ad901cd054657689e70cea285c52586f10eba2b1c1658ae115f2054401481ef05d203ba0a8c71f0e36292c0a8893e95f306ac57c4ae185262b820a8c0050896073c22e8151070e0a4c40e467581e62c344678ad90da215a433a4b0d94962c0e017835706aa264a57cc76315ef1b44578c3590e812bb644b89050da20d6448c4ae789da0b262fa86a682a32b840c582c902a229ba570c27f02a6286256dc1e503ba26f250bc8cf0da219e450b88e281cf2b1c49f867903da039c175827f052605644c94ad9919e285c36888e293b30dfc1bd845885930b241c3414985961c2c46388a505220d943238697068e25dc1b488eb100605fc1a286a9154e17b42fb85f50bde1bf441f84bf067615ac0a4470b85221a5c1a3836902fe0d1435486ab0bee17d42f784db13b22b5c05880eb0422084c0d686330e16073a56bca4b13252aee41d883713252ac646888ab132500060008ab110312ade1458814956320b41a1881b0d8a0d644174a938c46162a53fc29506d129d60df86f714db00a453a41bf837e07b41064a6982fe18ca520c6ff147f0e7c2c748e180ae105a464c1bd04251df63cc8534800300044fd426d91c20fb2000c77d000209b43f3488d82ea2a0a136c26d0b42263a136c87704da223447a88c910b60d245358891066e20fa464c88d11ea0ccc1a4889084db21dc52086b2829328fc46480570292047c3ac807100d60adc1364a41911a23d446388a50bda23ac30186170c12185441f88ef147e0a1c25f834911221b74474835b06ba046251fc8c907d9223636286c30d822244474895511dd183e446860e91b700bc0b980f2911b182430a88db07d9183e48988d30c1d1846308888c906b19dc51f4271909218244224255850e0a4441a40018efa000443788730fba095443686c50dba1b6c443887b110209c404e80b3015a028c05888510ff229b40a6804901122904066883386c20d7c55340e783da0b0c17580e7042109c63ee825510da1b1444386db11021b7443d8a690fba21b442888330d0e09c413b866084e321b41388833866e29840e28832867b1dcc54642718b4e21cc43782710c5a29fa138c5a704e226fc19e4a7f945a1962534c86d06661b7443d89bf0db622042d3827114d21acc14388330c2e21f2534c86d0d8a221c1af886d06661b6c44086dd10f61b14443887310de0cf212ac34f04a929060d589a8887300bc53442558fba221c36186c110f625544404001800209521e8c121019509561ac8254867b28b408cc65f023210dc553426d83b229cc1f642558fe21b141a187de83df0834008821080031df45208001013a02b405180b1067a0d645148a550b4e269c148834704da0cfc0a686b305c607bc12a841500ea016a136c8070d86204a0f7c6b305c617b40de865f0cb22074106841904da2a9c31a80670eee1e7c21c83d107aa03340f78534867b0d6419e49ff85821e8a3d4c4d50aa90cf6056809d067a)))) (q (q (ReplayFast.packedGroup 6 0xad44744c8181c60b2c3348c7f12aa283a63fc2b511e531f660e873c98f71a345b4c66916d10c064f086cb01c60b2c1804b9d92aa244a450c1cb17391b5633f86d5114131e63328aca8aef125c28484630aee24624f0c67f157d1f063e089e083b71f040ed43ed8f820fb2151c7c105450a863e082a080e71f0403941918f82064236ac35d124d1b4e33f86d50da6243c4aa892698ef1a0c4054c758d0a2402639c5bd173d31c6247893298df30744e64c6d813a0b42635c0cf01e131a6478880f0a2624a2633c55507e6155a632c669059d318e47988110a221404136427184e21aca630c32b0d6525fe4bf812c98bf060c5414c5d852a14fa53fc18514fd316e49f876898b30284057893e807f0a9401f4c578086265262ac49f16fd314e1ce847498a3127c2414c4f835a0baa506c697141931362fa8c4b89e61aba624c0d70199311e4a882ea988b0bbc5514c43837e197c1098adf086210dc38180389883065c1bc4c1198220b5261fc0fb05b930f633589d49313060c5a4457d818a0bdc4c4857d05c12ae60608ab891a7130435547c18f8215d44694c3b864e0b7a5a0c289168112062468480987307945624c37818e259a61ac1850e2d2b260ef8ac8986711bc2c74c3181220baa617c28913252e962e181e3174930b637e827b05122a9a615c2f105b930a616280d105d5309e17689dc984b14543598615112d308e218865698430bd44ee4b3391d602cc3f44a0f91de21943f6813b1211280e01a82108a33033c076425f93b2029c06641db83720ca450782311406076c12f8b33122d076e0ed851904bd280e5078a029667186c5994a0380ae280a5dac1d91769307e1a78896983b0ca451c4c1b90961b24427489591421b2444a4c199232305e3638912982b168c0fa829698271a142c7498d87ce2632608c0b50ee5283e194811b141d303e253893290e30a4c13f887084830aec18682cf04821aa2606c5c30431302e17782de981309bc35d4c078302301601780f09807019c3cf4c0182360c4a2f3c5e706212ffe063846a97fb0d3c48c4bfb89ce1aba5fcc03501e1182e0608bd88c0307240e086f6855b182c300826c83130ab40c44ba986520c4a592c38f16490a5e34182968137028c04d4b61852a2d8250dca4b1435178e20c85e289ef107427b4b6b828a2ea25aec41f16b91e9e20c87a6965b10745b5493b8d0624ea4f2c67f165921c620e88708807279420149e786522c5a4a4c8e313cd235e46c8948858f200446b4223858e088a04dc2c50135289e34d8a268a7313ec29c4a55818e1d624d3c0c10eb5184652a89a684e31844138483d907a0fb246fc8df07d92d1e0128b46875300941d443a7804a0e9a1cfc39f15252fde2ce829104192e46017802917212cae06a8b2a97eb07643a04bf38cd61aa2070c1f5172901ae035803d01c2041a472c8e507d9195642b859b10b9178e32a85e297e30e742c54bef810a020c32d4bed804200942434bbb8ad221822cdc59b0c522eea5f5c39508d5022e1f38394808f022c0234be98866155a5f3c433077d011e023821a97cb1a4435d4be393ba1d7a1cbc569072d26564ca846897c313ac3574bdf837a0b825eec5f7148d2f6e0ea89bc97b30c9416f4bd7815a13c422d4bd5864e0c4a5e9c1d5139d2f460ea8762979f249435f8926979b224c145884097972244145883e979326ac37089ce978f07543af4bc58ca616325e1c8910dc223ba256c68f095a1ba22f1c7a70ca6178a5e0c0af005603ca10bc4f11531022e10b808b04352efe05b80ab0fcd2ef63488aca97770e7433e858a977316fc1d28594976f002c3a7872f0042122a5dac33b12d12ece34c8670976307a410a4baf8862154a5bdc4eb01562ba226fc4df16f5136626c85250aa52eb62728aaa975718ec35e4ba984ce15642aa808702b618ca5d3c0a505a12e9615882ed042d2e8e00983889743020403e8556973f12443474b9d83862d925cdc1ad059d1de6248846685330d2c1a687170c6a1d343bc84d709ce2d84563829917331a4c2f986a88ef318d43a686ab0d5e1a4c34a8779132617ec14c49ef89c627bc5294b97852a1de62fa877896d319945b4495183e207b44a84b6985a22da4355414385d6163c0678142972b1a0c06a839d08f219bc1754b9389c615525c8cb03154d2e3e24880de971b1a0c06a839d15f92e2e0778b89814602c406644c3898603c25c3c0c713152e1658182ea97070fc44c94b8189ae1aba543c2ff150d2dfe2e3868e96fb135c5bdc6950d552de62738b778bea1aba5bac6ab0d520ff45b9c4d715192dc61b4834d069606144c94b6f8b621a3a5b6c28f16812dae294852313252da604e89ca96cf0b5416780af0ee52d965538633019a1dcc05082d08277138c09d4b638ba227d25afc5ef16bd2d86140877913262d7e34986a896bb18b43128992843b0b5410e82d096b702cc5294b598862166c5174b57954221da5aac17712b92d4e2de859496a303140f282e0969f0e845724b4d8bbe19c25a5c0c505c12d26218855681bf121c06f848082c3186c35940df82c2037a5a3c3a909360e9a5a2c6350e12013a59fc699167d2d0e2238474968306141b44b3f8d36264a59ec4ff08cd1e9e21b87a696770e6c23d4b3985720ad259bc4310b52197259ac66b125d014e0fa80529667181c1f64b3183ba) (q (ReplayFast.packedGroup 6 0x21c2ac483d8ad620f24d2c2f313492b4e1968ad2993f1dcc0e182ce993b149c5d74b25869e27c2445cb251115326e45986910f45145e41e8603108910be3d385470a2e1e8421787169933030c1594c97888e112c06d47d9814e1f6264acc1d1389324e60e874297b3030417b8bd8941307645044c91842207bc01c489589fe225261ac171186930fe61c81e5187d31f663e881498b7316c1d04ad382362b4a647c085031130460418c10991b07643a14c8b8ce21adc2c64c8983ba1cf2641c6f716d53206265846682af0d140ab4c7b834e041a63cc1e30e8530f661e847698ef010c63ac38f0b920f2a431c01f0209195632a88629847030c6114c7385222a6a637cba1042131b6191884c9847272c57749f593ce27d2592cb25112d17064e28c2310610f161c785c1078931ae19382dc98cb0c4c62aca5f08cd308e1958a389823021c2ab47a98a4a1ea25f4c7990a912e9e227809108f12e7e554897c8cab19544324b6983aa1d625adc52708f52c761ce859f0b1d06560c68194962710ac2a94b0f91fe12ac4734af39742084a575c37d06fe229c293847495bf01f40c44ad585120da2569c503028d2ac64d885030a2a2a762b5873882d3137c5cc8aa5158e05a40bc8716950f13945754a7382f62fa23c2c7850f4213e41ef854693eb180447649e7857e2e9a4f0c32b136126664218c1d0ec5247e2aa8c6709aa1bf2441c41b110523b660882ce911f30743ac4879884a122a43acadf0e31208604489168fd7279c42645bd83aa2732047c679011d11ce28a80550299076e0ed8762811f023c2de84728cd319a442546898a821af21c9c39300ae102c0a6466998de203a2dec08f10e912fe0d0819300e5023e04786cb13ea023c2b486cb19250ade2498a04811f023c3418878811f023c15b84bf16b616f417f849f16fe31ea2dec6830fd512fe15b8c8d0b7a15a4543899881bb040c08480dd007a01ca180c2ff18a906560ca8072856f278454e8c8f06020adc1d386bf123e31ec3648c8b18f231dc25f8ab111d912fe24f8b19018619a215bcb0f13c20adc25f46658d8e1b2448444bf8ad2305a15bcb1d13c21ad42b4868913c21afc2b486470522199463281bd111e245c35485f50bde17b463c880912c622ac468856f097e0adc1f644bf897e2dc215bc3290ae22a7c539822f056e01a400547c38a021f0a180c9e1153a323c24f8821060231ea558c66504590c0633286c90d7e322c48f8301045a23b2410c56910412a76047868313a52a4628288de91330abc32d466988d2150444c43018cd20e3c1804a0f845a23aa4fac67f15a9266604787e89313186c28a86b292431694611491b8c3608ea488c6c1124523ee5588910913315ac3e148958a1e0fb2417c9130b4a22f2413c50f09fe2392410c5710e851f0e1c883ec8c330e4430c85808dbf15a41d346d58d861b34492408f8cf2023a369c8ff090314f424045cb97da002a28fc7810775023e0478915011e15a4239c68312390c066368468811f19a4343808f0cfe0c04239851f0b951a263e189188a3f1a0c28f8a0f0d921a3c2de8906811f023c09d868911d6023c09d86890ad223b2344c47306022d8c07186d30d1216f41d3868301be23ea369c6d306022e7c48d46d3860211cc5bf849115e515de04e80ec811f19fc2bb808f192115de23983010cfe147c35f8c7518e6247a28fc6830d0a24846398902895b099c5b244738d0e19fc3348473095a15dc364851f0b970ad44cc451f920a0c042e58b9f0a3d15de25683010cfe19a4417890f0dc61b7c36a8813123215dc15a88f48aef128c3478b6f12421a042bb8902895b11cc09d84ad0d961b1c23986d30d1232645b488908da712b436583010da622445cf88970ad22262369c473095a1b1c3698825060212b423986a30a961b1c6408b9f0ad22082369c3010d46152c6408b9f12aa2c4c41344ad88e619fc256813b11e912b625685cb8d122da2256c67f06022e7c5694473895a19fc333854b0da61afc36586c7113e20b44618bcf030600d44c4852108e62404640849118d61212239c03508e603c2256c3010cfe172c4fa84530cce1a8c25686cb0d8e1b246418894895b199c351890f0dc61b7c54e84ac8ccf199c548892c93eb1a1c33f899913ea171464987c38d922412333c6bf0d9224322e5c6670b9602cc52985cb08a619fc36986bf0d8e2f3c3658c89113d1b4e33f882f125a1b4c3e145cb8602325464b86890b8a172c64986cb112e3266351854b16d2320264bc6a30a960c0433f89f511ea1b2c3638c811121325633f8c9113ea171464986bf122d324e33f8918992323d435f88f2991f1a0c47d8c8d8ad2246a645c683120d247e341891e91db1a0c4764c898c8e152c6404c7b8d0624425adc68311f52266449868111312bce341856911f5246e34288f8904f246c34088fc9043209c340882091f71a1447d4a0f8922128c34288f68a3f23dc340851e92c70d0c113488f9612258c40a430193c21b24180868315e50c06071888f13c21b1c36482cb0d7e1b2c5ad830118f6283c101813b118e229463fca7f0532250a63dc66918fd223e63d888e990f24e4299488f93c21afc4478916990b15642608532911f278435f8683111d32066408c8496b719fc3338895113e2d6c4484c839906208c642c82d0276207a641c6691902) (ReplayFast.packedGroup 6 0x2894400810b02ea02b4278812a899f0c9451c8730898f0a2c2fb865a860f19dc5a142a1899e265a114c09d15321d3a0c8c191004a1d3c29e85650905028e66280a302ea0a846848bbb0542028c1a581d102ca05d40c18d0902fe05b4114830712ae20243668a95101a027426343079a120c4411a8c01060e0fbc1f643079a123004188823514721d8c0e883ed0a16015c0a6809d15ae2d7c36689ce84530744662822916ee3362150c2a10146060c183867703a22e6421c85dc88ab0c941594307847e028c0c1817f02da05d40b28cc5069607445cc84390ee20b1c4a48455064a30041898311022e0c1a22ac8a7132510e6276828e860f14f435e82730bd20c1c1f6800907de142c0398ad700aa29e2150ccc5014605d40c182a11a122eec68484550cd228e43648762809f092c1238017009d0a86051834b198a060c0bf816d198e1c5c15085f708721c6a150c2a10e36074467d471b83a22e6466886ae8e1306cc55745dd998a0d3413180d508862bf43c3837d0df910e645888a90d9222d2147c5fb0d5d028e14783690872028a277c32510262034366880688730d340e88b9908722c044ec86af07f630ba21cc2890516331427184ed0ee2252436688d6814710e405144559836210a21cc96f0cd62f5a051c0a3051f099c1b440a38146089414780a3198a115463e8a8508720da4076845518fa0ba417381d101e632bc10482a1155e13bc4c984ed027913be34986a90bba06ca263cb5f16ee2b5a22acd09184219a2147c0a3044a028c4f78455150a080c34380a3198a0d94071836906120a3c0768caf14962abc11481ab130a1d0a22ac0a306d203cc52581d100fe24f45bb8b6081470d3405142a1916222d436388ae8147028c27686af07f62c02051c1d108aa028c68482a10d561a4c1888abb0462108c4c942a189c6074404e8cc505422d7c4c989490ee21b244584455814602742638d09196e19a2051c34d01450a861148a9501cd08a642788430d9a2122051c0a30d0e0274684836501c60da41148203197108a60e8809d127a2ddc5b08cd9152a22aa051c07501460a841478368814719e41b4807f01e2028c0e8c6951999028e0e882cb04522c044ec86af07f6028a114c1d1013a0b2c27680a319d220da0e8c6930d5611541738670814702c4051830b158e1c8c49f822905d20b0c563893f0e3e080c0e881b289bb004c1c344c780ea1c6c150c7b10fe60a8440a413189de14c4263812a812f18d438482330e5a04c402884dd0252025c08a4d17978e0b8a68acbdb05c5344e2b983ec993f327c37b47eb8fd62042688c4d315de245a548c3270d65077e0ef8308926712842b58a911265343e60e8226808b129c0224d0d81c60322022c5c5071e0112685c09d1295342619283230fe9341e20686b28b7b16f461b4d05867e0b8a681c1c3127e33ea680c48b09a309d42684cff89ae33ea67eca4715de2e641fe815099f717ec2f98ac68ae315c41d34cf9837a25a267bcce308d50d761ae88108dbf1b7c5c745cb892230742e54cf5864a2a82309c61310c9238622684768c272e1c406443d887a184c4704cf3983a2952548c4fb152133c60e2820c99df0d945a043f7805a0fda676c88f10052ade3ac856d11d512560ba835d156e0da21f1c49507c533ae19f86b299d3077c5624ce795fa03c401a802f1105323e60086150c06237a4d1c5ed1345314e5818670968b0cb419587f48487072c121425f8172097a120c697048104b6133812c885f107c217491f828a247a33dc419191d147633d851c80ef01dc5a24001840600025f1c2f517c526261a0898884b30cac12c46818d02314a61fc323187d28261918a0899cb140c4b049c581822712613c333184d2b261978ac895730bbc55c42ad8c120ab2671c40f0729145e28b86151089338640489b10fe9337e0538cdd857e0b424eec9dd0e8505e60bc836899b705d405680ec99b32d7c41b8abb16c214fa081c0c10205331e0b68cc694d305b45344cd7836207ea5ecc86117b220225bbc4ed16ed3356600826c806305fc01880f0867b2d7c19e403d807a0422669c1d50e85334627686fc999f0df42c54c53888e314a666c4db0d550a761f5829c99971cf4661c1b7062132260f18c88898f131c225811498db0c9c6364bdb9986077c5ed4cc399862052617c27b185d33260bf84f6998f05fc553425384a60c52662c3651649117e00e845e97c70c945f1498586462612661c1d90e79330616e8c8d83ca3232649c80919262112657c0b1195d32fe01a85ab0425185628a8614997b06dc3b14c7d98fa1fca610cc2112be26f25a2c00d1689273611c89cc99770ee41df859f074526ee4dd821899730c2416f4cb785ea0b7a0eec1dd0eb5185630a86b2985f2e646174cb5974203c250bc773142d32ce5cc833c996307a40138218995f00a4079433d95d20b4426d833c84b3181c11a8258995b317c3fa4cab89c210b42ac4ca989ca04aa50dc011016600bc01a81c114351c160668705007530b61a68c2c97eb2fd416e4c2d985a2dc25ddcbbb109d329e1a68b99185e2dc2652c0950ce12fde17181b70e812eee51c874096832c9455f48ed83ea2fda1fbc03312a1090e0e180cd16822a9a096c55916d6021c47682330c6a1cb43848115025604b405a83f70486014232acbbb0ca9328e0d681fa9943))) (q (ReplayFast.packedGroup 6 0x11c4c881b71062205402a883f0306038c2e3841710820354263441789222fb420b85110a0220f220cc047132210644fd44c78572023c1b4894d01e20bac13b81bd196110663638418882f31c420b441998be250c45788d9083110f620c8942836f01541a18227098e0c9440f831112d206dc64481e688330a2414c4417801615c406f40478832011c27b8963082e1b24421441780aa131c364885f119e22a40bf816d0696075a051cb990bee1abc35480a307fe092c12781af0455075e450894c808f258c02a884b11e220ac20c836501c616f418289150fca0d2c02a88f1121616f4433817f02da160c0eb893300aa242c20b804683af242c2e481d7074e1b4a0ebc8dd116217242da88c1123a2e540fb894d03962d92023c05511e216f443382b9011e038c17587cf03d2075c023441992c61064267843c89ef1b2441144cf8d922a0c42144c7864a0bd416e8aa116d110f633284199056106402a884b11e216f443380a1015e0d2c1a6836911ba0a2431988b1193d106602a890b01da105e47880cf01aa23fc24689d087df004401d43e389161f121ebc50b09fa1ce21e7caa917250e5e2a0848484e721fc54640ad815a085a100c009176d04d62a08d0082571e2c22140978b8e1d0a030cb7703a22d8202ac055198a080409a80ad02ea01546628061125a238c1a1834b069a0da44438bd50216336c0798129025632a403f83ff001a28a45418096826b01546628061125a04d435888130686221c60085e711ca185448c413580aa331409a8201967221aa09accc500c201544968343044e2f54548810b09a604d40958812826b24b4193831117aa04d45fb412b82ea02b409541df8b32163207cc28b01f1015659c805483b70d0c43d413b886e1562031c2e303be0b7a02ac0550276076c06a86c30402219c66d86c100c62192100c6bf0275076e0ed86870d860804139839680c719dc62e83d7088e0184662834b01aa018c1318afd154e1c5c1be878f079e060c6558a89150a03c459680b118a625b42ed85df12410f3e33b844709ee110c05884c518a50e5e2368957150a0da414589710686035466d80ed0ff21fcc04e8ce884e70d0c13185210d7a089c19f8311180217a413981bb04760cf64c483ec84031b04223836501c628840c1892b01aa03b4406809d067e080416f42ad81aa20d2136c5e904e6151207cc6c301f1076e0ed80d50d7e1b0c4858343044e0c9c1888cdb101e30044e6880f11be262462f884a83b7331403086c1179e248a09dc05500c221a40ed80610686221406a834d069609b42a5883519b62044192831102760b8c04e8cc901d909b60308343110a035434380e3121a060c1b48cdb1512204404e83250559076e030886900aa24a4662806101aa1b1c492866703b6336c40841db80c20d0c4428be3072d01561a180548263112422d40f99286242a02ac0f900c2015443488510d86217c62f85c080ab089c07c805500c209b45ea8327062204c40ba817f03060d9c4ab88cf18020d2c66386a1197a1f1c110832705c6002c0ed813504720fb44218a2d07de013a098c0f904da0c9c35f836501c604c41848c6b150a332a098c0f904da2f540858055067a02b465480ad119e0d2c1a6836905160a54119872d19b603cc0948131001a025a19ec3270622088419e8203198a0d2c1a6806306d20a2c14a83cf013a34521e7c2330f1626fc0798a4b0a66155c5a4896d0026117433585e2867b201c1b4828b133109b602a8061121a09b419e839792aa20b219ec95f057f317c426426d8c8e106202ac06100aa1b0c480405580c21b0c02a8c6d064a0a2c4bb881080ab0184361853d01c60c4c13a86470d7a0c442f482730a8a0f8c31086c91252018446185a506261f44229826d02ea0d9c40886590cba045c66a85ed085201cc2858055072e105a136c06115062c5c426413b836e1d7a07cc0610daa331407c892510ca22041a5834d179e0c9c5ea890906ca038c09d809d187608061718bd3061104ee0c1836911b222bc66280f3137e01fc1198aa70f1614cc4be8555123e203426985d70236183c54840f98d8e018407c86c1110903e6030826d0daa018c09d809d015a080403080e301f2060c3608811064a0da4156cd1706ca0c2441682db050627aa136c6c1120104ee03086d5044e292c030813b0402018407c86c103060d2c030882d06d22db41418c6d06222a240798caf04420ba417382090e1104ee030813b04031b04434413b80c203e40c1845302760ab40f186c10b8615ac030826d06d21a2413b863f0c7615b410089ba827704ec156c6c1122d04ee1f280e303c6170c15685690b020e3425e83a70a32121a07cc6c1121901866628061079e21ac07c8cc5079e01844358887198a04ec48780b3116a238c57482b509a6136c27684f1057a0afc4098a61147a00741c0833d1966251c493884f0bae10f41948c0111c910661b286ec844b054c11243d782b2056c41a43cf80c20f3c1a5834d1672216442a83d710bd0f3e030834b069a2ce442c8855079e1b3443240a38d2a1a4c05143d998a62a9a1ebc18309c615644a181d10d562c040438693170501965cc8c2f00c90f3e5bb81d116be028e5b080658a7e264a030c96301460184031c627119d018666288e307b20f5c1e7806500c6018420f84190d9a23642638abb099e) (q (ReplayFast.packedGroup 6 0x2e6435784e7151908e611c831087d70f941f5861e8817111c41a847501ae316a06cc47708ea036444143d38d76099c59f437f97322dd213dc1830aaa056c0a282330f16156429986770d5e1aac1fa86931326035413d4319830613ac577894304ce137c35786ab16aa15640a283f50cd61a4c0ad8087132608cc1be878b190d09d60108862823f031c170860b17fe0c64671839507ca047c1988274831b0d0c4d4411f8c16031c0a6814b031a047a18cc57b17fd09d644b824b868621f20fcc55d0d79078619f8969018e2c9a0edc5a11911075e06284a5021106c635e86c9062d04ae33b8b1c8193054c2ad406587fe092a026c04d00ca011c33c884101aa20ec35a851b069a152c366884918ba0d2c5af82330f160f4c35486ab0bea102c55d4065809a011c33c81f90d6a0dfc2a586cd01920782026c1f9008e1a1c1b2804d106e20ec03286ed1086191c0c18369098e0a640678c110a421214245848f08350196366853d091a212424280cf107620dc33c8c5d069a0d2c55380650fea2e1c41882b905a2253417580af014206b4066406596be317441d883702ea137c1b484cf157501360fc80470d0e0d9402686ed00ca14641a5834d0a16011c5cc834d06961464323846d0d6a13440a2843d0466028c1ed878b0a6622ac2b484f680cb011c02680650306255c20e81da80cb0d0c0238b99069a0d2c28c8647009a1ad407184190146019424781b10256106c0eb827508fe0c6435e81bb0bd618fc11d441b88fa2eac1d341d7868610641a5848b0a42075c5aa841b028a10f220dc7fd186e075421141d7808e0d0c20c86470cf21ad43e381d7149e106a0ebc58d05d207dc07880ed001e02743bd809f17a213bc17141b19176228c45b843c8257167c20d8569120a22ac468843c8147107c601854880cb2fb42ba8495028a22ac21e404d8d9a123429e8485019e14641a5834d009a01940b280a30bee1abc269856708520d9c44c40a3915e23640eb886480cb2a0c45788d902562192026c34d069614645c3804d02ea203440087fd154e1d1c1a1828b014501361658679069a0d2c28c8a8301e203b445788d90c26003c04f8aa70e2e137c58180cd00ca33ec17581b1035a0134126451b86fe146c41b883b18fe210a28dc37f1076210442180d50306131a1bfc679069a0d2c28c851b0306051421e837d06fe24e4453451b915223dc06a82be8a3305fc56a450b8306217c45488cf03ad13de1a6867906960da420d828909a205146338557053218d466787770b3e10ea268c85f1152233c095449597da15d4482441d97a230da20dc907115a235421e441990f621bc439843c83c312540b6817f08320d9447e8bcd1196229c0f0885c836f06dc0e58b668833035413d834b057f106420d841d08f509ee1be837f08f104ae1b4828904f60d340eb40c98cf2152c35a84d102fe05b40ba854b0d6a0d0c064834b057e04aa268c679092b0d2c1b4828b05120d3445788d9092a23f2064c88110de21cc14580c8898f03c41b4807f06960d3449e449581aa106611987170f160f4c35586a919f6102e22684c108ed0f4e3358695088611da095cb9908160f4c2fd8bf30255102e40282c701aa1a5422688d308ed04ae402880101aa08cc0958476857f30dc0f18cd283f301544798055107e22944638365087a23a436688ef179603220f0c34b06d20d340bf81d681930d0c1b4816d0696331c3a380a2808f264435f80319386258c15f80c9008e078401885690a1500c64c88419094e00c20f0c0c9008e0afc20c81e10a162be42b48031929602ac05780a10ffa200440287ff101603541a68b95006207e20f0c04701920b2c6864047819210644c8804706ca038c60e840b0946342c3a18329183a07842e386190ad6002c034806d0e7206a4280811b028d102e02389910d8e1b2424a840b183a1cbc005801f00d2100a205c4190192102c6858994892b264420c80c90816342c2e88994881715ac68584690f86119a15fc2bf12c50e5e2a084d1072d0afe4c880e308321b2436380c9008e172c27b8519092a102c15f8916881712443bc8469131a102c26342bf813a0afc40444958ba2172c36484910d8e078430c8c0f0a36263406f84cd092914664c880c901c6106402385cb0dbe142e4a580ab1011125624a868889ef13f440344cf972e312a064c963019202744c88419008e257c4348c950fee2644364885f132213dc2538857099e1b1c43244f793221b1c43284cf10ae2be443044cf89d605d454740c992c6264420c804712be032442e8c950fee1b24595885e8193257c24886c70d9203243bc8469081632544c684c78a36150434484cd1632125618c8593045e1512064c95f01c63254064441980aa125440f8991008e258c02a80e308322efc6764495808e264402a881f1296106602a885b12be258a15fc4eb15d103e65548b48808f011c07c87f3092a106441540f9857e1afc15f884b01f2244215fc0471322131c2678cad057e317c27b883109fb0ae43db44f789d6317c02a883f03060bd45b18a8f1071133e27b8175099d13de3648806898f264460b86c706b510663638828836f1dcc0db43f38cda1aa20a8c3f302a1011e02386bf008e015409086a318d224541a18227065a323a20bcb990d521abc33684e7151a06de16880a1193d011e20c88450832) (ReplayFast.packedGroup 6 0x155231dc7bb0f7e29641b181810ea603b4078800f0ded119606a82b905d607d43d88025003e24e41ce87bd18ea1f221c8c0090ec609d43ad829f0f720ed43da85c30e8219e406a82b905d609ac034806f00da0dac4d6846d0f761efc395863b0f9a0e4433584770a52148c36287d113ee1a4c52c87a7030215621c8c0090ec609d43ad829f076a1ed42e1874100d201bc036836b135a15bc3b887390d8a1f445bd874b0a221f241c884648ee32cf435587d08e5701b435e8c81062d170e33c80d505720bac13587bb0a4e2d6c1b0855308ee19ac226892f0c4216243e5842f160e18943e684cd8b5e1f221dac06900de01b41b589ad001209d43ad80d5053e19e43b187bb07b20ed43e9852706b22d6c1b0835f12f2154c23b841302ee19bc335844d06261d2c23382eb125e133428885890e72175c21743d980120c6c199833113521f44566874a876b01a4037806d06d626b400482750eb6035414f8763076a1f441ec874b08ce144428087390b1715bc47d867905be0b8c17681bd0f6207d42d082eb041a2594367866d0f9a19343534429873a23ea1ecc06f00da01a40908acd18ca104a1dac6b50e590dae00482750eb6035414f86790ec6015454c8263088e1ee429385290e820dac36287d086d700243a080550f721efc51b82eb04d61b3c3e6804114b202c43dd87bf06aa1a5c1ec429f80121d8c13a875b17da1f1414f809d09a6119c3ac805509c6098c3dc87d10a4e1c8a19ec4150e72181c02d411d80da00243a5811d01562f543da429f89a619e4037806d00d2002406a8b2b044a0a7c07780ed0e9626b403e854f08ee19bc22782eb04d6119c52a87b513da00440d68774853f098c06a8a8a84eb007c010833d0f6a09d46858100847b06f403780090f6207143e489bd0c0627846728617047a2a7c39c427580120dac3ac833d0f6a0ae43b186790d0e009400f87bb0f7e00840b2872b04ea1dc414f85550ab202dc29084290e96120c0cb87c513560c0c22389f30a460e041f883c70f7a2a3c1da83ad0f921f342e18569036a23ec3d9858b169a30b23b8c16500120dac3ac876309a61394271874b0fa2065c4d58b410f921b044b0876f8f9a2a0c3d9473392961ed2395c33d0e37342c3da433d80120dac3ac8763003e008419e82ef020e09d40b28197013a1d2c272829f804a008454c829f0aa90cf6165800906d61d643b18025003e00844d5833d020202744e2874b12fa13942908a9909061f1219ec00913560b2c036806902ca069c4e2827505e61ec419e80090596271419d8375952a1f221b5c06f00da01a400f800900420dac062858104ea04043d882ef02ca26ac0d384670a2204fc2808133067a1ce41a1854308250cf655287b283c3002419f81e1067a079c4b4436b8f6a0dac5a0801f0042252c04e827506ea04021b8c37118c2181c38d437180d2143c56885d30e710dae3da82b905a2007c010809d0202059413a87b505722fb43e280090ec601b403487bb0f7e0b3c0de87330e96069c4f3893505f20dac1b887b112b627d44de872b0d8a1f444ae8acd09d61dac29481150bda25fa399c01f00420274080816504ea00243b186870f761efc0cb89ab06060da41018a0508ce1f442698ca105311cc604884768e5f1f2c304c5690f91160606282f304e9076e2cb86090ad216040ed88fa8e5b0024391c6c50e811c6e30d87388e1325843e446778c121f222b1c06f00120cb44b983111802179c48d87388873337c21c44d98d2e158a1e9c2d10172029c21c4061869a018433b433d86820cf4303897282d710c426c8c9d0a4e13a42ab8a7302d62d741e9865c8ddb0e3c23546df895231da36ac33713610b5605c8a3d003a0b5221ccc9f0871087e02182f9043d1b4e0468b5d07a61962358c26f0cb912b60398117140d0dfe0478a1682b306dc1bf415796da055a079c2d1057a0b540c180ed01e60da40ac807f002212b20b4c34b02d11a260a88aa48cef2d7c5bb81d116e119a6141834d06962db438b83110bb6088434a8cfb048d199e27186ae8ccb17dc3ce463f8ede10721e2c43f09420f12313c2630c7e0bac161862700be09fc0c581ef16061cca31fc26b03da189e50c8293005e0214077865f0cba2e242f786b90ef905ce0b98c0482cf035433c88db02ce29bc07780290c4e11e4337844f188d189e1d088830eca07c45c2416781a6059c076426584ca1e022b1c95305761aac04785628c330eac5f54613818623320a8c5f716be1aa4357865f0d2a15440a8460f8f1a1e4a2f1c88308f5177621985528bb71aac67f86a88b97023c15c894b0a7e039462741d583aa25a22e0c01b070d0fce0e283f28b7b028466e43f38bee0fcc1674593808616fc10d4439973210e40e88a8c8af713ac57f4571893e121a2b2c9cf0ada244a06dc2eb02b2036a2aec34b069a05e65af84df189a264c5b0817887870f0c231455b8516197a2a0c4630716344a103c207194514fe00c8b648a3719f461e450b857207d404782eb02b208cc39285a30166029c5f880da89ef00cc277c293042113460558b2a899f0354223847904c60bac0f681f503e2056c44183a1005e2e2c3b244c785820d5c62344958b46280a23fc6b70ce111f62938262887b0c943fd4205840a0baa211c2dd03721d6220fc15315bd107619880c70299106e61b87d48833))))) (q (q (q (ReplayFast.packedGroup 6 0x15542ac852b0f9a148404d84370c9604d613d87b1145607cc47d40f980aa1ee41ec8b390f6900a600180c90f8a00243ad811d0ec61eec3df848f0f7a00a43da8bc1034a03e416882cf01561d2c0fb87d1026a06a43528159137a0cd4194816e83ef002419c832d02df06344d540f981921f1408e848f0f7a000c004876303ee05bc07c86770f9905be06487c500121d8c012802102de1aca0fbc1a5000600243ad80c90f8a047424787bd00521ed45e084530ec61eec3df87d10b7a0b3c0d4813509ce135c352815903ee2d7c1bf8a8c826b0094010813483ef19e42de84530f761efc27384d70d4a1f242ff85690bb223ec338859f0c7a16340fb8630835316f4011801f0f761efc0048b810d521abc07c84170d26139c3e689bd151a18043d887c9054e303207cc025004203e20d2c02914a21ed2014c00300121d6c3b1806f00da01a4014826513560e440d2834308260c941dd41a580da01a40d480c90f8a047424787bd00121d6c3b18025004206942458521084a2d243e686c10fa22d543a580c7029a11ac2078ce303ca016a1c8c06d00d209940d48009135600a406487c5023a123c3de80030eb61d8c1f7839108c20b8a1f7c06f00da01a40048343082630dc1ddc3270e960c643e8439180121d8c03680250042122c290842516921f3436087d116aa1d2c0638c3714f5099601480c90f8a047424787bd000600243ad876307b207fc004876300da0094010848b0a4210945a487cd0d821f445aa89690e9507fe004875b01921f1408e848f0f7a1cbc04fc0e5037a00ec04f41a5804a00840b7c4d3026b2aa42aa403b806a07fa014c0c90f8a009401080290996122a014c0c90f8a0024014803b135503962d5809f99121f2201dc02500120d3c09a874080530f9406487c5023a123c3de80090eb61d8c036806907b200a40d280c708d60e041ca8b290f622bd401a8675077e0eec2198cf9006a32fc5328265041d00a600487630eb60f641f280c90f8a047424787bd000600a401d809d14fa1f2454b87b0807701a402c80090e961ef43ad87630f761efc2358381072a2ca43d88af5150200d4586809f01e219d41df84330862254430787cd041e26f430682ab161500a61f28069018e0e42001c0090eb604743b1868700d205940c181770f721d2c00180e901ca1ed41ec803b097a031c0b780290a020e4620e846b00b62a5467140298d0e0594004875b0ec6060c3dc81770e96047425e816f07b200a43d887bd0e7225a40de8a65071f15bc3e5416f818e144431f403b81ca1ed4004875b000603a43b181830f7205bc0c080c90cf20eac13d87b1071e1cbc3df81f50422099c01d438f8b421cba13dc01f00460bb4075821b036b078c3e440eb8b921f22072c0090eb6000c072894a81371664397403b8e2e1da451f400380121d6c0648679023a1a1c175826b000612f401d87b5013603ac4a5409b80121d8c3ad867905d6000c34380c904d6047425e803b0f6a05bc0c080ef015e02845cd877480771f1422987bd00121d8c0bb874b03061ee40b7818102ca01b4012802114aa0f6401487b103ea1e043d2848b0f9a1b3c13d40298012114c52a82ed05bd000e3df80090ec61d6c0c0816f04d605dc3a581830f72059406487c5023a01bc03680690f760eac2478759036a1f4419c829f08260e3c3da8bd50216026c00180ef013a02c461d895105da1ec2001c7bf00ce1d2431a87030f76000c01489508007008c00f87b1007627241768003002200343d9837904ee09121c7c7bf0c6a1c0c119873715ba03bc4f68a1b07dd0a7e00481db86b21c8a0dac53702de1efc0c0826b0306022452c40c980121d6c08e87630d0e11b425b845301920274595874b14aa1cca064c0090cf21d8c3ad8687023a11b425d829f096e03540648477036a076c07842af81aa19e4175826b03ea220a0edc0090e82060c3dc86c50fa2153c0c0852901aa19e451b839105d506d639787c900121d6c33c80d50d0e047423684bb096e1d8c14f8741019224e40da84770a5214841d587bf071e076c13581f50f6211944b68181010228c42ac41db80121d041578964836b19e401180090b2e16842cc87430b0e1ec43e6838f05d606d415c87b5174a076c4d5804d0fa1032633c80090ec60a7c1d580d50cde113c17580c90a52170c0c080f10102156426986ed0e85170e13587bb0f7e18d4381839101da03c4007895100750e463df826b04661d5400487410306153c3dc83630d8a27dc3e840c98cf219bc06a82eb04d6113c004876307561cbc0fa81f70f620dac064877508ca03bc07880af07211196007801101da27b41c8c1830f6a1f243dc83d9165103263dd82250192003c382436b830232d214fc3ab01aa149c5ad847706be0d84337866b05d624bc2c486210f96220c5838c070b7e1ec213ac58905d5047608e829f001209d43ad87630e360dac3e2802501bd0dae04e800916562a6452a874a823b0474169cbed0f8909ee16984250996051a08ec29f001209d43ad876300de01b403480d506d626b41c8818312f203b407885550ab2148c040806f00da01a41a1834b082609ec3e88b3d0ac604721dac6c10f990e46034806f00da0dac4d6800904ea1d6c06a829f0cf21d8c3dc83b50f6a0ae4175826b0b861d041c888fb03ee1b143e889f708ca113c31d815b02de) (q (ReplayFast.packedGroup 6 0xd040198009135601bc03680690686104c4c480b10e72140c08d86b304a6052a058c3410c0e08d46308133062900ce3438003003e008407f80330162341418140b18006007c01080ff00121d8c4d580290eb21eec3df82f30f6a0ae405887b319be0b3c1a6834b048502c60198709068201bc03680690a06145439c80b10826174c09b85428067000c00f802101fe1a1c5a081bd00660bcc4a687b4806706f400489ab00d21ec4181833f0066079c30a805b029a140c39c856f11f61b0447687cc80670cfc0de86c113121f3447687cb0ade1ce42818a7719d500ae004874b00521d64001811d012200ac3e2849d0f7a039417c87b10f9203e40de89ed0db61b143e987bf0f9a0d7c2b488fb0c522994019850a81f3000c08e849d0052024407282f90f621f2457a80fb0672065c34386db0f9a03ac3d981c5050e08340fa844081d70e4c30b814081cb000c0488197003e008468580fe8123065c00f800900421ed44e282ef01fd00ae01580090e9602443e440c9841a01fc10740bf8046007c4d9409186722ac2015c029023a1a1c23684b500121d2c19c87590006008c00f802b013a03ec54c89ed09a606f411e80eb043500ae3d980090e960ce4001819700de01b4034801f004203fc17c87b114d6104c56987c90c2a2a72014c003001200ac04887d100521d2c19c80be805300a43da82b905a219e41678019037a027404887d10056047400184930f8a12a43de80090ec6008c00f87bb0f7e008409089e701921ecc4ad81c30f621f2449f82f901fe085410d81650562165c2da89350f9a23ec49b839d15262b1a064c0090192076c4d440c986e20f9427f8a6313c20e5205fc06f00da01a406181970d8a144c30987d306b2104c4b98ad30679026e04d8057829a051c02b811b0e71024601580290f6a0ae408e800309261f1425487bd001201b400f82d1013a02443a581970ece0be4064409180521ed415c82d1059e00640de802b023a000c24987c509521ef40048763004613ac26f89e70d5e02444de80bf038206b43d8812b0f920be41528a670f9502fe15c82cf05a2006426f89e709d61abc04887bb017e18aa048c7bb0f7e340a015c67900521ed415c811d0006124c3e284a90f7a00243b1806f00da01a43dd87bf13560d3404882d1059e0d0c1a5841301ca1f44015874b06521ecc12187c9174e0e74220402b8f761efc1a1834d02fa2a6c49a84eb00550396036806900de1eec3df82b9059e0d0c209834b00120cac19687b30e96279c12140918006047424987c509521ef404880c98f6202fe60a872e812300243b180290f6a19e408e800309261f144d5834d057212a43de845301c61efc10180bf0fa20b4416781bd00320d2c06483691536061455386330de61c3405d800501222e9c175839d03f503261018023003e1eec3df82770532086414a843300fe165c3e683bd0b7210a205fc003168200244d580290f6a047424987c509521ef43b18023003e02fc35986c10bda1f3421885a50cbe156c13b89bd1362181c30d8739072a298c04e80fb156a27b205fc34d0f761efc00484d30a261d2c0be8a9b126a0d0c015c9e7025900a60018009018a00ac01482f318f20b6a014c02b005200243b189ab0006031408e84930f8a12a43de806f00da01a43d88c150f9615bc058841305be03f405f874b02fa2a944de8c3f0f9102fe17181bd0f621eec3df809b029a051c08d873903c2015c3e886690f6502c60048343135500ae01480090ec626ac001811d095200ac17987b1013e05f4054c74b064a063204fc06f00da01a40048aa5068626f41918412813714042888738805703140368069003e008407f81a7027e047a014c0090ec60f646228003823a00243b1806f00da01a401280210eb603243e280030cde0ae416087b5082600ac3a08029013626b4247848b0f7a148404f87d116aa1d2c0ff8c36813f148400486c51356060c5a483b48137015452987b90e5a1f42014c06d00d201bc00182c10826002406487c50cde1d6c08e87630052123c3ac80f912561d2c1888c010cde24ac33680090e9601bc2f587390476262411687d0805301b4034806f00060b04209800900561d0406487c505721ed416282c30eb604743b18687004a1eec01087bd097a114c2458521005218c438e80bf02ee25745a483b50fa100a6014872e805701b4034806f00060b0420982b90f6a0b14161866f0cda03243e2867900121d6c08e8763013630241b082e706d61dd401580b1001e02a400d89ad0e96123c61b87bd01ca027c28f402b80de01b403480ef0056004c3de845d091e26b204dc0c9026900a600480a90e96027c61b400380121d6c014875900060ad43da400380121d8c0148759000603243e280250042026c1e787d0813700243ad80290eb201543dc809b053e26a209ac5210401026e00487630eb619e4014875901f201543dc8687023a12f400180c90f8a1eec3df8159026a134c27084d515221b143e986db0f9a109c04d816f0aae10dc1b086d282df008c3dd854d0cae197c517862510e21f2c5dc87b0826b00243b1875b00521d6402a87b90d0e047425e8003019215542ac86c50fa61b6c3e684371956026c29080550f721eec292852b16ba0eac3e286790f7e008409a41598cf201543dc83ab0f8a1efc01085ed15221b1426987d30db6) (ReplayFast.packedGroup 6 0x1eb406289810005014e0368c54806719e401480330f8a01a4037806d002626b4001854b0d0e1eec06a83430826014c3e8806306460d343d9834b0a320d3c15f40638d0e000c034806f00da004c4d680290cf200cc3e280d50686104c02987d101c60d942a587bb001202a43a5817506d203b4078834d04ce027403f834f00c60afc3d940a981c60d94034806f00da26b44b48aa1036a0c22029c0e306ca01bc0368009064e158c14e83110e9608ec0ba857700c500a600187b90052002400187b915ee000c034806f00da004c4d680530f72152c05680e5082602a418840538f7202b401987c50012007c001806900de01b400989ad017e1d6c06a854b0cf202c4029866d0d221314175815b04d6110c1b187270f1d014e004874b00da01a403780b10826002435586a901ea26f43e4801f004627243d880330f8a0024001806900de01b400989ad017e1d6c06a86790f761efc4c28c39013a059c077822500a607d42d08b9104de163207ac0330f8a002400f800300d201bc0368013135a02fc3ad80d5004a008c2fb87cd0f920f145d287bd0f6229bc01a812701e102c6004835901621d02072c7bb0f7e002418d832f066226a43d9874b06b21a5c1ab8b9909be1aac22184f301e902b600186d1015902fe0d182ef03ad02c6368800280a7002417782ed0eb6014c3d840ad80661f14034806f00da004c4d680030cf21a1c011801f00121f4c1ac869108261aec1b0831b06260c44054874b053a0a8452f823b13921ec405680030cf200240b281a30eb6035423b847b02e603c43378035055d02b631086e50f9a18a43e58b070ad2175425083c30acd02a60378069001214240cf8c37083a0944244805a806701a4037806d002626b4001848d17d9004e00180250042004c3e2803300aa1eb424c84830a7a024666287d28067000c00987b901221b743e886910152148430488fb13aa00ca054c013040102463e280090e8214f410040138012004c04887b906360ccc19889a90fa227e43a54091802600240548003002601543d680ad0fa202443de81d10f761efc2ae896f042e13c4349809d13e61abc1c185ff0f9205a464489450f6102b600483270319004e00480131356331405687d10012000c3618740815b002400989ab00aa1eb4001801f00420244056874b134e066407f82f315ea002400989ab015a1f2400489ab00aa1eb43a589a7003e0084001819901fe0bcc3d8867901221ef42b488fb073a29c2056c00301221ef402a87ad0f761efc2ae896f09e22c040e886af0d260e0c3e485ff134a05a43d8409180aa1eb4012801f0f761efc00484af01221d2c2ae84f10f9a2c0421f870a81231eb400f80090042269c51d401380060024009802b8da21d02009c003001200ac3a582cb01221d6c06a80ad04c614840cf846d08a61a1c03486e500260eac25c87c90ace2a5c21087b1081229e4537401380060024015874b059602443ad80d50dba1f4434880130dca1f3457382630a5a111c33c8479016203e43e6806f004a008c3dd87bf0d6a1a4405f80e50f960e842ca87650a76175c37e40f984c613043de86e50f9a111c06a847906ca152c3dd87bf0dba1b443e887d309da1a4429780bf06be03943e585bf0f62189c67340e592ca0b9433840bf8f761efc312862904e502c600186dd0da2053c3e840ad80120b2c015874b01221d6c0018025003e134c1eb89f3070202b405887bd0792157c1e540ad80060b2c01580090e9602443ad83d7015a02c65c6838e815b19e400182cb005600243a580910eb6134c1eb89f30a1a1f4405687cd08da08a406a87bd0f922ca42d987b111f6290c2c58740815b0e0405680b10f7a02fc2e787b0817f1eec51b84ce81632e3426687ca815b009401180ad0f7a2e3405f87ca815b009400f843f0791004e00482cb00561d2c048875b0006004c04e80b1015902fe31b859481632ca43e440ad8f62169c019c6e50f99004e223867901aa11e400183650a96089422e853101da03bc1d7807d0026062c3bf8734805700ac3d680030346007c01082ef01fe027410b80288057000c05680298dba1f42001c00900521d6401580030c0a1ed2001c0090ec602c4015800313522b340ed87d0800700243b1867901620f6401980290eb200ac272800301c6047403780bf013a26fc54c845b0f8a19bc225849d0f7a0e0c1c287c914ba32240f280e50bae08ec18840e58f761efc37d89470e4a07b406d40bf80121d8c05883d91816000a058c00900521d643b1802b09ca26ac001897d0a4202c422d817d175a1ed404e806d024201a40d3801f004203fc17987b1013e2a941ba89bc81630094010844707c500ce00480290eb21d8c01584e5004a008401989ab13e62e7c3e24033801200a43ac87630056000c01987d11372027405b87b50666302a015c00900521d64001874b016202443b1802b0fa2138c3ec82b90f761efc16a822d1602074435782cf08721a4c1fd81bd137a2a3405f86010f6102c6004876300521d6401587d109c61eec3df89ab06960d34019822d03a21abc34983fb16e2264c1b38ca0806700243b180290eb2138c580402b80121d2c001802b013a252c4e2402b805600243b189ab0e9600a43ac8003023a01bc03680690f761efc01980fd01621ecc1a1834b069a104c61d87b50572337c12182ce8163))) (q (ReplayFast.packedGroup 6 0x840b2817d03061d2c3ad84ab142104ae00480530ec6000c037806d00d2007c01089ad025a1cec09889ab198a01543a0875b0d7e1b1c3af89cf09c604ac3a78447028204fc346813701fd0506004875f00a61d8c271809d08b504fe00480530ec6007c0108101026f0594547412b801226ac02a812b0eb504c60018025001200841b286cb17921d04098875b026604d62b8874e8267166c39741318012000c36587410dae1d7c029876309c60d945e48431004a008423e874f1552154a096c06900de01b44d6800900a61d8c001813113561b2c3708741025a126c259874f08fa1d6a096c02300a601a42228003004a007c0968402826301a4037806d135a014c0018023004a007c0048cc500aa1d043ad86c7096600ac222812d8b8a0e62095c003004a00842b8400380061f3a093c0130f99047e2c1826c823b164c47d410f949a23ea07eca4f11f503ee2c18b4681f32dbc47d40f583fa23ea076c3a511f503ae32088fa81cb16e447d40bf8b6a23ea058c59511f502b62c1810e815315bc47d409f8b060ea202bc583074d00ce2d788fa8053103420884628047000c3e78009006600a43d880530ec6008c4d580630f5a015c030409b80061f3c0368069003e00842558a0b18f5018600187cf05fe00244d58cc50e821f343dd87bf130e1afc3ac80610fa1018e0048003198a011c3a0402b80061f3c0348025003e002420184a70055008e00480530ec600a43d8803300061f3c0348025003e018c3e280230f7a174420184a709661d643ad804d08fa1f4a011c0630f8a00a43d880030f9e00cc1f386cb0f9a000c3e7806f004a008c3e9853b0b362d4c3e5409180061f3c0348025003e174424d840280c7000c3e786cb00a60f940368025004221e2029c0030f9e014c37187b880af171c3e440538012000c3e78cc50d921d02014c03300061f3c0048029135633143a080570d92000c3e780091356018c3d684b307ce01bc0348025003e008420185bb0a8a121c1f2805280c7000c3e7806f00da01a4012801f00aa26b41c584a7078e10142314057801200a44d587bd00ae00d4048806900de01b402a89ad00061f3c00484a309221d8c03187c48123000c3e78009005226ac02b87bd006a33143a080250042121c3e280630d921f1a031c0d5030603c202bc7ad006600a402b86090066002401489ab00de0f9c2a280030f9e33143a083e500da009401084870361015e00183e707ca1f3c037849f09621f242b4854500a7002403683171356331435e8740809b000c36587ce8053000c3e786cb00661f341f280030f9e00a402687cb0b621f22026c0030f9e014c3d6804d0f7a17143e4405380061f3c036802500421f242e287bd01c21f1402980e105a5014e24b8878809b1f4c00187cf00da009400f80210b2210942cd8c510f8900a6037803307ce14ec01280230b2a23ec0fa87d30f9a18a4014867f0b1900a601280230b2e16742ca87ca802700240098029012226aa019c64700061f3c00480290fa633145e4402b8eb212cc02a875a8053000c36387ce8027000c3e785cd0046007c17d899e8007002400180130f6a0ae4015803300a600a41eb82d1059e0d3c04e80190e82026c02b86c305721ecc4ad87b100de01b403487bb0f7e1f4402684390f5a018c4d640578652015a04dc00900261ed433c80330006014c1a7874105720b3c0de83650d0e01bc011801f004205940cc83690eb60c1413b8191042a035410287b0805300cc04880130f6a000c0128009004200a43e284810a7a1d642418b3909321eb2014c56f11f6014c01980130f6a0ae4001806f00da01a43dd87bf00120b3c04d809f135a00a43ad834d02fe0d2c2e5409f80261ed415c82d1013a014c09080330006152c3df8b3916461ef4340839d0b3e05541a5841f0cf60ef204dc0130f6a0ae41688679059e06f404e8053024200cc1b280030d0e00241b4827701361d6459c8b230f7a0e742cf8afd05d20a5a04dc023003e0024014898b0eb60c1425082150f7a03843d840538066004c3da82b9000601bc0368069003e0024010874b05a20d3c302809d01561d044d687ad094a04040fc806900a60f9c02c803300261ed4004874b05720b4405587ad003e008404e800300de01b430289ad094a04040b2836904ee0d3c3a082cf037a17a42f2863904b61dba029c00300261ed415c803300121d2c168809d069e1d04034806f00da18144d680ab0f5a129402985390e7214142334029894a030c014405b89b604c2019c7b90056004c3da82b900061a1c00f87bb0012008416882cf013a06f4019874b033e0c7c02d87591672337c3d68b2301fe0be43d8895b0c021f244de86e500121d643dd87bf0f9a03ac3e881d116be2ddc546405b80561ee4004800300261ed415c82d100661d2c18f819f013a01bc03680690a12051c0a6811b0136016c1f3823b1641026e00987b50012000c15c82d1013a1ee4019874b00560c7c0cf8509028e046c036809b046a2c82031c4a5005100ce04e806f00da01a400f8021016e02ac4d687ad094a276a015c003001226a41a1835900561ee2014c01f0042287a009c00900520634034806f00da004c4d6800300661eb425280c5003e0084080819900a600242c087b10052059455289bd013e150c03184fb0a0a1ce2031c06900de01b400989ad0066) (q (ReplayFast.packedGroup 6 0x4a201cc36106be08643a6870304b60d3c293888301b2079422782e9192200b6104829b038e1e34066400d8cf2149c173801506e20d7c1b0834f0232096c10c80670e061d343cf804b05d6083c10680d7053600b406c80390cd6003449785470bc20932016c52700ce1e7c2368aeb005a03341d284750cd624bc0d985e10a8d0e96293846d15d611bc102c3b30aa6155c0c384e903f70a7c338404b86be0d8429386790232019c3cf846d15d600541b886a305d220d423b847b0cd6113c226892f1106151c1ea85e10095046629380e115e5012e1af8361069e149c161821301c2096c10c827b0df21d3414d80e500960932072c18709f2155200ac37106be0d841a7852708da19e406a8aeb05ce11dc23d836b05d619ac227844d0736220c10c806703d224bc3a6879f0c4202c42cb80e5006a09ec5378205003200542a382130bc21764126829a81cb149c06a867908f60e6c17382eb03d20dc423b866b125e1884058859706be0d841b580670e8a220c226846d15d60d3c0fd8cd7035a02fc64e8b5d07fa0ffc08c824d033902fe05f882501ca244a05fc0bf006620a21cfc1f50b420e74173c66f05ce11da1cec2eb1866322a1ccc52707310dc629383710733146c2cc82e90a390e4e43686db11010dc635a868706e20e4636d856486070c0c429438f85da266c3ef41e38b3e16641c281e3071620b20f1c1e31262225c36d891683c7078c1138c6b14b6227a1c5c81b0db620a21c2c85b0fb6205c42b86df10c10c0e36d88648523010c254810884ff20b444f8bc714b622120eacac3066607543eb881f104a031464482da83ab0ccc56c89dc80f70754004407980f201ec2ab426b810a154a102c431175e2d741fc83be82a7149c63780e18a4e3042069c6b313460c4201dc67900a6231401a85a703ea038401d849506ea09fc148815301a60814114801d0ed22f1465d415381de03c400c81f5116a30a4181815304d5081645a827f040a06ac3a0438381aa034c520821487032ed4004437f811e2b021bac02f09dd0dc609981b086a7209c36a434584662fa2128c1d10d562c043578a370d260fec1908250867f0bec5fd433d8c52263a10ec08f042e08743b98ca505c90ca6099892684df1d8410b4179818a27f20a8c36902a617dc32c815104de05e2192cb5915b1026e27a809a864313d41e9431789ea176a0b5c4f502d50c5627a855c802713d4009415189ea054200fc4f5003d055e27a815681e713d4079430589ea1062181c4f5098d0bfe27a895882f313d40bc42fb89ea33ea172c4f5128d0b4e27a8cfc858713d41fb42bf89ea29a2121c4f504850a9e27a8c2e854713d461642a189ea329a03bc4f500ed0a7e27a8b3e853b13d461a418789ea061a0c4c4f50311067627a819c853313d444e429789ea2dd213dc4f512a109ce27a8b7084db13d414c426b89ea296208cc4f50231001e27a800684cb13d41a9425b89ea20ca129c4f51325094627a85fe847b13d41f0423b89ea1bc211ac4f50df508ce27a86fc845b13d4563422989ea1c5a112c4f50465086e27a8aa680cf13d4033421989ea18d210bc4f51519085627a8632840b13d4557410d89ea0432100c287103907fe4f880c100aa26da0fec53309ea1e243c386ff073e1bf20fccb31001107de342840a81b31a1406c403f86ca00fa01dc5a3007507ce0cb861283cf16a427b41e58cfa2d6a01ec2f9007904ce36d813283c3152c37441db8a961b9a0ebc54b096906d62a584ba8363152c37541a98a9611120d3c54b062d05262b38148834b13ec0a441a3834605220cfc48d0291066624c8148832b14f40a441918a0a05220c6c6cd0291062e284814882e706640a4416f8dca05220b4c5610291059e252814882b3141c0a44155896205220a7c6d90291052e3618148828b1b8c0a441418da2052209fc6c9029104de36e8148826b12840a441338d822d02098c3210d6504b635f812b8dae2d02093c14516d6139c5b9411b82362ea207ec573001103de198896881bb0bb41988aa081370a1c2d380550d1100f60d0803c812f13cc14740918406011a039c1b9001101be1438cf080db28e4004406985de260a001c0030959018e0018194807f000c01f4061800603da029c00301f9013600184be808b000c06e402b80061f02012c0030545008e00185748043000c039401f929a252c3b581cb014a327a009c51905760b3c0e182d1068e0d1429f400b8a56054c2aa40098016000e004802b0006025c397802b024e0024001802500420114026874100c2004c39d859b0269004e030802300a601a40158013088a000c012801f09660f32030c009008a000c02687410dae1d7c348806300c21cea031c0090056000c02282fb0eb601343a0801300a61d8c037806d00d202445b1874f08fa26b2030c0090056049c39786290d060094010859b0e9e2aa435d40458056004c101800900a61d8c4d5806100c61d6a015c009005633144d580530256000c096873b094e01a4012801f0dc2100c2e28742805704ac0018009025a1cec012802b008a1d0a015c0090e8204b439d812b00a6000c36589ab01361b1c345802a825b04b40018009139e2f243638cc50e8104b6095800902621d3c001812d13561b2c09987408263000c01280210922121a096c0090e7a04ac14883690012014c3b18003003e) (ReplayFast.packedGroup 6 0x1e633c852717ca0b9c2368aeb0d22005c012808501ae139c26b811905d616241d0876500f208ca04fc52701aa0dac042847a806719e444f8885102223cc67a80dd05de20b43f780d506d611ec17382ae803b005c012800d06be0d841ac834f0a4e19e4019801d09d6227c44288f30636027c16f82ef05da1fbc41680d5002a0dac2f1409f813a031459587ee803b005c0198679001a0d641a785270aaa05dc00e8be5113e22143f788f30636311200ec3610a4e19e400b835f01ae08643bb855502ee154c019846d15d600940068359069e02140f28ae505d2007421d83d507ea10bc1f4809f002a163c44f87ef05de078a042c52705ce0d7c1b088830b0a16241ce40338cf2149c173846d15d60d7c1b0844709ca116406b855307e207ea012c025177a0214012800d06b20d3c293889f110a0c6c01984e501b30c1c4f983ad0aa50216012800d069e2ef444f82ef05da1fbc41680d502ee2fe2019cab7004a00341ac834f0066021441682df013a031454087ee810b2ef4012403384062ef413f4025856600cc1ac834f00722a841d5846d0d0e075c0198b25001a149c01288f304c620d43f780cf032e040a012c67908da2bac01980d9004a0d641a7803900ea138c2114033964a0364012800d06be149c33c82ef05da0acc019803504c61a043f784e3002100d633c852705ce11b4575800d06c223cc40f87e700ea16ac01a80d501de03c41b5847705d6154422783bf003609ea019c6790a4e0b9c34383ab08da2c9417781b505da03640128621001a031c07a87ef105a035400a82eb010a00cc4ca40f58cf211b457589cb00e903961588378804b0d641a78039001a149c33c892f17ca19ac44f888510220c4c08b802501c208dc3f740e185de310206cc6b5001a1a1c0ed403980720c6c21e403995c221b200bc00d0d6a1a1c0ed800d10d20d3c429835910a22ef43fb831f001a21a442a801710ae1a44497836106be2ef403a84e709ae149c01c85570866036201cc00d10d2215400b88570cf21a444978bbd00ea139c26b86210a4e0d3c42986b50d0e059407081810fb600e440b8c150b56054c430803301090386348885506be0d8406cc25300f31764354407586be0d841a785270cf20fa42aa80d70aa617640c3842b01aa23841294017801a21a4044885b002e2182028c527043208a45ae82530eee1da4317843b0742155c0f280d5030d00e64d783790562076a00bc3ab08a62b6400688690d22149c2368679013e00541c280d505ce11ec13a892e802b149c33c839e801b0d3c1b88ac3001a0e42008c0d7088e116418780d8801b19e4006801506e20d7c1b08359069e149c35a86870c8e004407080d7086e134c2ab865f02f606c42f681310bda28743fc400d869e0dc4561834f06e2005c33c846d15d600540068359037a00e44e98a0100a21b6c03a830300f20eac56c882e80f306f42cb88bf023a087c0f489c70b5a0dfc0e581c318921e4203ac527069e0dc400b867908da2bac00a800d06b206f401c89d3140201442cb85a500ea21840de88bd0086047410f81e901ea0a941bf804d108a033c08381cb038612a40fb88ea80eb0dc456c405185f22b0a01cc03918d6266c3ef82ed0fad00e640c886d184e26a200bc01506e20d7c1b08359069e149c236867915d600e4497866b0d361a6423a801701c201e406b805107421d941198c6707fa13a45f780750725014606b84d300f21a8c53985a5072601d411d87950bfa014203ac4d307fa01461278114802f220c14f83b1002d00e633c852705ce11b45758597001a00541b8835f06c20d3c31086b7010a0bac02880390b4a01d44418ae5003901d61ac82270cf2149c1b0835f06e2003417386b70b2e188404282eb00a200e4327855702f601e403a855309a6192432880e5049e08845a2831081cb09245a28ce106223004001822f0a2d00e6293846d15d61a8c2a3879b0f321e8438786f9045203942d68039023311bc3384115968a09c201cc0d717422d0c57283b907f200e2072c7a104521e6c37f842f08662d3a06bc26b0aa9014635b86790a4e0b9c006801506e20d3c3128671088e0b3c181838b071e0752006c051001902160f482e9167602c2028c371069e2b6422b804b8db6225a006c67908da2bac00a83710d460d7c1b0834f0a4e00340088153052610dc174865d0aa6197c41a84770bb20ff422682350f0600e2008c52708da2bac008888301b22b9459a801d8c4a2d743d3801798ce154c27481868023149c2368aeb02d6061c5a4400d8a4e19e42368aeb06e20d7c1b0801102320034033879f002e24bc335829f01b20ff458940178bb2151a008c5270cf211b4575801506e21a8c1af836106b200440a98ba105d207b441a847708f619ac227844d125e005c3b287990742151c53985dd17ce0f543c2801d127d005e5d087290df2033408a801d0032005c5f383a10dfe1e6c2a383d5007202142aa812909f100e62a9855702f613e2008c52705ce11b4575835f06c20d641a7825b04321d3401c801108ee11d406b82e9005a0814108401180ce1e7c10c874d0df21ca410a85270cd6111c227844d125e00b408a854707aa0394008821104f6007400c801700960efa008c44f0e52113408a8601088e1bcc37a86a10586004417580cd017a11bc0df8ba300a20edc025c12f0aa2)))) (q (q (ReplayFast.packedGroup 6 0x2540bb819f0fde22cc08081b58d9e24920cfc6c502ef19e42d08051159a0b041ab81f505d60d641aa8343012a1fc445a892d02e728d4080c17703ea188c1ba89370706094c218811480a301441ac8101038e04dc4964119850e0772080c34306b201443088141113d0146160867903ea0bac1ac8355068602542d0869713fe07440cf80e3036a040426f81d70d522d7c5068c4d0c9a0144119822d041a07bc390871f039e001406d81190b1d040607182c105d6033c0d3814110a622443fd80c102ce05cc080818d004e002444d8211176a09520dac0e306b20d540e388f5036a072640980e110d6069e4a9894f039207040d341b583ae2834626891913c601440da886a833f074433c869713fe0b041ab81f505d60d641aa80950b42067c3f881c711ea075440984df03ae2d7c1ba8c4d1291075606a8903031605bc493891918e200ea0cfc1f505820bac0678343033e07520eec2850145075e34b84df0d521aac2ec84f3068907560a087de833f03540a088911126067c0ca848483a31a5c160835706b20d541a182030d0e27e40e881d509b22b9c50689e303ae050418487fb10a60cec0ff82de83af025431181f50b4219e43f8837512f625220eac1d5038e05bc49341d58282063444d41d182c6050433c809505820d0c1ab869713fe058c07181f505d6063444d862315ce19c40e5c449192e1c4c116416393f219e434b82c103ea0d642d081c7102603840b1886a838f0d0c511411f8572047c0e082ce836b0bbc5a8411f85720b3c4a581c9023d01a6034886a836723ac47c8917056e20220d8cc850aad026607f8379004e0262064c20d0192099c0d440e186622ae407081bd148906a60338796834f027c52b411f813e2c7a05ec00f013e21d405e40f186260c4408f8a4901e21af207ec0fd112904f64d889e2817f074435586af160204f434983fb003602fa030c06113c5050e60f8918806300c44f1409180aa1fa2036cb99062e1a5419f827280d71a0c0a140438ba212cc5598043071a0f340d481a100d500c60d38cc50d8e01b41138031070202440d8835b183106c6154835c81233234048857d136902460d887e8806332340d3809100621f5c0d8c2f7169500c634380308123323434381a7012206c43f482f516fe118417041b185ea2d2a036c32300d9069e4f8832f05e233020cec6670bf617cc5be82a2830b2df41a582a109ce0a3a0bdc4e7059105ae60480d70435057e5c48a9882a70aac4f14149863a278a09dc33713c504c64ba8918825f0dec137838882532d341194115822a156208ec79b04ca152208ac4c10aad041e0b881850435040e26a845881eb0c143548c9f0cda072c167407b956e01ec19c89f080f70eac4f886c502061b6c03d82b701ea041c32a886a81eb0eac061851319ee07ca03dc9f102061b6c36280f513c601ec4b985ed020e21ac1928864820f25cc0638acf0afe25a203dc10700f6218406387e905c620940de820080f701ec43041078db6244a081cd0b12e61db40818579159d040e289861881eb144c09b80f50c06225a07acc25029e25cc011861e81e3057c0d340ef8fb2033412f845f13d903760c2813a817f09bc1c340b18d261a5410b400f801e0064107409f858a30c203cc65900f2195a04cc277042102562d0893a810b02dc4a94079810e067203acc4d00a3137c4fa8b5f042d00d60398968806704d423340258a4a1a6c3d48c0901ae002c0c3401d813203542284017886a052200ac16703162c52008c4e304a1003633c8527002e0ae40068c9b003a038c0088453004a2f945de834f06c20d7c00a84e709ae0b3c1688a47003217641168711017602543984025801a27ea00ac0d7030e1552008c01d002e0ae433c800d06be0d841ac834f0a4e009444f888511e62a1c41a881105d20c7c0cb80150022111c5d98527060e326c35a868709c2135401a825300722494019882d0b56054a01cc64703b500d623f83a1125e1d9434c8232802b0074006834f004a227c00b88f3150e20440cb8359110a0c7c1cc8015124a20b4019c2f901c9009600e80170cf20d641a7852717ca2ef40448891100621dc18f8197111e20fc4a681c5103e0cf417c80e511dd007600b82b90cf2003464d83610a4e00745f28bbd0c42009401987e701aa0dac04f837f08ee11ec01a807503d211341cd85890406139c0588b5d017d00ce044801c804b00745de86790a4e2f942368687004a00cc1d581b501e900ce00b801d177a00cc01286790a4e2f9415c800d19361f8c01c80d709a61bb43f4403986be0d841a78527010a061c5728c6700a100ce0128679002e149c00e8be5177a0ae40068c9b08da1a1c04f83ab00ea06d44e540259a16005a00ec0170cf200341af83610a4e11b434387ef01aa098c268836b06fe11dc23d88f300ce19ac3a2879f125e027c2c483ab036a0074233809d13da081c077401d89a6318c64e85d70a8d005e2938025055a0d6400b834f003a00e40068307106a01e406782e9113e20443f78ab9032e038406082ef178e06f407f8277041620b2012c01d002e0094006836106b20d3c293803301ba040c07880d500f20792081c03902062a8c40141038c162d5a078c7e70fba33d43ea40dd8a4e0d3c1ac8361001a005c012801d006619e45f2809f13e20bbc3ee80dd03ba1fa206ec41b0fcd) (q (ReplayFast.packedGroup 6 0x2b6088807d0495022e233846b094e1a341708adb011602b2094c13f024502460488896824b01a416f40cb83fe032a091c145168101c60388008823f08fc1f5407b847e01ea08dccf313c504660b089e2822b046c4f141118f5e278a087c9fd13c5043612c89e2820b30744f141019592278a07bca3913c503a60e989e281c32b8c4f140c9958a278a05eca1513c5028e4f489e2813f181c4f14099847e187a04ac23113c5021e1a089e2810b0a944f1408384ba278a040c26113c501fe19589e280fb0c8c4f1407183b2278a035c33513c501a619789e280cf065408740518bf6327c05840459412278a01fc2b9059e2df416881c30142316417d80f480772bec5234039864200fc4f1402f9a1e278a00ec2f900e2064c022401b845e278a007c25713c5002e22485250d3619cc35d862d144e002c0b589bf0206035c2aa82150e52006c09180930dee07ac088400786360bbc0fc4001812a07d42d0867906860d541ab805103a20004071801d001e01f401686c50076019c0708069000e138c26a84e1036a07d40e882c106ae0bac1ac83550c4600e40e582530aae00bc0f381fc800f0d5c03e89f70fb2156436789250ca610dc1068601000d01a629b886880cf14dc408403b80a2000400e800f005a038c33c85a103ea074404a806b01c201a403f8081182a019c249803a8103069c42b407f83ea0b0417580e1032e0d0c1aa835701c601f40e880cf06b2284c013821100fe038c0d3407f90d21a5c3678865052605da035c0e30cf216840fa81d105820bac0678803034e1fdc17780c500d6201460a87ff133a009c5ef820e80d7124c243810508d20f0402b406781c607d40e880e100ce00ea034c1a710b5019e0fa82c100d500ee0d3885c8073188c3d3402d868627c2007c01d0002038c33c85a103ea074402882c106ae0bac1ac835506860254566802d09ca00e4007889f0c421b0444d86230dde13942aa8553011a048c3d381cb0d3e1322007c35900a200b40428acd0686003c5198868801f19e40fa85a106aa0d6416082eb06ae014400080e3005a139401c809d159a007436282ef001e0cbc4f181b503ea0a1c5ef820c801f000417785a10cf20d540fa835905820bac1ab805101c600b42728039013a033c1a18095001e0b6c04c81bd02ca08340c380c8805b0144000802d00760d0c4f886c5003900ee33c85a1159a0d0c04a8869113e23cc17780c50076278c5ef80e303ea074416082eb019e0d5c1ac8355041a083c1118119050a009c05e869d0bc2176407f830d049a0594092810c80770cbc0bc875e805b19e42d08051159a007400080e303ea0744160834305a2047c04e8c1513f61b144458890803b00041ac81c7003a24b401688f50076253c0e289e3123215ac1a9403b86b223d403481c6805b07d41ac802d1026007449682c1038e0004071805106ae19e4175835509ca021443582ef06662fd44f1800f00732a644df845b192e1c9438082250f1214cc06b400f80020bbc33c85a103ea074402882c105d6033c04e800f013e026416d8165037a08341118c82805b07d41ac801d125a0b040e3800101c619e42d081d100a20d5c17583550686025409080e1026601f443589270c4600b465581cb023e00be0fa81d105820d5c17583551826188c23886710aae1a7c3d3402d8266249c03789e3067204c447a401d838e000407186790b4207d40e8805106b2058c56681c8800319e42d081f503a20144160835705d60d641aa8343012a040400087f1185200ec4968697005a05cc00e854d00fe1a9c2ec80a3005e021c261401d81aa06c42ac81150f121e1c27384e3003a04a2016c1f50b421a1c0c080e900ce086c108820f0ea200e4016403b83ea0d6400087f10cf20b0417585a106aa0ca41ba803b07560e0a03fc1f506ea10c41c14001820219e42d081f503a201441ab83550686025400087df00fa020c03f820d037a020436287ee810319e41ac83550d2e03dc3f384e30d5a15642ec864b0102028a07bc0f70fa901fe04185a103ea0d0c33c835506ae0404000807d03a201441ac809500fe08a43ef86c50fde1a5c0bb8317035105de112878b0c46194c0bd81b1165a155a041c5a103ea0d0c33c835505820d5c080800100fa1f7c0e8805105d60d6404a82110106001c114870102ee1f9c64b8b4d01460a640c3c6530ab105de08080010b4207d4107867906861f7c3ea81bd03a203de22981a701ee1f6a041c2930d9e1fb203ec18700fa020c108417386ae0b040e781730436028c39483df0d3a17842db4001812a188437780510cf207d461481010b420744160835705d60d641aa834306161a1c0bb89f10d9e00042aa8173033e138c49241d186fa163a0cfc5a1058201440e78c670aaa19e40fa82eb01aa30a41aa809502e6249426b819e839f00bc60884c2833f0d5c160800704a611445a6400193e202540fa85a102ca06040748067043608441078751000222bc016400184ee080c3438623050e194c32689e30aa6134c000819f066a0e04330419f90222e0427382c682ef07d410186c5146a0c2444487fb06ea001c0b980e90422083c12a81bd0c020d0416e885282e707d41ba8b490705040602882c106ae19e40fa82eb06b20d541a180950b422b3408087df111205cc44f41018cf216840288acd05820d5c0fa82eb06aa) (ReplayFast.packedGroup 6 0x18400b8289115606dc1324017802622ac03081b70c8e0da40bf826501cd004e27e82b300aa2adc0c5801310fa22ac0308913051600a42368a8318ba05940328917065a1acc08f896b0bce010c00b406582da2bec09881b70d521abc1348065016100a603089130516004c45584fd0566015455b88f90052245c0a8882f17ba019c55f4029831621f419680090d6600a408f85411621004e455801300c313f4159834300c1019e455818d00ce058c48940898a1e0462031c14b157d004605a80a505c90016362819280072adc00889df011e022467786b50136000c00283db07ba292c16687a30d821594541834b06860a74331400581262ada001c09b156e277c04480050006018c047855502e21f642a980d700aa0ae416a80a30696041c10a86f50e02036c06c89f307e20e1a051c1ad01de0d2c083406393be02241a1806280072adc5d682b300aa1f8452589d9013a134c001834310dd026e4a689de8007021c0014063956e2eb415984d300c5022655b89df002222cc044809399be05e2044c01111662adc4ef809b110a02244a78cdf05aa024a04dcab7175a1faa044c8b3110a253c1a38cdf02ad001600889fb156e277c677801106862eb41598055000a04cc2b28089010e026c3f08a4b13b221bc04e84d3000702f4070800281372adc0ad8bad0566018c26980dd01de0d2c10d4063810e04f443e810500c502265418cdf0a9e27640bc4063827a1d0a002c089156e0af416781ad06fe056c0e182d1000a0d0c5d682b300aa29fc1a582251636021c04e86b50a42023c22385230ce219142eb85df03be1af40758ad910fa2ccc0018063022a11cc1f640938f5618aa008cab709c627643558b7d0cce2c0434983fb0466277c05f84e313b200442d28a8f08620d9c358810680bf0a0c2d3815080bb00e44308afb003e0174159401f95f622ac00f405d863e250443e403d85f2277201cc03906ca01741598bbd134205bc01e891280bb00e40cb82f900ba0394489405d832e00f652385f701d100e643082b905f2080c07188ab06ca2afc36289170d9e1b2c0a08913122a00f40908197007223ac0618291117a20bc4a582cf16fa00645af8b79047a08ec097873f0eae1c0c38c8aad017600dc002809300be01740e6824106c500f60a086c5122e0acc01e8051959a21f201ec6c5122e050415984eb10c21b3c48988ab007a22f4547894b16fa279c0b280b500a203a201ec2b302822184362891709d62aac47584a90d9e244c15c82f900f60274148803d06ee0134167857b003606f4051407b9296218203bcc270e8501b605580b300f60aca027c16f122500d601a804f029e244c0a580cf157d013e01a8283068621f45828861064e0d3454d8b6d17fa0d2c159821b062201dc35086c104420f5448985f1009d00d60368917006a22ac552834b069a048c2d38665062a026c33d4123831a244a036c917115601b203bcb0510c20cb409186c5112e0c2c0a5812101e203044b381bd00ee0226360856480ef0d3455285a7050e06fc1a581070e8e08ac1228213048e100403b400b89aa002a01acabf17ba244c55f834f112e1a8c044803505662ef40b74089922e15944758abf069e225c044816e806b2afc1a78897160a00d2095c03b122d00d643083310069005e0a58016824730dc66180088237245435f81428223053415940fb8d222bec35640f980d20442030c06110f9031e28182b281331404159409786b221f2038c5a11049015e06382b28087101c04c402f869a0da426f8097054d001e09f8007005e0554011812d00e100be5a08145157e001c021819f0dae245c0c48057033e1b5c48b86910e86138c35689f70bee00ba067ca4300a5015e17e80c91382244a021c123000e010c0448abe808704ac55f8cc5113e245c0a28abf0192249456c80571186166c4808301090e20b406780430236277a021c629005a0a1c59b400796821b5c4fd8abf0d0e032400384b30956127c45c88ef161e166c0294007968205143518abf198a03240f082fd030e2f0c00388eb15b2171c18080fb11ce010c2cd88b8800f1a8c06481e1030e064c11380f9000d067e17e89c0800f277c00388ea832b0cc42bd82b283270d6455f40f985fa23ac07c89c1030e207c55f8cc5178622e402b859b11ce121c067811a83132ef41594187957e2ef461182b280d701ac15941818f36085429a8b2e82f30ae4167834d0696090a0bbc18b0565005600a82b282e70a1c2fb89d682d7011400441638b3205861458150826306240db8214824f1a4c2f786ac824b070415e82ce82370ae44f240fb81f61a3a07ac6cf157d032e5cc8c9f024d014607a8b99193e014414b40c980460322036c283154a0d2c14e806c81931b1c370814280e3208448c403180d202b2016c03100e200b417880c911220bdc1e888030236258a064c031005a0bdc17880cb00e102b60888742805b00b4113807d015900b601680690d960444578407180e20bc40924071819201c4094c10f0e8501c603889f08193032417b8adb05c1032601880f115b60322078c09111d50326064802d044d01c603e8962806301c401889f100d230aa018c03119dd02b608880088117043c004403180a61afc018808b018a00240568491171e015c1cb8540815b014c09486bf0062022c004856d0d8e02b416b80f10495))) (q (ReplayFast.packedGroup 6 0x3c475808900a602141b285990c520d841af80e900f2068402685ed00360162007c00110c202dc03d400b8db6244c0678060801306ac3a140058dae245409b806106ca000443082b9001a23e4002800f00c2025c36d8061026e1b5c48a80050d4600343f481b3000221840478009057202cc489836511560b441678cdf05aa02740e180cd0016134c06380a3004a0fb42eb82e504b610b42fc808d051a1ae432d400b85f2030c06e809b00560de2004c00110c2244c45588251612115c03781ed13da002c05c80a7001224fc2f885f904590016002887d0166020a007c2b505a223ac04e806d01822af445e4009850e310a003c94b037a00640e1809d014a033462b801d0e4200ac5d880da8003003c00488251226033c0008917000e018444b400f8002245c003804a8013000448b800700ee225a000c007112e0024489800f000206540344001800e225c00087e9002e0bbc0564017805a245400480010fd2001c44b803d104a115c007891305de22ac57d8173050e19942bd8b81085a02ac07788eb09c6049c356823b0cd61d7422c84dd002d003e00780010fd2009c06288eb09e21d0c0048913000e225c1778aff01f1009e00388970012244c01380690636283443e402780021fa40038c0b112d003e003889700021fa40d182ef01620de40168915001200043f48007112e02c401e882508ae02ac13b800f004e005e003889705de232416d400f81560bbc05881a301fe04240cc816902ba0372004c00f000e225c0b7803500021fa40038897001205bc177837901862ef40074009801e1a44003889702de0dbc003889700021fa41778aa3141d00060168915000e225c00082ed00e2001c44b8009002e00bc07a803309d600c2019c007112e002400b80f506b221f40a980eb07d100c66498096805f001c44b816f0011005e004802d122a001c44b800105da2094455800f148e17ec2f9816f06c22df433c8217002e09e40f88c2914e9005e00b8a6d037e094c17280d1180d005e1428b7d04a5003e00380f5112d002600388970002244c1b6800f00122bec4a0887d062206ec3a140098012020c43e40098012043c003889700020bb4412869702f60d541ab8acd013a015c42388eb024e016c321400f8002001c44b837306da1a8c033803b01160b643a18097008a025411c800f082a1872000c007112e000443e831b005d0006003889700020d6403340018002001c44b8acd002e001c44b80b1104a1a5c4898a0d17b60404042803111d61ab42f6808101ae0de2000c2c1061600b448a8679000e225c455800111f203541ab809706aa0bac07a806703da00cc5668c07043600c447584e302bd00c6003889700d20102000c007112e000400bc35901e90006016891500620d541ab8007112e2b3405880010d2e1a8c48984570066024c0bd8017024e23ac020c0570251005e23680e3115606043b086ff07461e9445e80ed002e23ac24780de802f010412980170b82016a018c007112e05bc0198030806b2ef4058403395f62502017c03305b900b60038897028a001c44b82f1006a02c40778007112e23ac021802f122e032407d802c806b00bc48b80c9122615ec016403383721d0a017c0070dae225a003c07d006600bc48a80c91226001c44687e8800f01f40178915198a00cc00380470192244c2bd8916805f00d448b802f06ca307c55b807d1156067407388ab006600d418a8916806b0d9401780f100fa0d0c43e8055006a209202ac2f319a631aa017c07d006601543f48175150600cc02a87e902ea331403e88ab12260194017891680ab015403e8033018a017c412828308ce2a6c0b3405f80aa031403e88ab05e6119c0b38185122e30ec125405580aa06940c883ed02b2245c03e805f08a622ac054816301cd017e02a81591a21015601980550fd20c6407e891680ab015441282f3018a040a02ac03302fa2a9403e403380fa03dc3f48105104a00cc02a8aa4806701cc083807d020a20941b2828301ee1fa4078809101ca22ac13e805f00661154079887c806720943f482e3037a32fc01988bc820f01f407b87e9122e3314031806518be244a039c36500e6046c48b407386ca0394083822708aa01cc17141078d2e2454064807d15f61aa2082c36501ca334c1718455049503de1b280e501ee0bcc081ccd305c103de03e8365104a03dc01a891481ef0b2c5ec896281e70d24073407d849601f404140e58156015c078408381ee1d0a02cc0590105015602a8ab703060392077c05705bd01c6038805281d717b40b540e582ea05da01ac035112d038668383948133026423340598242016206ec1470565021e04382b281b3063c15940d782720aca065c19b0565030e0cb82b28183144c15940bf865a0aca05dc31f056502ce19c82b281630cc415940ab81820aca051c5150565026e08b82b281271ad40ed406782822afa032c6c1157d01863628abe808f1afc55f40438d962afa014c5a51559005e22481028027008c00b8013198a2afc023891501922e7200bccc5157e04fc4c880138046018445580130306317c1b489130b7a03cc05780cb0266245a009c013122e052c5fe4013811e004c02a8ab7026a22ac03084fd036e2e6400b8647031a2afc1a8869115de0b4c15f84c106d21aec144811c802f22ac489882f02c1004e009864701ce) (q (ReplayFast.packedGroup 5 0x2dec3f4800d01ea0172006c0010006245c43080050016001c5bd87e9007205240284009912e001c4558003122e0014005820300122a6c144826c80130004430894b129a00044308005016a029400588ab04060024315400b800a000c48b8007177a002c455800110c2000c48b8005104a01d4007400b9156000c48b8005000e209444b8c7300160eac0be84eb17c22db45be86ab0ab21a4c1fa82fe801722ac00088610006245c003800502fa13ac45e8acb16fa049457485590d2610ac0084007800e307c006816f00150036002800110c2003427e87e8801b00040068003122e001c60f80390292025a006c001104a001c60f8003122e218400288ab00ea013a005c00110c20014001801f122d001e0058003122e0014455831501cd00160038003122e001400088611156003401f87e8801b00140068013183e00040018917007202ec04b40138002218415c8b09059d001e006800110c2001400387e90026225c0b780030255003600088610006245c00288ab001a1fa401f800110c21fa4009800a801b00140068897000e22ac0018185122d001e00a8006801b0014006800f81ea244a006c00110c2000c48b864707e60174412400b80ce225a003c8eb0002218415c8003122e00144558320800b324c43e8343192621f41ac889701ea244c03580070002218400189171156001406180cb01b21fa401080bd10fa0aec34b8953129e05ec5be85bd16be02bc172822d035e1c54089400580022184005800512a621f2005c89701ea244c035800700022184001891711560274002887d05761a5c00587e9059e028405786ab16fa134c27380dd02162d7c18681af05c9002e00189170002218434b82bb122622ac01c88250d5217d42f782cf16fa00640e0821c800f324c43e8343000a2bb443e4005912e01ac04140038266244c0078005112e092c003800110c204cc489800d000a225c005800300261fa454181651932030414580bf02220124069400f801a001444b800b02fa2a0a006c005112e092c00288970002001c005800310c2004c3f4800d0266003c25482b900fe02240be82d1129a0da404e81bd04ee2cf408683ec801f000443082b9122631cc5d6817d002622f454d8a8f05a20a5414084e9069a02d410a87610e0e0e2401b8028801b001444b800110c2004c3f48087000e002c00180c119320224359809f07da026453184a901c1002e0028897198a018a003c11b000b0004430808f11561b5c0308137122a001400584fd0fd20ae400688f912b6209417c8bad11d6124c00382ce80170014000886109fa018404b80610dae24543f4800b104a04ec00286db1226) (ReplayFast.packedGroup 0 0x23000a000c48b8007177a002400580070006245c0008861000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h31 h44 h50 h58 h64 h66 h73 h113 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3969,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z969 u91 91),(R u37 Z1915 37),Z2780⟩,⟨⟨(R u7 Z341 7),Z4061,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1191,(R (R Z2217 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨⟨Z594,Z4145,Z594,Z594⟩,(R Z1441 u91 91),Z2362,Z3328⟩,⟨Z776,Z1712,(R Z2593 u122 122),Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3991,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨Z443,Z4078,Z443,Z443⟩,Z1213,Z2260,Z3129⟩,⟨⟨Z652,Z4161,Z652,Z652⟩,Z1530,Z2382,Z3424⟩,⟨Z801,(R Z1788 u3 3),Z2656,Z3825⟩⟩,⟨⟨⟨Z186,Z4009,Z186,Z186⟩,Z1083,Z2056,Z2850⟩,⟨⟨Z478,Z4111,Z478,Z478⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),(R u128 Z3292 128)⟩,⟨Z696,Z1546,Z2420,Z3496⟩,⟨Z866,Z1848,Z2685,Z3920⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4028 u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1128,Z2156,(R u128 Z2896 128)⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4129,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,(R (R Z1338 u89 89) u122 122),Z2340,(R u128 Z3308 128)⟩,⟨(R u71 Z749 71),(R u31 (R u27 Z1572 27) 31),(R u128 Z2473 128),Z3635⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R u101 Z1935 101),Z2790⟩,⟨⟨(R Z360 u136 136),Z4065,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1196,(R Z2221 u123 123),(R u128 Z3095 128)⟩,⟨⟨Z598,Z4149,Z598,Z598⟩,(R Z1445 u91 91),Z2368,Z3372⟩,⟨Z780,(R Z1737 u50 50),Z2613,Z3753⟩⟩,⟨⟨⟨Z155,Z3995,Z155,Z155⟩,(R Z1047 u5 5),Z2011,Z2811⟩,⟨⟨Z451,Z4089,Z451,Z451⟩,Z1222,Z2264,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4165,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1534,Z2389,Z3443⟩,⟨Z809,(R Z1817 u97 97),Z2666,Z3870⟩⟩,⟨⟨⟨Z247,Z4013,Z247,Z247⟩,(R Z1099 u150 150),(R u57 Z2070 57),Z2860⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4115,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u57 Z1254 57),(R Z2299 u173 173),(R u128 Z3296 128)⟩,⟨Z702,(R u31 Z1557 31),Z2434,Z3524⟩,⟨Z878,Z1867,Z2689,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4032,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u31 (R u7 Z1143 7) 31),(R (R Z2167 u105 105) u122 122),(R u57 Z2922 57)⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,(R u31 (R u27 Z1358 27) 31),Z2344,(R u128 Z3314 128)⟩,⟨Z761,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 (R u113 Z2516 113) 121),Z3651⟩,⟨Z917,(R u101 Z1895 101),(R u101 Z2742 101),(R Z3954 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1939 101),Z2794⟩,⟨⟨(R u1 Z389 1),Z4070,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1200,Z2252,(R u57 Z3106 57)⟩,⟨⟨(R Z620 u5 5),(R Z4153 u50 50),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2373,Z3385⟩,⟨Z788,Z1755,(R Z2619 u179 179),Z3794⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,Z1054,Z2028,Z2829⟩,⟨⟨Z455,Z4097,Z455,Z455⟩,Z1226,Z2268,(R u128 Z3199 128)⟩,⟨(R (R Z678 u30 30) u142 142),Z1538,Z2404,Z3469⟩,⟨(R u1 Z823 1),Z1824,Z2675,Z3900⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4018,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1108,Z2086,Z2866⟩,⟨⟨(R u27 Z496 27),(R Z4120 u50 50),(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),(R u128 Z3300 128)⟩,⟨(R u7 Z710 7),(R u31 Z1562 31),Z2450,Z3550⟩,⟨(R Z890 u50 50),(R u37 Z1874 37),Z2693,Z3936⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4053,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),Z2188,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4137,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1433,Z2348,Z3318⟩,⟨Z768,Z1649,(R u121 (R u113 Z2529 113) 121),Z3666⟩,⟨(R u27 Z922 27),(R u37 Z1906 37),Z2757,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R u37 (R u7 Z1962 7) 37),Z2798⟩,⟨⟨(R u1 Z402 1),Z4074,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1205,Z2256,(R u57 Z3116 57)⟩,⟨⟨Z629,(R Z4157 u50 50),Z629,Z629⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2378,Z3412⟩,⟨Z797,(R (R Z1763 u66 66) u97 97),Z2652,Z3820⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4005,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1067,Z2033,Z2834⟩,⟨⟨Z460,Z4105,Z460,Z460⟩,(R u57 (R u27 Z1239 27) 57),Z2273,(R u31 Z3231 31)⟩,⟨Z689,Z1542,Z2411,Z3475⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z1840 u44 44) u164 164),Z2680,Z3910⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4023,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1124,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u27 Z512 27),Z4124,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1328,Z2333,(R u128 Z3304 128)⟩,⟨(R u31 (R u7 Z722 7) 31),(R u31 (R u27 Z1566 27) 31),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3612⟩,⟨Z895,(R u37 Z1880 37),(R u37 Z2703 37),Z3941⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4057,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1183,(R (R Z2194 u44 44) u171 171),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z586,(R Z4141 u50 50),Z586,Z586⟩,Z1437,Z2354,Z3323⟩,⟨Z772,(R Z1653 u95 95),(R u113 Z2573 113),Z3701⟩,⟨(R u27 Z935 27),(R u37 Z1910 37),Z2769,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3971,(R u1 Z6 1),(R u1 Z6 1)⟩,Z970,(R u101 Z1932 101),Z2784⟩,⟨⟨(R u7 Z342 7),Z4062,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1193,(R Z2218 u105 105),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z595,Z4146,Z595,Z595⟩,(R Z1442 u91 91),Z2365,Z3351⟩,⟨Z777,Z1723,Z2594,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1028,(R u101 (R u71 Z1997 71) 101),Z2807⟩,⟨⟨Z444,Z4079,Z444,Z444⟩,Z1217,Z2261,Z3158⟩,⟨⟨Z653,Z4162,Z653,Z653⟩,Z1531,Z2383,Z3425⟩,⟨Z803,(R Z1791 u3 3),Z2657,Z3854⟩⟩,⟨⟨⟨Z187,Z4010,Z187,Z187⟩,Z1088,Z2060,Z2855⟩,⟨⟨Z479,Z4112,Z479,Z479⟩,(R u57 (R u27 Z1250 27) 57),(R u37 Z2285 37),(R u128 Z3293 128)⟩,⟨Z699,(R u31 (R u27 Z1554 27) 31),Z2427,Z3501⟩,⟨Z869,Z1856,Z2686,Z3922⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4029,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1129,(R (R Z2164 u105 105) u122 122),Z2908⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R (R Z1339 u89 89) u122 122),Z2341,(R u128 Z3309 128)⟩,⟨(R Z754 u95 95),(R u31 Z1577 31),(R u128 Z2475 128),Z3641⟩,⟨Z905,(R u101 Z1889 101),(R (R Z2722 u49 49) u181 181),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3975,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1936 101),Z2791⟩,⟨⟨(R u71 Z366 71),Z4067,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1197,(R (R Z2222 u105 105) u123 123),(R u128 Z3096 128)⟩,⟨⟨Z599,Z4150,Z599,Z599⟩,Z1447,Z2370,Z3373⟩,⟨Z782,Z1749,(R (R Z2615 u49 49) u179 179),Z3754⟩⟩,⟨⟨⟨Z156,Z3996,Z156,Z156⟩,(R Z1049 u5 5),Z2022,Z2813⟩,⟨⟨Z452,(R Z4091 u50 50),Z452,Z452⟩,Z1223,Z2265,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4166,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1535,Z2392,Z3445⟩,⟨Z811,Z1818,Z2667,Z3872⟩⟩,⟨⟨⟨Z264,Z4014,Z264,Z264⟩,(R (R Z1100 u30 30) u150 150),(R u57 Z2074 57),Z2862⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4116,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1288,(R u101 Z2304 101),(R u128 Z3297 128)⟩,⟨Z703,(R u31 (R u27 Z1558 27) 31),Z2435,Z3525⟩,⟨Z881,Z1868,Z2690,Z3930⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4033,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u31 (R u7 Z1146 7) 31),(R (R Z2168 u105 105) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z557,(R Z4134 u50 50),Z557,Z557⟩,(R (R (R u27 Z1365 27) u28 28) u155 155),Z2345,(R u128 Z3315 128)⟩,⟨Z762,Z1644,(R u121 (R u113 Z2519 113) 121),Z3661⟩,⟨Z918,(R u101 Z1901 101),(R u113 (R u101 Z2745 101) 113),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1940 101),Z2795⟩,⟨⟨(R u1 Z392 1),Z4071,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1201,Z2253,(R u57 Z3110 57)⟩,⟨⟨(R Z621 u5 5),(R Z4154 u50 50),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2374,Z3386⟩,⟨Z790,(R (R Z1760 u66 66) u97 97),(R u113 Z2632 113),Z3795⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,Z1056,Z2029,Z2830⟩,⟨⟨Z456,Z4099,Z456,Z456⟩,Z1228,Z2269,(R (R Z3209 u122 122) u125 125)⟩,⟨Z682,Z1539,Z2406,Z3470⟩,⟨(R (R Z833 u49 49) u145 145),Z1825,Z2676,Z3902⟩⟩,⟨⟨⟨Z287,Z4019,Z287,Z287⟩,Z1112,Z2117,Z2869⟩,⟨⟨(R u27 Z499 27),(R Z4121 u50 50),(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,(R u128 Z3301 128)⟩,⟨(R u31 (R u7 Z713 7) 31),(R u31 Z1563 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3609⟩,⟨Z891,(R u37 Z1875 37),Z2698,Z3938⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4054,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),Z2189,(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4138,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1434,Z2349,Z3319⟩,⟨Z769,(R u128 Z1650 128),(R u121 (R u113 Z2532 113) 121),Z3668⟩,⟨Z924,(R u37 Z1907 37),Z2762,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,(R u37 (R u7 Z1971 7) 37),Z2799⟩,⟨⟨(R Z410 u137 137),Z4075,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1206,Z2257,(R u57 Z3117 57)⟩,⟨⟨Z635,Z4158,Z635,Z635⟩,Z1527,Z2379,Z3413⟩,⟨Z798,Z1765,Z2653,Z3821⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4006,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z1072 u69 69),Z2034,Z2837⟩,⟨⟨Z462,Z4107,Z462,Z462⟩,(R u57 Z1242 57),Z2274,(R (R Z3232 u64 64) u191 191)⟩,⟨Z691,Z1543,Z2412,Z3488⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z1842 u44 44) u164 164),Z2681,Z3913⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4025,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1125,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z515 u3 3),Z4125,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1335 u89 89),Z2335,(R u128 Z3305 128)⟩,⟨(R u31 (R u7 Z725 7) 31),(R u31 Z1568 31),(R u128 Z2464 128),Z3613⟩,⟨Z897,(R u37 Z1882 37),(R u37 Z2708 37),Z3942⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4058,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1184,(R (R Z2195 u44 44) u171 171),(R u57 Z3010 57)⟩,⟨⟨Z588,Z4142,Z588,Z588⟩,Z1438,Z2356,Z3324⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),(R u113 Z2577 113),Z3703⟩,⟨(R Z940 u3 3),(R u37 Z1911 37),Z2773,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3972,(R u1 Z15 1),(R u1 Z15 1)⟩,Z971,(R u101 Z1933 101),Z2786⟩,⟨⟨(R u7 Z343 7),Z4063,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1194,(R (R Z2219 u105 105) u123 123),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z596,(R Z4147 u50 50),Z596,Z596⟩,(R Z1443 u91 91),Z2366,Z3352⟩,⟨Z778,Z1727,Z2600,Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3993 u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,(R u101 (R u71 Z1999 71) 101),Z2808⟩,⟨⟨Z446,Z4085,Z446,Z446⟩,Z1219,Z2262,Z3166⟩,⟨⟨Z661,Z4163,Z661,Z661⟩,Z1532,Z2385,Z3427⟩,⟨Z806,Z1799,Z2664,Z3866⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4011 u50 50),(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1097 u30 30) u150 150),Z2061,Z2856⟩,⟨⟨Z482,Z4113,Z482,Z482⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2290 37),(R u128 Z3294 128)⟩,⟨Z700,(R u31 Z1555 31),Z2430,Z3505⟩,⟨Z875,Z1865,Z2687,Z3924⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4030,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),(R Z2165 u105 105),(R u57 Z2919 57)⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,(R u31 (R u27 Z1352 27) 31),Z2342,(R u128 Z3310 128)⟩,⟨Z758,Z1606,(R u128 Z2480 128),Z3644⟩,⟨Z908,(R u101 Z1891 101),(R u101 Z2729 101),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3976,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1937 101),Z2792⟩,⟨⟨(R u71 Z367 71),Z4068,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1198,Z2250,(R u128 Z3097 128)⟩,⟨⟨Z602,Z4151,Z602,Z602⟩,(R (R Z1472 u30 30) u157 157),Z2371,Z3382⟩,⟨Z785,Z1750,(R (R Z2616 u49 49) u179 179),Z3756⟩⟩,⟨⟨⟨Z157,Z3997,Z157,Z157⟩,Z1050,Z2025,Z2815⟩,⟨⟨Z453,Z4093,Z453,Z453⟩,Z1224,Z2266,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4167,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,Z1536,Z2394,Z3446⟩,⟨(R u1 Z814 1),Z1819,(R Z2670 u50 50),Z3896⟩⟩,⟨⟨⟨Z267,Z4015,Z267,Z267⟩,(R (R Z1101 u30 30) u150 150),(R u57 Z2076 57),Z2863⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4117,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1296,(R u101 Z2311 101),(R u128 Z3298 128)⟩,⟨Z704,(R u31 (R u27 Z1559 27) 31),Z2437,Z3545⟩,⟨(R Z887 u50 50),Z1869,Z2691,Z3932⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4050,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),Z2170,(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4135,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1431,Z2346,(R u128 Z3316 128)⟩,⟨Z764,(R u128 Z1645 128),(R u121 (R u113 Z2523 113) 121),Z3663⟩,⟨(R u27 Z919 27),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2753,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3980,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1017,(R u101 Z1941 101),Z2796⟩,⟨⟨(R u1 Z396 1),Z4072,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1202,Z2254,(R u57 Z3111 57)⟩,⟨⟨(R Z625 u5 5),(R Z4155 u50 50),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3388⟩,⟨Z795,(R (R Z1761 u66 66) u97 97),(R Z2645 u123 123),Z3810⟩⟩,⟨⟨⟨Z161,Z4002,Z161,Z161⟩,Z1058,Z2030,Z2832⟩,⟨⟨Z457,Z4101,Z457,Z457⟩,Z1231,Z2270,Z3211⟩,⟨Z685,Z1540,Z2408,Z3471⟩,⟨(R u65 Z840 65),Z1830,Z2677,Z3904⟩⟩,⟨⟨⟨Z288,Z4020,Z288,Z288⟩,Z1121,Z2124,Z2875⟩,⟨⟨(R u27 Z503 27),Z4122,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2330,(R u128 Z3302 128)⟩,⟨(R u7 Z714 7),(R u31 (R u27 Z1564 27) 31),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨Z892,(R u37 Z1876 37),Z2699,Z3939⟩⟩,⟨⟨⟨Z334,Z4055,Z334,Z334⟩,(R Z1177 u95 95),(R (R Z2191 u44 44) u171 171),(R u57 Z3001 57)⟩,⟨⟨Z575,Z4139,Z575,Z575⟩,Z1435,Z2351,Z3321⟩,⟨Z770,(R u128 Z1651 128),(R u113 (R Z2537 u97 97) 113),Z3670⟩,⟨(R u27 Z926 27),(R u37 Z1908 37),Z2767,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3989,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,(R u37 (R u7 Z1973 7) 37),Z2800⟩,⟨⟨Z440,Z4076,Z440,Z440⟩,Z1210,Z2258,(R u57 Z3123 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4159,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1528,Z2380,Z3417⟩,⟨Z799,Z1773,Z2654,Z3823⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,(R Z1075 u69 69),Z2051,Z2839⟩,⟨⟨Z464,(R Z4108 u50 50),Z464,Z464⟩,(R u57 Z1244 57),Z2275,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z693,Z1544,Z2414,Z3491⟩,⟨Z864,(R (R Z1843 u44 44) u164 164),Z2682,Z3916⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4026,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1126,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z526,Z4126,Z526,Z526⟩,(R (R Z1336 u89 89) u122 122),Z2336,(R u128 Z3306 128)⟩,⟨(R u71 Z742 71),(R u31 Z1569 31),(R u128 Z2471 128),Z3632⟩,⟨Z899,(R u37 Z1883 37),(R u37 Z2710 37),Z3944⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4059 u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1187,Z2201,(R u57 Z3011 57)⟩,⟨⟨Z591,Z4143,Z591,Z591⟩,Z1439,Z2359,Z3325⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),Z2583,Z3706⟩,⟨Z950,(R u37 Z1913 37),(R Z2774 u50 50),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3973,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z973,(R u101 Z1934 101),Z2788⟩,⟨⟨(R u7 Z344 7),Z4064,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1195,(R (R Z2220 u105 105) u123 123),Z3052⟩,⟨⟨Z597,Z4148,Z597,Z597⟩,(R Z1444 u91 91),Z2367,Z3353⟩,⟨Z779,(R Z1735 u50 50),Z2604,Z3752⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z2810⟩,⟨⟨Z450,Z4087,Z450,Z450⟩,Z1221,Z2263,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z665,Z4164,Z665,Z665⟩,Z1533,Z2388,Z3430⟩,⟨Z808,(R Z1814 u97 97),Z2665,Z3868⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4012,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1098 u30 30) u150 150),(R u57 Z2067 57),Z2859⟩,⟨⟨Z485,Z4114,Z485,Z485⟩,(R u57 Z1253 57),(R u37 Z2294 37),(R u128 Z3295 128)⟩,⟨Z701,(R u31 Z1556 31),Z2432,Z3519⟩,⟨Z876,Z1866,Z2688,Z3926⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4031,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u31 (R u7 Z1137 7) 31),(R (R Z2166 u105 105) u122 122),(R u57 Z2921 57)⟩,⟨⟨Z548,Z4132,Z548,Z548⟩,(R u31 (R u27 Z1353 27) 31),Z2343,(R u128 Z3311 128)⟩,⟨Z759,(R u31 Z1614 31),Z2483,Z3645⟩,⟨(R Z913 u66 66),(R u101 Z1892 101),(R u101 Z2736 101),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3977,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1938 101),Z2793⟩,⟨⟨Z386,Z4069,Z386,Z386⟩,Z1199,Z2251,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z605,Z4152,Z605,Z605⟩,(R (R Z1494 u89 89) u95 95),Z2372,Z3384⟩,⟨Z787,Z1752,(R (R Z2618 u49 49) u179 179),Z3757⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,Z1051,Z2026,Z2817⟩,⟨⟨Z454,Z4095,Z454,Z454⟩,Z1225,Z2267,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z677 u30 30) u142 142),Z1537,Z2401,Z3449⟩,⟨(R u1 Z817 1),Z1821,Z2674,Z3898⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4016,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1102 u30 30) u150 150),(R u57 Z2080 57),Z2865⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2317 101),(R u128 Z3299 128)⟩,⟨Z705,(R u31 (R u27 Z1560 27) 31),Z2439,Z3548⟩,⟨(R Z889 u50 50),(R u37 Z1873 37),Z2692,Z3934⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4051,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u31 (R u7 Z1149 7) 31),Z2185,(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4136,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1432,Z2347,Z3317⟩,⟨Z765,(R u128 Z1647 128),(R u121 (R u113 Z2525 113) 121),Z3665⟩,⟨Z921,Z1905,Z2755,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3981,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1018,Z1957,Z2797⟩,⟨⟨(R u1 Z398 1),(R Z4073 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1203,Z2255,(R u57 Z3112 57)⟩,⟨⟨Z628,(R Z4156 u50 50),Z628,Z628⟩,(R (R Z1498 u89 89) u125 125),Z2376,Z3390⟩,⟨Z796,(R (R Z1762 u66 66) u97 97),Z2647,Z3816⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4003,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1060,Z2031,Z2833⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,Z1233,Z2272,(R u31 Z3226 31)⟩,⟨Z687,Z1541,Z2409,Z3472⟩,⟨(R u65 Z843 65),(R (R Z1839 u44 44) u164 164),Z2679,Z3908⟩⟩,⟨⟨⟨Z293,Z4022,Z293,Z293⟩,Z1123,Z2126,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u27 Z509 27),Z4123,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1326,Z2332,(R u128 Z3303 128)⟩,⟨(R u31 (R u7 Z719 7) 31),(R u31 (R u27 Z1565 27) 31),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩,⟨Z894,(R u37 Z1879 37),Z2700,Z3940⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4056,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1182,(R (R Z2193 u44 44) u171 171),(R u57 Z3002 57)⟩,⟨⟨Z580,Z4140,Z580,Z580⟩,Z1436,Z2353,Z3322⟩,⟨Z771,(R u128 Z1652 128),(R u113 Z2570 113),Z3689⟩,⟨(R u27 Z932 27),(R u37 Z1909 37),Z2768,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,(R u37 (R u7 Z1974 7) 37),Z2802⟩,⟨⟨Z441,Z4077,Z441,Z441⟩,Z1212,Z2259,(R u57 Z3124 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4160,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1529,Z2381,Z3420⟩,⟨Z800,(R Z1787 u3 3),Z2655,Z3824⟩⟩,⟨⟨⟨Z185,Z4008,Z185,Z185⟩,Z1076,Z2054,Z2841⟩,⟨⟨Z465,Z4110,Z465,Z465⟩,(R u57 Z1245 57),Z2276,(R u128 Z3291 128)⟩,⟨Z694,Z1545,Z2415,Z3495⟩,⟨Z865,(R (R Z1844 u44 44) u164 164),Z2683,Z3919⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4027,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1127,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4127,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R (R Z1337 u89 89) u122 122),Z2339,(R u128 Z3307 128)⟩,⟨(R u71 Z746 71),(R u31 (R u27 Z1571 27) 31),Z2472,Z3633⟩,⟨Z901,(R u37 Z1885 37),(R u37 Z2714 37),Z3945⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4060,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1189,Z2203,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z593,Z4144,Z593,Z593⟩,Z1440,Z2361,Z3327⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),Z2586,Z3742⟩,⟨Z956,(R u37 Z1914 37),(R Z2776 u50 50),Z3968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
