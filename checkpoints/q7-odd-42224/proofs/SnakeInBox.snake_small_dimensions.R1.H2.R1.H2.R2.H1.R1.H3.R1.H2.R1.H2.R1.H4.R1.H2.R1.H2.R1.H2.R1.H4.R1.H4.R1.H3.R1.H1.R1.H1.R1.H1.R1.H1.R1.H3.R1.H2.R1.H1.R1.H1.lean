import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 127005875298467) (lf 121510330671253) (lf 3522841)) (node (lf 14161207443) (lf 35737416572945) (lf 139103053717709) (lf 3473751)) (node (lf 972865490711117960) (lf 9224218816401005428890) (lf 9076870067985174806694) (lf 109961632350236)) (node (lf 123705863938201) (lf 1884359) (lf 1859763) (lf 126458065109076))) (node (node (lf 22541666164741) (lf 128104984289447) (lf 5973385241) (lf 3309867)) (node (lf 99516071190675) (lf 3959873587) (lf 1843297) (lf 3539301)) (node (lf 51129505521685) (lf 139100905971869) (lf 7449976939) (lf 126455112319016)) (node (lf 1351717) (lf 181426532859980) (lf 1007675) (lf 1351717))) (node (node (lf 900812294115631236) (lf 1053937981860438178) (lf 14564270233) (lf 3391803)) (node (lf 7822230220957683957892) (lf 1387137825643986964) (lf 15772459235) (lf 3539315)) (node (lf 2214846487) (lf 21475368992) (lf 68726792233005) (lf 125356405981236)) (node (lf 125905424130211) (lf 15906611405) (lf 25636585566) (lf 125905424130211))) (node (node (lf 9731940489) (lf 7449468967) (lf 68725987057749) (lf 3195211)) (node (lf 10330320810210796666888) (lf 105015642742935) (lf 1062977070778040516) (lf 3473791)) (node (lf 53328528777241) (lf 11953868503918762827780) (lf 16040902830) (lf 138550948364346)) (node (lf 1368103) (lf 14698586323) (lf 3482023) (lf 1368103)))) (node (node (node (lf 10872832132) (lf 1035927981531660455) (lf 990909030104334484) (lf 3522847)) (node (lf 29139004465171) (lf 106114751783081) (lf 9298167940976811344076) (lf 3318163)) (node (lf 10404368998033204142098) (lf 103916399665325) (lf 57731273269289) (lf 126454307012636)) (node (lf 123705863905425) (lf 44535120453641) (lf 2023607) (lf 126458870415456))) (node (node (lf 40134926016521) (lf 1044931881915957412) (lf 53332287332425) (lf 3391797)) (node (lf 117110136283283) (lf 12282405043) (lf 12986944728738332016672) (lf 3506535)) (node (lf 86322065875085) (lf 106115691405495) (lf 7181459499) (lf 116559775957036)) (node (lf 55528894275619) (lf 15705260236) (lf 16846119099) (lf 55528894275619))) (node (node (lf 95118293049477) (lf 130304007577765) (lf 6241869851) (lf 3408193)) (node (lf 2080579607) (lf 103366241173668) (lf 15772442787) (lf 3219847)) (node (lf 6375596055) (lf 12953575613) (lf 139104127639725) (lf 105565330604086)) (node (lf 99517413531813) (lf 53331750395921) (lf 1843393) (lf 99517413531813))) (node (node (lf 11879456905) (lf 11745452199) (lf 68725987057693) (lf 3342667)) (node (lf 10330573015638421438472) (lf 1107986125593821334) (lf 1062977070777794724) (lf 92369177608216)) (node (lf 35736342700049) (lf 125908377247941) (lf 811091) (lf 125357211287616)) (node (lf 56628540153895) (lf 46734814781461) (lf 3162383) (lf 56628540153895)))) (node (node (node (lf 11074084997) (lf 10920688686960707141640) (lf 6375923735) (lf 3227943)) (node (lf 46731190542357) (lf 106114751733905) (lf 794719) (lf 3490145)) (node (lf 120409073885339) (lf 139100906021037) (lf 128108608659625) (lf 98967321215016)) (node (lf 2885984291) (lf 128107132035271) (lf 16510681304) (lf 1867876))) (node (node (lf 110511187370117) (lf 1044931881915941000) (lf 15101272277) (lf 3522869)) (node (lf 99516071190661) (lf 12550856883) (lf 15101206689) (lf 3285391)) (node (lf 6936696433977169445004) (lf 106115691372703) (lf 16040943787) (lf 1409068)) (node (lf 55528894308389) (lf 7315497029) (lf 208915598884956) (lf 55528894308389))) (node (node (lf 1302673) (lf 8707709976289488486564) (lf 9224371956933029675162) (lf 3547567)) (node (lf 10256632915856673923090) (lf 103366241058964) (lf 13134568226422340206628) (lf 3441021)) (node (lf 10671579287) (lf 869299194305052832) (lf 139104127393965) (lf 125356540198966)) (node (lf 125906229469349) (lf 123159329734856) (lf 3195139) (lf 125906229469349))) (node (node (lf 14027202705) (lf 16040452263) (lf 105180088500219139439820828) (lf 3391829)) (node (lf 88520954929289) (lf 11585104749883086422042) (lf 13208364209916567371846) (lf 116558433779736)) (node (lf 87046200935750735069642768) (lf 954875284611965060) (lf 2056439) (lf 116561655005256)) (node (lf 10847144907794660253730) (lf 12544182333624451366932) (lf 3293455) (lf 10847144907794660253730)))) (node (node (node (lf 13221666949) (lf 10920940892388331929608) (lf 1540282755513368598) (lf 3408169)) (node (lf 29139004465157) (lf 3691421747) (lf 6376087583) (lf 3391845)) (node (lf 981886983952621714) (lf 139101174472885) (lf 15638241449) (lf 109962437656616)) (node (lf 12013838499) (lf 7969930299079227113608) (lf 8389615707) (lf 2064508))) (node (node (lf 110512261177481) (lf 102815948431523) (lf 14564368537) (lf 3473719)) (node (lf 117108525670533) (lf 12550824083) (lf 6778806307) (lf 3359091)) (node (lf 8117414155484147122316) (lf 864796144030826654) (lf 59930565189677) (lf 105565196386356)) (node (lf 55528894275589) (lf 15906513101) (lf 16980353213) (lf 55528894275589))) (node (node (lf 1187857) (lf 3288719403) (lf 53332555816989) (lf 3457353)) (node (lf 86871620378770) (lf 1396146124410372118) (lf 128108474425541) (lf 3359103)) (node (lf 35736342749213) (lf 55531042054213) (lf 7449927727) (lf 105565599039546)) (node (lf 125905692565637) (lf 6107603027) (lf 3293443) (lf 125905692565637))) (node (node (lf 1812111379) (lf 35737416622125) (lf 121510733455517) (lf 3539285)) (node (lf 720660063086346376) (lf 7010609527555859234970) (lf 9076870068535266394278) (lf 94568469331996)) (node (lf 106113677910169) (lf 1630279) (lf 2056419) (lf 1638472)) (node (lf 127004935774371) (lf 119311307530437) (lf 3326231) (lf 127004935774371))))) (node (node (node (node (lf 1204357) (lf 127005875364007) (lf 990910679573217476) (lf 3195163)) (node (lf 7748434236364146507923) (lf 11215841098488869093392) (lf 121510330736797) (lf 3490135)) (node (lf 17044376608787) (lf 9224227823600260169882) (lf 1908841) (lf 116558702215196)) (node (lf 106113677893777) (lf 1646665) (lf 1728691) (lf 1736788))) (node (node (lf 40133852209157) (lf 128104447402121) (lf 6510288969) (lf 3326251)) (node (lf 117108257235091) (lf 3691405347) (lf 12986944728738600517712) (lf 3359079)) (node (lf 88521223397525) (lf 139100905906333) (lf 7315742763) (lf 1376296)) (node (lf 29139809902627) (lf 1794253) (lf 16980599019) (lf 29139809902627))) (node (node (lf 900812294652502148) (lf 1417261) (lf 1794139) (lf 3522875)) (node (lf 1237015) (lf 1387137825643986964) (lf 15369789603) (lf 3252619)) (node (lf 6375612447) (lf 175926222913568) (lf 13429720636300764741676) (lf 126455917625396)) (node (lf 99517413499043) (lf 14832738445) (lf 25636487262) (lf 99517413499043))) (node (node (lf 10805715085) (lf 11879702695) (lf 53332555767837) (lf 3244363)) (node (lf 10330573015638421454868) (lf 855784546461073558) (lf 1062977070778040484) (lf 3506559)) (node (lf 35736342732817) (lf 117111747322053) (lf 1007715) (lf 109964048269376)) (node (lf 30239321546787) (lf 14295916691) (lf 3514795) (lf 30239321546787)))) (node (node (node (lf 1089541) (lf 1035927981531652258) (lf 990910679573102740) (lf 3178785)) (node (lf 46732801122323) (lf 106114751766697) (lf 1826911) (lf 3375457)) (node (lf 87421711769747) (lf 103916399665309) (lf 57731139051561) (lf 1277980)) (node (lf 8265006124671624773776) (lf 44535120437257) (lf 16577781943) (lf 1835104))) (node (node (lf 40134926082057) (lf 8560081976655523119240) (lf 53332287332377) (lf 3424565)) (node (lf 86321931657349) (lf 12550840499) (lf 12986944727638820388896) (lf 3539303)) (node (lf 121506572230805) (lf 106115691405487) (lf 16040960235) (lf 123156845821996)) (node (lf 29140078370853) (lf 1679437) (lf 2072701) (lf 29140078370853))) (node (node (lf 112711552966797) (lf 130304812916909) (lf 6376087579) (lf 3440961)) (node (lf 3691192343) (lf 103366241173652) (lf 1053968771944571042) (lf 3375485)) (node (lf 10551960966121102983190) (lf 12953575601) (lf 139104127590605) (lf 109963377180726)) (node (lf 95119098552453) (lf 53331750363153) (lf 16913268928) (lf 95119098552453))) (node (node (lf 14026940553) (lf 12819226795) (lf 68725718556749) (lf 3178833)) (node (lf 88520954929301) (lf 1107989974220062870) (lf 1892455) (lf 98966247473176)) (node (lf 53328528744465) (lf 117111747289221) (lf 811059) (lf 126456722931776)) (node (lf 56628540137507) (lf 51132995510293) (lf 3211535) (lf 56628540137507)))) (node (node (node (lf 13221568645) (lf 10920940892388331929636) (lf 1540282755513466950) (lf 3260711)) (node (lf 29138736029701) (lf 864788446912544912) (lf 6510338079) (lf 3514795)) (node (lf 102815008776339) (lf 139100906021021) (lf 15638257865) (lf 100066832859176)) (node (lf 2886000675) (lf 119310502125705) (lf 2056315) (lf 138553766936676))) (node (node (lf 110512261111941) (lf 1400875) (lf 123709622493337) (lf 3359031)) (node (lf 117108257235077) (lf 12282388643) (lf 8302034753247350751392) (lf 3309935)) (node (lf 8117288054694580748428) (lf 105015911309487) (lf 9224444023324234498218) (lf 138550008840236)) (node (lf 55528088969221) (lf 7315628109) (lf 1711436586065690716) (lf 55528088969221))) (node (node (lf 1433745) (lf 8707709976289488486540) (lf 1810525) (lf 3178821)) (node (lf 87421443301523) (lf 1499191) (lf 13134550210374361710628) (lf 3473789)) (node (lf 12819095707) (lf 1613893) (lf 1957999) (lf 126456051843126)) (node (lf 125905424130181) (lf 123159329734800) (lf 3227907) (lf 125905424130181))) (node (node (lf 7674638256168252833928) (lf 16040583343) (lf 105181121517887267174711324) (lf 3424597)) (node (lf 119307817394327) (lf 105016045559979) (lf 13208337187768711561254) (lf 1245208)) (node (lf 88521357631641) (lf 1026932878649892996) (lf 2023651) (lf 123158724870216)) (node (lf 10847144912193109418018) (lf 12544200348022960848916) (lf 3326223) (lf 10847144912193109418018)))) (node (node (node (lf 13221798021) (lf 10920940892388331913224) (lf 1777753) (lf 3424553)) (node (lf 46732801187861) (lf 3959857203) (lf 778271) (lf 3424613)) (node (lf 1286173) (lf 106115557073053) (lf 128108474212521) (lf 116559507521576)) (node (lf 15235063971) (lf 8560262138234951729288) (lf 8389615675) (lf 15235063971))) (node (node (lf 110512261243017) (lf 129204227498147) (lf 15101272265) (lf 3506487)) (node (lf 117110136348821) (lf 1482805) (lf 7181492323) (lf 3391859)) (node (lf 8117414157133615890572) (lf 1581121) (lf 68726792478765) (lf 109963242962996)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 1139548160517701820) (lf 88255274378863047984037892))) (node (node (lf 5435957257) (lf 3288719399) (lf 68725718605909) (lf 3490121)) (node (lf 100066162565266) (lf 170427993604118) (lf 130307766132933) (lf 3383707)) (node (lf 35736342749209) (lf 55530236715013) (lf 1648378493627318318) (lf 116560715481146)) (node (lf 125906229436549) (lf 5704933395) (lf 3326211) (lf 125906229436549))) (node (node (lf 1812127763) (lf 35737416622121) (lf 139103053766813) (lf 3359063)) (node (lf 972865490711134356) (lf 9224227824150620029098) (lf 8781695141208057757862) (lf 98966515908636)) (node (lf 123705863954585) (lf 6912811079) (lf 2056403) (lf 138551887888456)) (node (lf 100617059377319) (lf 121510330785989) (lf 3375385) (lf 100617059377319))))) (node (node (node (node (lf 1335429) (lf 819750800968704162) (lf 990910679573217428) (lf 3277083)) (node (lf 1220629) (lf 97318524526761) (lf 139103053717661) (lf 3539287)) (node (lf 32437673631771) (lf 106115557187757) (lf 57731273498697) (lf 123155772080156)) (node (lf 123705863938193) (lf 44535120453701) (lf 1126035161941164210) (lf 138552693194836))) (node (node (lf 22541666230281) (lf 128104447385737) (lf 6510288921) (lf 3309873)) (node (lf 99516339626131) (lf 3691405331) (lf 12986944728738600517664) (lf 3424615)) (node (lf 88521223397517) (lf 9298023808194401697948) (lf 7449960547) (lf 138549740404776)) (node (lf 55528088969251) (lf 1925325) (lf 16980598971) (lf 55528088969251))) (node (node (lf 86321394720901) (lf 97318390292621) (lf 6376104027) (lf 3350935)) (node (lf 30238247673875) (lf 169328347742228) (lf 15772475619) (lf 3449251)) (node (lf 2080595991) (lf 175926222913568) (lf 139104127639781) (lf 1474612)) (node (lf 125905692565667) (lf 1712209) (lf 2072801) (lf 125905692565667))) (node (node (lf 11879456909) (lf 12819243183) (lf 68725987057741) (lf 3260747)) (node (lf 10330573011789929414664) (lf 1107989974220161190) (lf 1044961022799544484) (lf 3539327)) (node (lf 53328528777233) (lf 125908377215173) (lf 1007699) (lf 116561118134336)) (node (lf 30239724216359) (lf 119860996235410) (lf 3547567) (lf 30239724216359)))) (node (node (node (lf 2483200005) (lf 1384489) (lf 6376071191) (lf 3178789)) (node (lf 15944596496389) (lf 97318390276241) (lf 6510338139) (lf 3408225)) (node (lf 102815008792731) (lf 139100906021045) (lf 15638257893) (lf 138548935098396)) (node (lf 8265006124671624741008) (lf 99135754527523827993837576) (lf 2023641) (lf 138553498501216))) (node (node (lf 84122371432581) (lf 1044928033423917192) (lf 48933972287513) (lf 3473717)) (node (lf 99516339658901) (lf 12148170915) (lf 15101305041) (lf 3309933)) (node (lf 121506572230797) (lf 106115691405471) (lf 15906726059) (lf 125355869110316)) (node (lf 55528357437477) (lf 5436448837) (lf 1711436586065690716) (lf 55528357437477))) (node (node (lf 918828891648401540) (lf 130303739076749) (lf 14832853203) (lf 3506497)) (node (lf 3691175955) (lf 99517749035156) (lf 1876069) (lf 3391869)) (node (lf 10805829783) (lf 12953575585) (lf 139104127590573) (lf 116560447045686)) (node (lf 125905692598437) (lf 1513254010118275088) (lf 3162371) (lf 125905692598437))) (node (node (lf 11879587985) (lf 16040452267) (lf 68725718556701) (lf 3211601)) (node (lf 84122774184073) (lf 1414197357163462698) (lf 61029808365607) (lf 105563317338136)) (node (lf 53330676293657) (lf 125908377182341) (lf 679987) (lf 1572928)) (node (lf 56628540203047) (lf 12544200349672429731908) (lf 3244303) (lf 56628540203047)))) (node (node (node (lf 13221601413) (lf 89464347790445215167578120) (lf 1540282755513466902) (lf 3309863)) (node (lf 46730922074117) (lf 864788446912512144) (lf 6510338079) (lf 3539297)) (node (lf 120409073868947) (lf 106115557138605) (lf 15638257833) (lf 102265856147496)) (node (lf 11208532131) (lf 128106595131529) (lf 1024123) (lf 1884262))) (node (node (lf 92919001391241) (lf 10994736874783114616866) (lf 14564368585) (lf 3408183)) (node (lf 117110136316053) (lf 12282388627) (lf 6913040483) (lf 3342703)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 1941613) (lf 100067638165556)) (node (lf 29140078338053) (lf 14027432133) (lf 208915598770268) (lf 29140078338053))) (node (node (lf 1433759) (lf 8707709974640019669132) (lf 53332555817045) (lf 3375433)) (node (lf 100615582834835) (lf 170427993702438) (lf 13134568224772871192612) (lf 3506557)) (node (lf 12819095703) (lf 46734412161093) (lf 7449960551) (lf 1490998)) (node (lf 99517413499013) (lf 1728595) (lf 3252619) (lf 99517413499013))) (node (node (lf 1204243) (lf 8781505959783715651750) (lf 123709890977949) (lf 3473749)) (node (lf 119307280507017) (lf 105015911211163) (lf 13208364209366475784230) (lf 138548666662936)) (node (lf 106113677910173) (lf 1026937276696404100) (lf 2023635) (lf 125357748158536)) (node (lf 96218610196643) (lf 12544200349672429617172) (lf 3211543) (lf 96218610196643)))) (node (node (node (lf 7231862348606289805445) (lf 92919941079177) (lf 6510288981) (lf 3457321)) (node (lf 46732801122309) (lf 3557187619) (lf 15034212510) (lf 3457381)) (node (lf 51129505521691) (lf 103915996946589) (lf 15638012073) (lf 123156577386536)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 1007723) (lf 11476983971))) (node (node (lf 756688309946753156) (lf 129205167038635) (lf 123709622395033) (lf 3522871)) (node (lf 117110136283269) (lf 169328347856932) (lf 6913024035) (lf 3424627)) (node (lf 1302559) (lf 175926222913568) (lf 68726792429645) (lf 116560312827956)) (node (lf 95119098552483) (lf 15906480325) (lf 210014909087838) (lf 95119098552483))) (node (node (lf 3288604689) (lf 7449485359) (lf 68725718605853) (lf 3539273)) (node (lf 1253401) (lf 105015642841255) (lf 130307766132901) (lf 3408255)) (node (lf 53330676293663) (lf 55531042086981) (lf 16040935654) (lf 125356808634426)) (node (lf 8412490009117514285188) (lf 745555) (lf 3350935) (lf 8412490009117514285188))) (node (node (lf 10134659219) (lf 35737416605737) (lf 123709890928797) (lf 3408215)) (node (lf 972861642219094152) (lf 9224227824150620029082) (lf 9076843046387410583718) (lf 100066027552796)) (node (lf 88521223381137) (lf 1638599) (lf 2056371) (lf 123159530176596)) (node (lf 127005875314855) (lf 117112149942421) (lf 3408153) (lf 127005875314855))))) (node (node (node (node (lf 1335443) (lf 1035923583082487970) (lf 972894631594852500) (lf 3326235)) (node (lf 29138736029715) (lf 106114751783085) (lf 139103053652125) (lf 3277149)) (node (lf 32437539397651) (lf 106115557187741) (lf 57731273498665) (lf 125354795368476)) (node (lf 106113677861009) (lf 57729796874311) (lf 2023655) (lf 125359358771296))) (node (node (lf 40133852274697) (lf 792726454291169416) (lf 5973286937) (lf 3375413)) (node (lf 117108525670547) (lf 3959840787) (lf 12986944728738600452128) (lf 3457383)) (node (lf 121506840682651) (lf 9298023808194401632412) (lf 7449960491) (lf 98967589650476)) (node (lf 29140078338083) (lf 1925339) (lf 16846250171) (lf 29140078338083))) (node (node (lf 95118293082253) (lf 130303739125925) (lf 6241869907) (lf 3375425)) (node (lf 30238650343447) (lf 103915996881045) (lf 15504007331) (lf 3187075)) (node (lf 6375596059) (lf 175926222913568) (lf 130307900350637) (lf 138550545711156)) (node (lf 125906229436579) (lf 53331750395977) (lf 2072769) (lf 125906229436579))) (node (node (lf 10805715081) (lf 16040468655) (lf 53332555702301) (lf 3293515)) (node (lf 10330573015638421454856) (lf 1107989974220161174) (lf 1062975421309026468) (lf 85772107743256)) (node (lf 53330676293661) (lf 117111478853765) (lf 1007667) (lf 123158187999296)) (node (lf 56628003282983) (lf 1744981) (lf 3383707) (lf 56628003282983)))) (node (node (node (lf 10000343173) (lf 26940786663461) (lf 6376022039) (lf 3211559)) (node (lf 29139004497941) (lf 106114751766673) (lf 6510338139) (lf 3440993)) (node (lf 102814874558611) (lf 103916399599773) (lf 128108608659657) (lf 94569274638376)) (node (lf 2617548835) (lf 99135754527527676485877768) (lf 1908953) (lf 126459138850916))) (node (node (lf 92919001325701) (lf 1044931881915957384) (lf 53332287234073) (lf 3506485)) (node (lf 117108525703317) (lf 12148170899) (lf 15101304993) (lf 3211631)) (node (lf 121508719763613) (lf 106115691372719) (lf 16846282987) (lf 126455380754476)) (node (lf 29139809902597) (lf 6241787981) (lf 208915598884972) (lf 29139809902597))) (node (node (lf 148437157003280) (lf 6936768500368374268044) (lf 14698569883) (lf 3522881)) (node (lf 3691241495) (lf 846776247694688404) (lf 13134568226422340206660) (lf 3416479)) (node (lf 12819112095) (lf 12953559201) (lf 130307497500845) (lf 123157516910646)) (node (lf 99517145063557) (lf 123709085524113) (lf 3187075) (lf 99517145063557))) (node (node (lf 14027071633) (lf 12819226791) (lf 68725718491165) (lf 3375445)) (node (lf 119307280507029) (lf 1414197357163462682) (lf 61029808136231) (lf 109961363914776)) (node (lf 53330676293649) (lf 1026937276964864197) (lf 1666398938913718322) (lf 138551351017536)) (node (lf 10846928735012546469922) (lf 12544200349672429731860) (lf 3260687) (lf 10846928735012546469922)))) (node (node (node (lf 11074183301) (lf 10920940888539839889416) (lf 1540279456575832086) (lf 3375401)) (node (lf 46732801155093) (lf 1466419) (lf 778331) (lf 3375461)) (node (lf 981871590655615122) (lf 106115557138589) (lf 15638241481) (lf 105564391079976)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 8389615723) (lf 138553901154406))) (node (node (lf 110511187435657) (lf 102816082665643) (lf 119311307448473) (lf 3424567)) (node (lf 99516339626117) (lf 12550824099) (lf 7181475939) (lf 3482023)) (node (lf 8117414157133615939724) (lf 864796144299262110) (lf 68726792478821) (lf 102266661453876)) (node (lf 55528894341157) (lf 14832771277) (lf 16980484285) (lf 55528894341157))) (node (node (lf 11678236816) (lf 8707709976289488437388) (lf 68725987057755) (lf 3408201)) (node (lf 100615985504407) (lf 170427993702422) (lf 13134568226422339960868) (lf 3539325)) (node (lf 1318945) (lf 55530505183301) (lf 7449960495) (lf 138550679928886)) (node (lf 125906229502117) (lf 696403) (lf 3285391) (lf 125906229502117))) (node (node (lf 1543675923) (lf 1450033) (lf 139103053766869) (lf 3490133)) (node (lf 88520954912905) (lf 138001528610971) (lf 9076870068535266394310) (lf 92369446043676)) (node (lf 123705863954589) (lf 1026937276964839556) (lf 2023603) (lf 126457259802696)) (node (lf 100616656707747) (lf 121510599237843) (lf 3277079) (lf 100616656707747)))) (node (node (node (lf 1122313) (lf 128104447402149) (lf 5973385289) (lf 3522857)) (node (lf 86321931657363) (lf 3557187603) (lf 14967062686) (lf 3506533)) (node (lf 51129237069845) (lf 139100905971885) (lf 1049465172316979368) (lf 125355600674856)) (node (lf 8338730055520019054755) (lf 8560262142083443753096) (lf 1007707) (lf 8338730055520019054755))) (node (node (lf 900803498022609028) (lf 102816082649251) (lf 15101272217) (lf 3359035)) (node (lf 7822230218758660702340) (lf 169328347856916) (lf 15504023779) (lf 3506547)) (node (lf 2214846491) (lf 21475369008) (lf 68726792429613) (lf 123157382692916)) (node (lf 99517145063587) (lf 13758931085) (lf 25636585582) (lf 99517145063587))) (node (node (lf 5436219409) (lf 7449468971) (lf 53332555767885) (lf 3162443)) (node (lf 18143619768341) (lf 100617327796375) (lf 128108474179749) (lf 3441023)) (node (lf 35736342732825) (lf 55531042021381) (lf 16040935598) (lf 1523770)) (node (lf 8412526040113556504708) (lf 679955) (lf 3449251) (lf 8412526040113556504708))) (node (node (lf 10403111059) (lf 35737416605713) (lf 123709890863261) (lf 3424599)) (node (lf 972865490711134344) (lf 9224227824150619963546) (lf 9076870068535266164902) (lf 105563585773596)) (node (lf 106113677893785) (lf 15436677319) (lf 1859795) (lf 125358553464916)) (node (lf 100617059360931) (lf 119311307415701) (lf 3424537) (lf 100617059360931))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x205e40b82be87870f041e18252920719dc162487590ea16c2480c2b10b4e08f417d48ff83621e42440c49b092e1ffa1f4c3e907d9182e305804e8d63128c1c284128c1717a4363860a8bdf026c440457d8b2a16c217fc6b10bdd0be617f857d05f123f60d8872c91f70a6445048f9803e03f21f4c56907d2134a465c3d7119523de17382e501ae211a315c5950c550ede1dd83b7072d0cc6198832f00ad1c7e0db81ab0e3d23d614c87c4902b0a4440a48f387ae105a478c53f0f2123be00880f8912b00cc44a4881857e18ae31588810b6123b60de8239049d23ae11c819e91d30a6c161448d87ba123420948e78b2a170233fc04702fa04ea2e6c6c70b9a00022efc4a50913177c33f444d826a04c422683c3091103de033800f01ee00fa3e6c7cd07dd23962cd84690b6119a633483a091c70aac18482ce8c5303a431482be91c315d420148df890a101246ec3cb071d206e17482e704de206a44bc5a7112d236e20388d98b060b3a46bc2cd0b06101a2d9c5670ad616cc46ac60109a1234e220851d00760e6a25ec4bb097a1e92468c46107dd233e2b283ee919b0a6415e40c5818e03142ea42c183620a6416048b586b222d240bc56d07dd187640b861c919716cc43ac87507dd23260fb87fc918f032c16b482786f613ca34ec28f050e015a300c8270d3917fe36285fe8bcb179430045eb8bd6013a462c62901d11e7e05d82ca8bcf179c065879e9187192c31b88a09183012c12a45e18bc2187212bc55104ad22fe0fe82e4917b01f4165461b8d8a186a45dc1d1059122e610d83450f631ec430d46638cc60e8245bc15f068122d625a84ce916711042c848b1885605b4071411980fe0462457c4d30ad20fc2214c429115d1fae1ac87ea915f0d641fa48ad885a00ac07445118a22138a078c0f1044d22ae0fb82e491530da427346658d0e175e1d085d70cc9095e02582568233054408c48a781c60cf619e88a58f6217fa449c311047a09520c4c89303a60622451c2a905d1062611684e309ca0ef4009837082f705ec0c448a183d20b5244fc59b0b5e1edc19f42f386920bcc193489d8b2a124423085c1109e16c244dc4d10ac616ba3f3c5670fcd0c0e2c2830307c2054408b4899812e0b1233dc6db0cf5225e158832905f922560e9822c8a1f12fc1b2850f09c9224e0e9836d09c9224606b8056911f19dc44246d98db21b6c313488d8f661b2a445c52f0b09197e05984068b9f173c32f83a091130a6c15e48878d921742442c5950b5d220e14d82c30cee16ba440c6c50da109b6295855f04e609b417d487f87ae105243ec097085a0afc2b683f090f7168417648798ace17023d6c5630ace134c3d682bc90ef09c4133822e90eb1b44339c6c50ce512c60a684b090e7159c2d8487190ce015c437c10d066a0bf2433c23710cd21b61b284e090d7130c27148698cc20e82433c33305f5219621a859090c70aa416548618bce18fc177485f84720c02196c32b0659217624885c0907f0bf4180814f107d216e142805690b3191c42bc5a110ab12442f386d90b81214e0fd833305c521462bf8404909f1f8c365484d845e0654118484b86520b9a424c51d1081211e0fd8056908710e442148458f9a0fc2421c0af01f921062c48590907f09ac02b483d897e138241dc31f03860b3a41cc54d09c520de1a3883590160b12419c1fd045920c62ca853f0b5d20be2cd85b0905b1644415c587070120a62b984e2896312c40c548278d6e1b4a412c36509c908ae0de828503ea08aa411c1f705660ba2410c7ad09a50cb619680568ceb1a7435b8674903307ec40c832f103f15dc175481d84ca206e0a7805690330cbc17148178bc218b240ac28900ad1a663678698902706fc1644811855a0b221bbc39d07360ed41bb45df8bbe1a3a3f5c3d707e1180e36486028ce31fac338480f855e0284165480d8e620a2c3b6480b85ea1922404c73b03a21dd234dc6c50d35201e2e38746900b146c0e8822c89db13b42df46138d62184a3f3c7e7067d200e3e7834290031f8c345463381c618cc36d85fa8fff013c1d085eb0d9219823fec2e505d2055406c47fb8aee0b323fbc7f70c651fe62bf83f909c91fde2f3864706811fd623e84048fe71934348c6930d211fc62c784df080d1fbe21c85908fdb1294366c6cd0fd71b3c34647e9855e02a416547e78b7e1f3e3e786d88d4b1b14352463d8bca18f23f2c46302ce12923f1c6db0db11f8605e82d08fbf0aa417347dd892212923edc6df0c6f1b1431b47d9855207f417284fd09fe1f5e26282730abd1f5620a87d38dbe1f46362867e8f9f1b6c32346318bca18c2314c6290d9e17f23e6c5e30c5d1f2e05183e308091f2623685b08313062402b46b98d7215ba2f9c0bb059d177602785dd0be51f1e02380568f8b06ac15e47c3810a0b2a3e0c1b1057919de3d186d08bc7178c33b47bf85360afa3dec3d707dd1eee3db83408f7316c43dbc6490f6b1b3c36646a38db61a8a3d9c6db0c651ec6362864a8bab000402785d10d9217aa2e9c0010baa174a3d7c4d10f5b18b43d5c6b70d391ea614c82be8c9f179432747a78d9e19c23d2c0010742174c36186628f47177c31547a182220c023cfc63305ad0bd63678628830b0c3c17a825282ef06140bb80568927033c24984150ada0b5a3cec459091a12923cdc3650805) (ReplayFast.packedGroup 6 0x167c3ff49f78b3e21724fac0ad059527ce262858486cf0d9c32f49f181961094463856d082913460d884d093df10944c586470cf61f8c4f6c4150aca21724a0c45508be25024f5c01b06e127a640582be93cf0a643e046a98f4e0fba352c16d068916f627886a90d4a1a0c36f84130aca16f24f2c46313c70f5c1f7841313c31e9c33e46758cea0fb24efc6b90c4d277615688c887ff138c274857307fe16424edc2a90b720b2a4ecc5b905a1275e0e281d9001108663d8821891af0b3446b82af055a275a355c37b0d55275e1b6800893ab05741a049d38a3a16424e8c1570201273e13489ce920f0adc48342fd8572043c17e49cf833a09024e6c1c905560c2416449cb85ea1e9c43e484b8562212a4d3c46302c210ac3ee846301221a343d389a6939311f405784048c73199c31c49c78d7a0eec25849c58042023407449a186620b941738203112114e629c89a093870f741ef87a48933105c20c83df0ba612624e0c2b3137f0ad400444998cc612642ec49ad85460a942e846ab8a121aac2b58569114226b420946ab83d213cc35586a90c7a1a0c450856d082526f61b284e5137715fc20349a585520c744d249b992aa14fc369c7ab0da616ba4dbc1d7063a251233bc677105d255629f8954936b0c5c16549b38b0e13f427b820584e208124d8c2ef00f6181e17682ef0a4604243038668915b02440af88ac87b30f6422d89a30b6126be28b843b108126b6341863a93570c7405282ce93530aa416649a788421ef24d2c945117b0b2c0ea81c31179268e368867307d90f6e1ed83f0934312dc4aa499f82820524252413f827e0d02153c2a707b617b24cec26104ba084a4cdc59b0f9104fe09f82ee9333097433041f383e6085a063c2a1018e0b5a4cbc56909e526362c584c7040213e2356c98d05d9150e2a183a10d5926562ab85be93270a040b4834693231c2c18e87308ccb1c1418e872a88e319942384145828a0bba062c2d5018a0b5a4c7c1690bb1263615385d2931705b41a049898aa20ea24c3c5510a920ea24c2c6c50cc5260e0b38340930302944bfc0b7001125f622a84a492f70ebc1d683f492f315343c8497782b60d024bac27b067d25ce2a685ba92e3025c3df496f828617024b6c5a112d712542e049698aa613e22f8c5f10dbd259e05b81d505a122c60658491116125960b6896392461f3e3e7834092c300ac4a94937887624da4afc2cb032a005c45ec0a500110d2615482e505d21ff41a488bc8b7b12442de429580aa014414a495d90160af24adc80b067d25664ac87be91fb06ac47e461d8c3a086a4acc80b068120de0d5883689a312d428384d092af0f342e7866a92ab06b426849538552086c10c81a103c20b341748085018603924a8c2e505d205544a7c07d01b125360b6815f0e0922c61eb842b1162105433d85fa92970654103494984de081a4a3c4bf0a1a138a4a2c2a90591250e27b84fd04e2157a4a0c08b013a1e9249fc48b127b16f43e9841292770d6426945db8bb624e622a845f0cd124260b781a3035e242249bc5130b2124ce0f488af896a13ca310c50b06b222ba302c09712650bc602782ff0c42181411a810905e124d6012816b01d124ce06587d892630a842d088c70c6e1b7c42e492f923e24b632482f50f8924ae04b82be8d67013c359855a92530ab4493c1c30591249615780a50595248e2d0885c92431cc448fc27d067d247615088c692372154323491988c6059c3ee40c583ca078c06249178f3224562e3876c9227143425f891189ca138c1de837091270a840f282d49107054403f80da8ae30c3c023824e896315ec2024305856208e40de81f7033e15cc17482e501ae0ccc02b8035051a089a069c0a301aa034c07c84b1006a015a143c329060a220c1a882870d3a035c2b8488385160d422b8c2b105c60b9c2b8858b05f608e41034871847224141d44869879e01ca3ecc2990d760afc367c2f50c6911462d484508d9313042c246c785720adc00446c5853a0a7c2e946c38d860f0c12983bf08111b0e1e083bd081118362d4860d05f90a3e086833505f1044e1828287051e1b02069c2b907c6034c08980828d830cb402b810d05f11afe15b83008d7b15ec20346bb85320b5a35bc29905a913ee27d857309fd183608a80088b9b124447341bb8b9a174c30686630a7a06ea353c58b0fb11a4e18788708d13166c441464584e6224a2edc6450bb5188e32286228c0f191430345f98c8a17e21d0c6890741013e344804e80031a2400046118d861842328c6c910d1174636485d08bd31b1c2f4414b8ca2052a30fc6510c3d17c636285f08bdb1b3c2f646418d9e1902341c6930d05196e349865a8ccf1adc35346598d6e19622b7c6bf0add1826360856e8be31af42b745ed8d7615ba1d0c6670741052e304814a809f17c402745e98bd2013a2ecc5ed009d00062ec80008bb7176c00048938a56157a358c4230d6121c6158887090cf152444948538562219a258c2b110a501be03784b090770ab441d490f85420b5a402c03b10091f7e2c487de85ff0bfc02748878002221c2fa45ef88da17ba486c29f053a06bc2e945d18ba2000236dc2ef0c871944321463f8db618fa40ec06d1039242e14680568d731b6c35c490981161752483c23905f524162d382fa8d5f0d4c1f646618742156c33086c90d5d)) (q (ReplayFast.packedGroup 6 0x26aa4bcc433139121a653a878a8d3f25e439845e3808e21a20cec19d040d105e20f837b07ae12d4282835909a61a5c34f867b0cb6178c20b838d07e2030c00f808501f92a862b98910953f0ddc54ec0b1039e0b3254dc5730a2e209254cc23d060101be01d8101073a01bc07e47f78fee1ada373c59b0dcd18e60f48638952f014401a80db01fd29ce1ad81b909a527262ba89c88c1b11843e64115822a0ae40038003074e1834539830093d70ca415882e4912b146c44a422d897e13dc4a183a50a5627aa0efc1df007e08b254ac2b103f60ccc172420b800a003c50d80190462139413184bf041522be28288ae8523001c148493b8a0a12d449d4a93879612a2548c30f021e04e2413c505096a209a51dca1714752a3e1ab835b0f492a36248885d0aca104a505ca0b08252a2e174815505c915be20b86830add2a261f2858494f31a0c34f48c987c629842c182cc9157101c20283bb06e5225e15780a505991b0628284b506b219cc34d842909a602140d082cc860f08a4008822e85230acc4644241856622aa06cc1fd05d101fe03f80d882a30ac4194830705ce0b940fd81f714f20a2c14880570d82054444b8240950f064c0f74a858ab216fa53fc3b907a51aa60b384630d5102de49280b70012204e1568812816f02dc53f4a8386160b2a540c09108da21d2401c30d0ebe200c4914a7f839e0b4253ec5a112460a842f84a7b8aa613ea485c90b0db929e61838a5906a109d61a8827514b129de29e866894eb17243b64a7384d60902538c595092224da4b5c96b0bd51aa635484a494df21341054a6d8b422002535c49114d3118c4004a2d863a0b4249bc46902c21fb2485c7b51061096628e803b046106460b782ed032209642ea487782da28b206cc15101b120ce057843708151b9e15088a1111a16c21c9c4fd143e13ea0efc22900d208b203ec1fd0a2a164420d807d03be242c41982e505c6160414b82b3056213f4004875f06f20df41c98441144a24dc116822f10ee03640d081cb00a20a4c2e38a690dce1c1438186fb0e1a124404b846113c529a63c5874514d20b0c31787a30bc61b44472878508c61ef2534c09b011e1bc2419c5150b22242c0fe8273143e13f41be8393088208b411788330ff9242e0fe851509fe13e41be858108821ff20efc07d0a2a16440fe8003000e0ad417482e502aa29a427f84f9072612fc116822f03be09944854a6983fa0202533c49114cb059c531c59513df11a43f6488b892227ba040c2b505ca09cc1748081143e222c2af483385660ac41a580091432072c028829280fb01f40fe82a905d214542c887fd01ea20cc530c1cf069306fc004407d83fa0aa417282e902aa14542c880d5069201f4117839309fe298450c439387260df2530c51503fa0aa417480d506920b9403e822f02aa0ccc02b803906fa1a9a03ec2a903fa0b94174815504ca01f416585150d4e0cdc1be830d126e172a51ec671094524f600d8008903f161c28a859085c7207c17145bd86f6108c24885bd0ac615a449e4a2d805610bc074481184d609bc0cf45f3838e2042175c31d0be50a2614882890662015c06b82ea88df2354418445d88ba28f2044c2c5057a022404c8567053a21cc2e985af08ba11bc51649a18b16268252fc0d701fd0536080814d01f920862028403010a0d4c41082c494bb022415f4a5b857a15ac2694a59830605d402b4997932e104a427c567118d165e42785be8a77165c29d85ae8fb30a642ca80cb118e1f6431a8637011e1ed436f88850b62239c2df8445076614842384a578936239a52ac1e503c61752518c2bf146216c231cc50905b3032c213837b14aa105c2b6856905b218e42794a558d0a1a0431e866705b215ac2794a0b8fa2282a529c16d0856118425245e58b0e24da073c16d10ba039c2f286e49003170440084a494a316fc3ed82da949f032c1bd88f2949b02ec3fa48d9863a02ec46c87f4949702140704a4983d2165414c86b7147218d436b86e505ea16bc2d885bf11ce279c3e283b30aaa11142a14a398532193c318863d14720cfa523c0af081528d62cc848d146a16c2522c5190b21290e0bf8a41815e03ea51fc575080d28f62cc85b0947716c42d783b308ae198a51cc2d5041e0af251bc5870a1a164251ac7b50cf9122624484a2946706844d448c5811e057c46282c4946302142298404945f0b1415e809381261b1240bc5eb0bb217443628087057d1f3604b87cd0dae1b443188673102d1f3604b88730b6224ac2b287cc945b14dc3314a2b8d361b4444246d38362135c3d686d2908b211416249b5855226d2514c64b0681288e5118646944f05b45104a258a3a21923eec16d0fb92436162890d057d1fb63f685b094471f8c4734a218c9e0d0250fc4c50abd28761a088a501cd286e0078017045913fe28a84fe943309cc19b4a178a6e2212354c6a90d19285603b80d08d631a4435883ec8d9b16b436684a2891312242094a13816a075c46b4a118942172a507c4530b61283628985870b21282e36f88e69413145c21d8590940f11a42be4a058f762212501c4b513710dc61b8854b077616ec2bc84e2940318cc35d49e993d2262a4f6c63b0c6e1a0c36f89ec8fe71fcc25449ff85d2030c3ea85c293d7251c4f584e08ce319c41f649f98b3a27e24fec3d7082527ee06180fe93f3) (ReplayFast.packedGroup 6 0x157a126c30f0472063412981130b4a095415b82fb04ca0c040a9819b0086001436380070672162454441f9910e28520e2c5950f720cfa0c6c0050d8e0c3c025824d10e104b60fc88ea825323b4091c28d10b501a639188ff0e89010e2e48043056e0bac4bc8239061e10d4094857b05f615fc1268a25038a0654180815300d2094c1cc818d069a049c091840b06a60014363812b155214d40d085cb0302187409687228733144c32284f8831b010c2e48a250e46010c21a80050d8e0adc1758979025215ec11c830f05f60c040a9824d02561724512806904a606341cc86c3093e1ba41ea85e306521e642ca878b0e8a1e443ca8755045612d414c85f08dd311f425946c380d61b0a2f1ca230f320e7e3a283fb0ed90e661878043086a04a415b82390af60bec126818d0602054c03482530a6a07140ca85c90afe289400286c702560bac4bc839907720ea4295839f0a021b0c2f18a230dd11d463f185cc8dd31c8c3cc878b0b2a217437286dd0c621a643da85ad08a604ec04286e90e8a13443c846e98f1e1d0c16087528d870f9c53f8693094211f44198a750e8a1ba41fd87988b271d141fdc795077729243aa439f872213e41c04069886a2074132805700d201c40c68399873e0e642898380838b0c3c2e48043086a04a42bf82b7047215ec17d824d0602054c1278811103a015c034807110ca144c1c08399031b0ff41fd813a808708e418782b7008610c41dd857f0af60bec180824d02a606340de88ed051a204402b418d861e00143638239056e010c21883bb0af60bec126812b0afe11f42e48593031904ae0e2812b04a9164e15b823905f60c040a9849f0b26207413284b300e2015a2c9c239056e094c12781950ae1063621884dc8087172415b8239000a1b1c1878043015e10e41dd857f0af60bec180824d02a606341e88253049e04ac0ca85928b6716d436b8631057a0a642d987508b2710e42b884dd8a3e16421e8c153103a099402b8069020106361268239061e23b418287c680870c3c00286c7008621c4483823905f215ec08683d10b261db40c684dc8a9f07142a788a889bb1e2c48d833e831b0adc175897900860c3c483823905f215ec00286c710e204341e8876d0096164c13b86c311da094c1278085025606843c587990de61d143c8818d139217f21e8c69d0d86048c1a8422b8b9a1e62021c0430472044c4bc85ca831b1c8c37988770ef104ae2a3812a808709342e482b704720014363830f04560f440218253049e13740ca819b0a3e2a8c1d48483077a06341dc805300a201cc52c85710b920adc2bd84090672253c174418d865a15c417b8137029e06322b8c26d0ae12a8e295857186fa1402126c239000a1b1c18782b70096011c1d4832d09921afc2d381530d260ce44088273049a14ca1e8c239000a1b1c18782b7037a23b42b8804b0752132435f8811154508ae11c80050d8e0c3c1e881bd11da15c4025803f075208ac35f8aa382a6015a511c3290b9526ae2488a2287a30f444bcc0050d8e0c3c2d28485130e16ea30ec239061e0adc003828f0ffa0ccc0ca857100ad0f4600280430472172c187834d065a011c039825307720f422e4c5750b1a04a2175c1c305d504ae2a783a8825308e400286c7061e0adc1dd8aa3075221c426486bf0b4e054c2c285890c3a1f1c09489c704a606840e1854911da04a4129853502560d4c2c3858907ce2aa455384a112f2172409687110dd31c9438987d90dd104b64d5812d1456135a553caa904a614d45538453080a021439189ab0b2a1e4426b86970d421f8c3188aab0582217439f4aab90ba1d3a096c7410ea21e3c5248768825304b409484048f8f09943e34aa784a614d45538aa98e461e442838794954f1c8c4d585950b5a1b2c36887b30d36135c3a0875111f61e3a4d5c7470f261d5c3cb84d7053226ac45049c784720c3c15b8811049e1f1e08983388257100c09584068c3b0d944e343bb84720014363830f056e18741dd81c5098620444e383690752151c35f825502a61f1a4e3c4c3038a100c27384830a8e0ea21ddc61d04720014363830f11560eec20184830256230635f83a8877708e418782b7000a0dcc1de83bb077e2304129819b103a0994089813705ee054c2c285890671187611c80050d8e0c3c4838871138e120c0258085015e02ec20183bd06d2230412981a1037a09dc391861d154b1e4428587788c3b1bcc3a28779005618741624aa386c6120c2014a8388820df2527c33f1016279a46ec02911b921ce17a87b510e60afa42fc0990d891b1e18781110b521b1c42f479b886a1e6a195c32b05f128ee2488800920b06d436246bf8b4e1afa296c52d1209288e511898a93bb18c451749c985ea1ed416282bd012628ea43ac46d07ae107c43a42f38b120b1c05880ad01420aa4179830900120804263826b95160b940cf826b066d0bce0048201098e0b94179819e8c1702b454141a3835e068c2e941718c1605c24ddc879114123ae15b84c7037a23aa4d5c63d0d4125a60f0896888a3044422844e18afe1382436c86d06ca10dc4dd422d8b0e08b203ec58b00f90e4e2ca85b110aa1b2a1bac58b072502062c5808086e30dc41ba4895800e2772438c2b710e1062644a81888b33107c52743d98b320f6208ac5a9022922d628288b489ff161c27f42af855e))) (q (q (ReplayFast.packedGroup 6 0x2a941ac81b114b61eb442e470793e61c1a4fac71b0dee27ce24889f28a4710e4541844108360374507876d0e8a1e2c53d8595151222744fa8729061e1d7c14d89230dca1b7431886430f6a0af4291887a9513227438d4a7b85a61c8c53d8313061e28ac3994a0f941e1e2a53fc5bf133b19844ba87b11339296e37286dd0c621a6452d480b90162222507c745141e1db2358c3d70dba1b8c3d386830d61283e391843908360b4c06e8a0f14f71d7c50ac29b0b42124449186e50dc6193c31886430d0625d41a0813f02de1e0c17f887f0bee28543df48fd81e623f2507c439141e28ac3cc8731148f1694158858b017e1a4c511804702fa19fc098847b090e043c1f285a38b460ea2515c4910f8b1f1448f4a0f88722a0c2208595113a27d439480bf1446283c3a886469447027c47f4a0f817e10e42d5858b089a002402485950b9a0d0436e81570f6a283c09d444d85620354087808311fa11324fac77113d61dfc116c50d0459216642c89828f8b191c32487e305ea21e43e249f387ae25e2228c3e108a127b608781308a4720bc44281b10a46115c232854293d706ac28589ca878309f41e049cb937214fc2b582f6906f09f441b49c7835622244dac80b123d26c609d801d090e0dba47ec17d103505160a289b0839f0b340e788aa8b47168c4f944c7898e23f244dc0071135263605480bd001125e604d86a880f301e40c846af88a61aba32fc36d0cbd25760fe8288925b07f4144822e91ab23542d74927830e05e402b491b8202101c00988aa9073073441c4907890a291a47fc0ab001123f610084fc91db074c022801c8317014c0c546c98d920da2460c41d08461dc201bc037118106460ae819091d700dc02b48c182fa04021bfc5150a3a0dfa3ebc4fd09f616043eb82e491531ed42be437983c20de453d481782b6205a183c1fd060e27021b4c36907510dae241836a85ef0bdc15e489b84021ff2447c4530815221e29185428fe705b43f983408e3f1c7c47e870e89c715fc29a84e28f370d94270879a8f5f1ebc15e436b81720dac205487786a6102a438ca17035206ea42fc53d08e1216e007840a9067100c00c8404902301ac038822e8c5718ac15e47f18a262192032c06502751f9e28987788d3f1a7c3cc47c7890a1c2a1d7c4a5075e12a23dcc5a50b751ede15882e88ea714542c387ee8d8f12444f645f1864217c2264c1cf09911b0e1bd84128d7f272c36e4139809204e230ec85f058917c605688628bc702d421c87ef11ae1fc42d9c1c703b613e61f18008899302c416843eb8a26252a1e1c32113e90f063f3892d067d0ee624b841287570aac305434d861a0b2a14ac1d711c50a3e0f482da851b0a8416a4275817626d2139c2810685095644287510d95082619f87b7110907161398560831b21941be412b95162a5402b412988760df2093c33f0f6e20c205fc073025a1d1418782b7124d01ce187818d047201cc1478129024e0eac1d2824d00860014363812b0aba02fc0e281c3128907161878069041214d412982770eda1e443c18745038a14dc22d8663067e192417a82bd058a027436242098e461e443ca83910e8902fe194825480e7049c1d28043061e00143638239031a04ac0038209022623b4129824f078614d41dc81a10386157412a832d030601cc09d8085017e00dc3aa872315521e443a282c10c4e18b43d987ab11f6135c3c083590eed095611c830f031a044c127819504e90826093830f047206341048295069a20741e081bd02520954086828c87830824391439f90161ea21a6c8ed0e450a56104830f0472063417c810d02521c8a104c24d04720c3c15b820d069a082414a89070af2067c0e1839e869b08341268043061e00143638239031a04ac129824f0a6a06840e18aa90f220d343a242958472083414a87c6849318e43bc420984c60822093c30f000a1b1c11c818d075221c426485a70492094c29982650ac2092411c830f000a1b1c1d486bf021a049c27c4249800a1b1c1d4830f031a08e435f810d02521c8c126812b0f2214d41248745025a1e541c8ca2b09a10926187818d0472001436383a90d7e043443884c9038626944e3412d861e00143638239031a04ac3c8824d024e04b412485350eaa223c4f3434d8b661b4c17b89e7058a0fac3a642f78c5a1e8c3d586d1113509262c3818d04720c3c12a8195078104b60968722824f0c3c11c8127056e131c100819f04920014363818d0256162c096872307821e42136c27305c9049e1368127056e08e42638201033e070c2c5830f051e010c0c680050d8e001c1f285850bc60ccc17b8057027205f405f412784720014363830f0786049c460426d861e00143638239031a094c13683c3075214ac26382010b160d32136c30f000a08e415b84c70402067c0e1818d04a6162c1478043000e04dc09d80bf0bc60ccc17b805704da263428082e901da0df41c880728bc7162c10082e4842b098412e82148b931b742df43c1861e08e40c6825302260f0411c81a10336070c12982770e8a1db41a68553067e1f9c4ae434d869a26321e0c239031a0c3c129811304ee070c1e044f9847206341878253000a1b1c3e3887087831d143b68a4f0ea9093600286c7049a261c3cc43998b1227aa1a6c5010a260df2175c43f09650a361e08136849b09343cc426784ce) (ReplayFast.packedGroup 6 0x1a1432783d701ea1104170885d0b8616742cf85590b1e08bc13b822b0ef20c4c1bd80650686114c0ae8489078e1ffa001c4390882131420d80030ed61d8c3b2849106f618743e886df11ce245a031c09b13c9000e21c8079098a106c031800300da000c21c84410836130403ac73b0e7a1bec24885de8007162415a82e705d207ec03a80030872110420d82d301ba200c08f805701f204f419a810b043a088c3af80830b4215fc1ea8911020a1d0c3c08777053629ec248892301a21b9436e86b10bf2190c2f689390a520bb2082c75f0882041414d8744820b168420d849112461b7437185ed0d0612d4209837b0ee9018e03c8589104610e4262841b04ca0024017806300db1d0c3c089f30e11018e13280790b12208c16980f900c6062c17182e703f6160414b80090ebe168421c84410836037427a806d05ba12d449186dd0bda0f5c39e8771020a1c0a036c519046201b42e588390525062e0a7818b066d018e03c80f904ca162441184c505620b9c40d881d00c6002421c8441083613d400e82310a320dbc1d183a507ca132c2c285a50ce21e0a27ac4390882106c0d081d305ba119c39d873d0df614141eb84630cb5119e553878285bb1d04383877e84cb01e42c48823108e01e42c4880301f223f40b982dd0b1e09920b8c341067e017413c8170823f200c08f44598ba2183c0f7414b8fc6052a1d0c09f001106d648585cc829719ec20985650b81047e0b9805682070dec24884190fa21b7c081410582ce12441bd85a112460a6c40086e50dc61b8423384590c9e190c34186910cce0d0c177841908260594082807b0ad203442fa85f70ca20bfc2aa825b09e9040e0b3849106f61064342867b0d161e740b284a5075e18c432785c110f2170c1a1859d0ab20e843ff86630c4a052c0818283023e0b0c0d381b50ba51f3e0b387cf06f62a340b38a210d09211e0178008900700d40be80f88fdb1b7425a85ec85bb211c171426585620b7419b8265045d1c8619380d50da901e603c876c8ceb076c0e3800880f301e43c5465b896a0d6433a84d280f301e4262841b0cb61c842c4844108721c6438d849107ae0dec20987d10dbe248c3af85c91211196e03c84c508361624220843911461fb43b88781092214242de837b0aaa156440187850b2a196c4f787028cb70aa430589a50ebe196c39448038be20c7c381872902ce09f440148a38882106c4518491129222743cb877b0e1a177e1bd816708c6177c30e49498552182c3af8923113a1b8c3cb877b0d060dec30e48a38882162420d85f10b921d7c2d0849112461b8c341861d1512059c534465b924609f437286dd0dc6193c3da865b0d060d0c46e848d02ba1ffc232857c8fdb0aa416582c9014202c40778009032a228a2e4c2a9061a0b2c16480ef114606544a040798eda01e43c544bb897615542f685c8840f277c44440798e8a131410380788dab0ac43db894905cd113613e81ab1556247a03cc5230882106c2c484390e361e043c2877109220dec2848a650b7a1c0c2aa855914561ca436a8453089a1d7c49186e50c9e18c43218078889b0ac447e844c8dab1654248857d0fda28d436a815d02de1a443ff83c709452aae323864b0cf6186c4798213018607843db42078e46081c260c4c108362a9e248867f87ae25e438542078982131420d82d301ba081c3af83e71429081e189867f1456081a33fca2b0cfd1a4e15882fb05ca09a6134819c8cff0c4c34944c188721e0a103c3e705621694437841b0e5e1624220807310a612441eb8777040e015c17480c301aa03bc43f867f0cfa114c23d84870f4e0f941d483ed0b0a0d64260878e93ff08f429946938b4a162439883d709220ac420d807310a61a4c103805905d227fc06180ef0ab221fc33f867d0cf61f4422987a70d161b7c25184a507da21741d6815d13f12a8e19f8341050205c2226c30f08992a4e2d0829b068225d409f817100ba0cfa544c70906f61c0252dc33305c609a417d4957868a0ebc254828112ad27be0b389ee93fb09f41a349ed867e0d0413e81670df125061868863014202c4004490995121c923dec46301361ef2032c2b10f6e23f409580ef00c905960b28a9291df05640b185d888ef068c23b47ad862225ca30ec49113f9168e14f80d088ef187415e43f788ee12041fb85a28ec3248c3b0444d817e288c226813b0eb7012400440798eb60a6c2d0834111121efc177833f035e01e2214c3590d321e9c0d884288c4324243df419183220cfa214c4d307d2188425b84b912810fa61ac86990f4e0fa4214406182ba1292016c33500ae00b403089ed001113163d688ef09892116056860b059a0cdc00888448ce312441eb889d0e1a1dec3c9816708c60d6433884a491df1e2c21c878308822a0c21c822d0836296c29182a905960c343af88ef018629ee24889230fa621fa477c2a905960c3418f89a90b16228c3ef820304020cdc0ee814f11dd296e2c580a1016203bc45182010011180630084d6908b014402047d7913a1dea291c89d0f3113163d6852284cf13f427d84c504cd1eb60fe858b150614543eb45238e8a148c3b684391506110420d87ad0e3a1dcc3be870507ae026c422822d0f0d283e2ca8874908b06c41ac88448f5b10e45418441045a1e0c220841b0f5a27cc38047ad8836110421c89f50e0e)) (q (ReplayFast.packedGroup 6 0x2b4190892505960b442c082970aee0aac156875f12461b94327863d123e22841a6846783aa00221a6c72f0b1e081216bc7830e8a106c1a687790922106c35587950f22163c16b434d845a1de424886ab0f290ce6155834c829f053c19c416f82de17744fc893909460eb41f6420589fa13dc0ca820487e31e1451c86e50b990fa6189875e87cb124423086b10b990b5e28584290c6a1b7435b83e50b8506fe0df8732800b12fc4d984fd000a0654489405f80ba017a16ac2d505ae033452a43e58aa6078427d4337809226c20dfc50b06b209f40d6833f0c8e19243f1869907d214e4269845f08aa158c53f419d8f661f8c4dd40ed9156006c2034065846e0672016c59b032d000e001802d00ca019c2c489d3148a207c3b685cb0f2217c43c5870b0f2a1e0c24882a908c601e434786c10ef1019e154806701da040a033c03b005e02d416681bf03a2019a16ec0d50447206c07d41f9810a1faa081c0b5059a2a741a440ed8142035407e406580ca1db203bc37b0a0a03741eb841f06b2105c1c681a90372195432b867b0f4e23cc20983f1029201dc0fc4065800600b440f878b0e8a00b42c48003148a040c0178035007601943f78223044a0b7406a80d701da015c4558a950afe160c135800885bb208c4df82e880cb00b4081803b00ca0b72081c065005a16240018103066e28941a1c4230ef10cde2c48a4507020d0c460410380ca00b42c48003066e28941f280c30f2a083438581030ef10f9607e88230147028c059800886871474469806f00320dda19bc46700cb00b40018065005e00d401d834311820cda1a1c03b006a00bc2c48a450fde02bc22788ab0446089406a857f0b060024095826a866f000c0168589066e030c06b848900ad0cde2c48823074203ec4df881a80cb000c0168589148a019419b8a25015e053408087910b9605f41ca805707aa2a543af84230b420a6c49187ed0eed0cde2c489d311810196001802d0b120194057844f029a040406185cb02fa0e5402b83d5152a1d7c24887d512450196001802d0b12274c001802d0b120cdc06b80c3148a123c02b817d02021e54248808514460d0c0fb80650d0a1f4439886310dbe1e440db83e4891f1624244ca950ebe12444918a7b0dc61e04341834390fe0d0a19bc3370b1203f441188fe88ef1f4c2e6444f815e03f407d8803005e270440d43e590f20b0a1dec3650a360e6a1cac0af11bd0d0e20c837b0ee10cde06a809f01f90b8644486270f4618fc3258a92840f09f4093419b88da04f436b857c832f0a6c103402d805a1e2a0c5c5670ac61eba016c02d0b9503be0ea81c300cf13e4455402d800600b42d580ef00ce245a077c5f10b120aa442080b513b60d34166840b080a006c1f18009032a2a2c17283370316014c08083950081019e01685f100ce1d7c2d0849110ba1b8c348870b0f0601e620e87e480cf0aa42c48941061a169400389450336065a016c5cb122a172c3918745000600b403c8a3707ca00b40018079146e12441a183130b120ac42d287ef0a2602bc242890710de101442887b900ce0f841de857105c214b41d440798e8a16243f780790a2e03bc1f2c75f12461b943188069111103be2c487ef00f2145c0778491068701a43858167066b0d0432386490fc60bd443c82bc81df0ac42d280af062621bc01b86930666015a03cc5ab0b121fbc28f84cd00f21d7c49186e50c9e247c4c187310d3e1c2c068c0af01dd01e603c87790f2a034438540798b4a0c4c242890709b616ea016c5cb0e46000c01685890b22144c16980dd118201e43af8a150e8901e63a285890b22144c03c82dd8f061244460867e80f30c4c5238a2b0e6100b603c802d0e8a1e0c20e8aa680f31d7c3a280790f0500b63a2802d010a02ac04f808304ca1cc2016c58905621694189886f0d260ccc02b817d0b22140c016810112421cc400f864b04fa06ac30d821a84cb02fc004402d86460ac42d280bf10de214c349805702fa00b40804241838600220cbc1970b0a0c0422783e4845f04f436b422b92461cda09ec6310c9e042c091c477053e2972085c97511de0d02082c4b50a0e2552079c30d0591019e15880fd01f6296c033805681df121419184b10b75034621187ce80bf017c2544083835626d4162407992461b943278631068225d44ea8621111101d6247897c80db202c1a04065837a048c11340038f1601e426280030eda124421c84410b12106c03a89a900da07240e8878100ca19c438485c902ce118c536875e80eb162405080b101de208c004406d8872110420d89a9039207440328783055211042c4841b0ce217243af879112461b7c385877908c61b02032c2a90be2182c4a4875f0e521dfc3c280459216248a001c4390882162403c84c50836000c0778823008a1ce43b587630eca1244511837b00c61bfa022c439083601143a1878107ae12444bc8a230e11011621c84410836288c233807480071db4001843900f2131420d804500da030c21c8441041a106c03a8aa70ee2040c3814045898a1e54001843900f21e0c24880f501e6035c06a80c30882162420d887f0cfa1a043e887a70cce1b7c491875f05622a5402b806504820b940f0889d0ef20f5c41380090f321e44189804511da1abc09d406581ae162420d80c3092221fc3e886df12461d7c54a805700b2) (ReplayFast.packedGroup 6 0x291420280ed13b1026605a810307c6014616681d1039d002e00e8005000610e43a9807100f21d5414c800b0e16059c4c187f70c8e192432687b30fc60bd434886bb09222174066859d0b3e0cd43d4818f01320d0c1d787a4801710e40578395120e121404d83e31106036c0288173029a04d4099802f0015026e21c80af072a210c07d857f0b0615d41f1802f02ae047c3f78009068207d4112819f0c8e08cc11f863f10f61d7a03cc439006f00ec28e88d3073a0d8c01b401d8b9600743c1407186fe20b201bc3d300a601c45378810803b1db420e8273003a059c04d80790e89007600e8273006e1c2c1908744806f00dc1f48aa6813b0c8438540378532027200ec41d000a069c139801d02ce026c3a2401d84e60014001801d0e8a09cc14c8aa701fa001440f838104e6000c058803b0a3a234c1ce83b5006e0f4a058c0b106fa033a058c5ab0e62093409880b1001100763a28299003a03f63af809d82a6248c06686e50c9e18c432187bf013a064200eca830882033c00e870a819f054c06780cd039603f40a980cf09220f5c3d9867b0fc61adc30e885d0b8607842ce859f0aa6098427784ff037e1ddc3c7835902ca28f20e5c153019e033411680fd09221ecc33d87e30d6e18742e184ef0f2900760a980c3088216ac398824d0262072c00e8008839714642a681cd03b20dc4274401d81560072030c49500c106462d08341032222220d3c813101e1324004417d8b4228ea00ec1cb005e012400e817d066d061604583da82fb047c1b7828504ad03f631386470f52233419f809d034e09fc13c85d480f3124403c403782fa00dc04f8a96816300bc055814d01b603f2050c2ab06120b2c16480a101620902002c78b000a172a0a7c6e30dc21a0c33380d1884614241bd8996800b001448a404380860c3c05785830af60f841f1804d00120dac02483a9047a0c041e88185049e14d400d888f0b59001600285ca809b010c18785830af60f841f1800905f60dac11e83a8800b0014391400b86460efc0264005801600140a782830ebe034411588590df602d418f883b05a21fa4233422b9246216437283f10df103461ca858307c20f0c11586e50c9e247c393898701a10a0e3a280b50671053e0058005000609cc141875f1472053a141c28305721c2c0b389830fee28e4323864903ca07a434a86e50f660bd435d87a9010a0b542028453092217042e184a70b3a167c06781be85ab0c442d2858307c20f8c08b823d05aa26242dd42d587c212041d4411785f6045c18042b9853224bc37c89ed02ce191c248819d066a1cbc0d0871f0a1e0df40b7428385320a0c497873085070e5406883e1130d06fe2ad86610d6a0f242ee416f8a1a12fc2c38205128615144a3400b80161db20a9c6c70d7501e62318167100215941c2400b8e46002c03c8782822f054c08b400b8e16002c2e5415d8b420a343ed85c0829f1b94491400b8f061244139800500161d7c2d085c10dca193c31e891f121e030c51c814f0e8a02b41688925059603f415680110011053e19083230e4d04e605680fa801709cc00581bf0e89002e002800305aa107414180bf0262002400580ab029e0e0c09c815d0d161e543d9867b0fc61f9c35b861d06f2170a0a7c791154a1de421486490c6a05ba098c5a50626027c15c810f05fa0c0411e8237029e04c409a804b08f60ea216ac3130b4a0a0c05f897303b2121c23d800905830ae40878a9907510a0e3e2873082731694189828308a616ec09c85510a9204441d44283806202ac4e884a483b31694189897308f6121c02481d910ce0ea2139c0030ea9013e0278625050501e64c1864d0d22124403c409b81360e7c1a0421586ee006c1cd41bf815a0ce20b7c2990d76030c06780fb05aa055c139416588be19820aec8fb0c6a18ec3d986370f4e1a4432386df0922057209cc0ab0271016e02d84aa82bb17042e185650b3a167c2ac895702ba05ba002c439000a1e2a031c28102c60d12002c1bf0836000c1aa87170eca1bfc2208a830ec6124400287390922118c1f286b106e61dbc491885d0b8619bc33c86730eb219ec30f868f05560c3430e887f09460594164899f078e0e1c1c481a1042a27e2002c7630eca1c5c3a487bd0136018c33c837b0c621dac16080050ed10dce1f2876f07ae124423186b112461d643de83ef06e61ce21aac1bf08360d5438d86f708c6059c22089f50e321c4424883d707ca200439283858b421aa43af8373810a0ce21aac1bf00062a0c220841b0e160d540b383730ee212443558781000a1dfc28589830c8e192432687b30cf61f8c34c869109262174546887902ca12a416a8563070a06cc269437393061934348891886ab059c3a6874b08c612441eb84a510021a2c34a868d0b3a167c33d87e30c9e1e9c30e85c3068a0fb41bd835513310d363dd857c85af075c16441bf887206fa00ac01506e506fe3c587230882106c00181bf0eca1d8c16b83e50edd0b5e0018915037f2a0c220841b0eaa0b5c1a680ad037e1e142e686e50c9e247c394831d124a0b2c16882ad08cd06fe3eb849107ca1aac3cb80050f26123c18e81be891f0f941eb8491124a0b2c15582ad0ebe1d840048a7b14fa1ac400580cd097212dc2ed44898dae0fc6327891e869b148c1f8873c800b161c286800485af1d54541844105ae)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c20f837b11e61a1433e86810c9e190c3da8659152622142d8838f0ebe114c235845b078a11342a184b30a4224fa04fc19b0e161bcc02d84a1010a02ac04f800901061cc411180bf0ebe1efc31381650c7e2a4a018c7230f321e542ca8aa90136016c25086f30e8a1e44034843f0336272c38587310302088c07d810101aa12d41eb8417005a1de43af803104c9088e38586f3010a02ac04f82c50012189c3d180bf0c7e192c549875e813709344d4809b03b6075c0e3886300b60cec37981678b1200240b3872081371c8c02d82470876093415485890de6073c029822301aa1e6455489a90f2a16543c884b51372026c398424d80b6093412789af0ef1093e04286f3015a1e643ca85950f221c2c25a846d0f920f5c1a686cb0da21ae40ac81630fc619cc43c8a850b7e0fcc24b855506ba1ffa126c0850de602b43cc8a0f0e15091e2c484dd047f10fc379423d9436077a0eec203040205ec0ee8011020108ce0c080ad0201082e28e89d3007615dc4158a9e81e710fc0e88519148a03cc12c88290aee20ac01d880504c622ec1ce824b079e0a4a079c1d10a322914079820b0ff508ae418853f0da21a6c45a40f383a2146407941f5806a04020f7c4b506f60f5c16986a30fc61ae40fa88af150a0a742fb861303dd08a6235888083eb0f5c169867b02961ae4479849b0b45078e21f8a36839f10f40bd80fb0202035c475417180b6073c0b841d98b1210fc52241cf887e06fe40f879482e305c408a805a82e305c402d81ad887e064651b879482fb20c429f81ad0c0105c619d805b070616ac21f88410a3e16540be83d7083e010409cc7910e160d6423689a30f9101060b88589087e0aa40c081390202035400880410012014c100884505c905f604280ad10ea1c2a0b8c94505e626a20b3c43f030202b409c89a901aa19d20a6c3d7083e1b0a040c1fd0a2a162440f812909fe099c04083070ff9047e28a881f02521a9a08ac5c50f3103ce5508a4481c71c5418586f681b7162c45f40c794c21c3c04dc1d5048102560b485ea81231ecc3f1828d12d216fa03dc6cb00f61ecc0f1828c80f70a842ca86cb0dae1ecc31f87e30c9e243c44980c710f60bbc47385bf132601ec293844b05e1016e02d878a80eb071c4354061855603ca02dc33b07ce018404880030dea016c071898a80b70cec1f38061012202543928003020601d437a809b00b61c3204dc30b016d025619d800307ce0184081807501221bd404a805b0e1a0454399831d0136036a08ac91f01c7191c3f1876081b70c7445e82c88137249415689670011025619d83e700c2040c03a809100061bd4215816d0556026c231845508be1c3418580db124a0b241658017010a00240be824d0e6609f435288a7012a030c3ab85890f6d026e19d83e700c2024400186f5037e0cec1f380610122000c04d86f481b70aac185895f0591027618482d681230cec1f3809d01221184454868c818b096c12e8a50814b1f4c43c40958856191c32580a50bfe02540b340a58fc61ecc06281cf0ace0a9415185bf0ba605c204ec06100060532048c49114a501d63a384610b2a000c375816d085628ea030c78b0322036c215816d00c20c343af85a114d6027202dc463012205b4215805a80c3036c0c8811f02da10ac03a809108c6016e4c1805b00c101d60b6807512c61d7a03ac339010a22c419c808508561d544a28017014a1c8c0be8074814b204c052800880eb02142d2824302da10ac391827d068a192c03085ff08a6038c2dd80c3055616244a282e9002e06540ee80090a8a152c08a83a880c31934348816d0856018403a41cf818a072c2b3896a82fb05b449a82810679047e06d819102fa259408f41a792621d5208fc4530ebe169415585bb023e1cc40d380bf059e0abc4bf41a78b4a047c39882470f42261a02dc64b0c9a17fc348805b01d105f60d3875f02da10ac0be40a5814a1c2a030c49500c2200434687a7119d069e0e7842b01361a2c34687e30f4e233c42e4075885612ac03a86470c92192c3f187a70bfe10ac07483f512f6069a0e7c2ab0f85072e4d680c4834f0e2c0d341bf944e1a520d3c3cd0cda19ac32885e90b3a26520cfc5ff145106463a281038006040c37687670eca10ac0c8860d0edd0646081891482cb165432386490fc61ed443985bf110a116c23585550a8606e40b2418f88da0d320b9c5950c4e1e8c3f1864b0da216fc1a08975132622142be815b0bd60ecc290845b0ca105c62ab866282cf0084074416585ea21cc15f845b1309053644e86f48207040c3c141318196054a066c64d0d22191c3f183af019a1292081c1030f1504be49589051131047e231870a8207036c0b68097068227a4323856710a903f628a81fd0451036e00186f2819f191c3f18878819b27dc23986870bae16742e085bf092a155c17f40b18a4216fa04dc42b0fb9022e0568a2c80f30d9446d85b3080d01c629f8a0480df16543d987e300de1aec20788e6803b1604166400d8b2a0a642f784bb00de189c32386cb119a1ea400e88850afa0034045845b08d606ec25e818f0c1218f435b406f85321ecc3f186b909da1ada00ec34102e205044b787db0d75000e3c580030ed9002e1658051080a00ec28e806f025e0402001c5cb003a0014001800b08721d4c03880790e8a02d404c85770b06) (ReplayFast.packedGroup 6 0x2402982dc81430284398418589d61654106809a82fb02d43c1417788d20e4a0b4c2a11186247a072c2a103d222840ae87b301c9059629e84ce81b3162c06c416382ee04ea0adc1e30b9503be0eb80ee82b3162c496412b856204aa063c58b018d050e30287d881cf1094073413f856609aa097c457146903ce2c5895c818f0acc44d408b856221ba02ec43706cd016e28b879a809f130c2a740318b16131a00fc82b031900561df8014801b0f9c02d801f001a031c3ca400d80b61714006804f00ba00c402d877908762124045404f801a10b402e8031003e146426687990b2a1f34235845b02d2013c44287310a6a150c0e6852109d216fc1a986be801b0174018820d00b61284079800d0f3103ce018801f00b601de03b875480bb016c2e2805b0062007c02e812f01e61d14018801f0a32016c0e887990eaa1de40b280cb14121c2c414809f0a6a1d7c4428139911a243a079c12f0e8a0f9c19d80f30de504be28c84cd0b12047c42081d90ef61cec37788090836165444a89a907ae2a04380889712fd017609781390f3201743aa401d8a3207440ef823d003a062209cc12f01ba007c018858905221e643a2816503a21c2c4c089a8825f00c400f805b07ce0cec09786f301e61d12097c031003e016c03bc1d90de5007e02d85c5003d013e2ca853b0ca2198c09786270f461f8c3258a85012a0d0200fc03100b6013c3cc87910e8a007c06e80770f2a0204045407780ee022e302875480ef12d4018820d00b6047c0458779085a14141ac83d9028621f40c2862d0f461eac36888b514e621c4269401f8b2a1e44018805b0de610fc40f8795096a05643aa811f027e1de43af83d706f6107c03b829b027215bc00f818113f5056602d8031041a1284006413f8062016c379843f103e1e5410682d30b122a5408f817b0ef2107c03b81ef003e19bc09f411f8876212204ac15b012902c620f87ea809f00c4106805b009e1e643c8816502b220c404586d70f2a193c08f897701621d520acc70b132202da045c8310d961ecc33d87e30b2a00c402d822b0ef210ec42487550842032c16d88f309de16fa027c031041a016c1f3817d0ebe16843cc87910de610fc105881f0ef21e5411587310392022c385899b08da1b2c36b834d0fc6193c0b18159150a013c19f417d87ce05f421d820b0de505f64e6823f103e1e643bc87910f2a08ac39841738c4e0f5c35c403180b617140184171914a22da0a4c9e70c4e1ecc35b81e5149e17042df828102921aca0b4c6cb0dae19ec3f1864f029a2a142df83410aaa05a444041438cf219cc31886d1125622644428831142e0a7414f81b9037500361eb800c827f07e408041298d961b5c3f1864f11ce264c4ba849b0bb103162ca862b0b6215ac368869b09a502c60658595024e20c4062827f0d9617643d98611118e0b6c15181f080bb16542cc86850cfa1f4432787b50dbe0cfc1a088850afa239c2df8a8500ba1484114406585620b9434982f90b4e01944e7403180621e6203dc15b131d00c60188723025201ec3a281731256226414e81a100d206bc4a38535110a1b5c32780b080f713ac02d83e702861d5406381650e16165402d879102e223c429e85370e62011c3af807b027e16c4323845b12ea264c4bb87fe808f0aac18580bf008d05c62ca85af140a082436586d102b605a413d87b30fc61a6c2ee85eb039616fc35a835f0366156c29284d482870f9c06385e50f221de4552835902fa1cc44d2870b02be067c45641298e46165402d84a10de604a43a2819b0e16060404e85b108a6078c096c70b0e8a1c8c3c88069040e1cc411182e10ebe0c3c09681350276043c3ad409d8d961b5c3f1864f013a239a094c05b087e16542c384eb03c616442f287910a061de41ac817d0e6202843af81710eaa04a429e8537027e1b2c3e4870b132208cc045880f0022090209fc2a10b2a1ecc31f87e311260bbc2df88e708961982094c5950b5e227c36586d10f661a6c146820f09ad031e2c38a37141204a411640b1868225d44c98816808f260447181d50012043c0638a91026a012c023883f0b5202c2063c47508fe02c616085a7075100c63cc80310e4501ce387831d124a031c16482d1055a25fa018c0310b261e543aa81e9016205943858073099a027c3af828d0dce0a8431a87b308d6116c32087b50c8e247c2ca82ed110e221204fc2ab06160b2416589250be6027a039c7950162059438581e90b2a1e4404d84b50e622644039875f051a1b9c150807b0c6a1ecc235845b0c820a9c3238595110a04fc3034073924a0aac03982c9013e0b2a058c1e90b2a016c25086f301621d7c0ae828d0dce1ecc23680e58c8e0272058c3ab01421c2c39884890f9102764ba834102862a8a04bc6470f661a8c0ce828f082224ca041c2ab013900c639187950062162402d8799031e1d1412684cd14121de4041875f02e625c2041c42d0f9a116c235802b03361c2c04b859501061cc403986d5018603942fd85fd0fc61ed444280b10a8509363a2809700d205cc162418f8b2a16240b2870b134a1cc413e891f0136192c4d785ff0c361de4216850912c105960af818e813f005c004409b9552280c3c840318e461e643ca85950062133404d858900b612843798745087e066c2c8870b0a06145c0c08779013e03ec08080c3003e)) (q (ReplayFast.packedGroup 6 0x20403e811b00e5014600280dd09d601444d58772808b0284030800506fa0274069842701de0114063807386760aa403980d901b601f40fe81550f3e13fc1858a1880e71c7437b80730f3e20c407188570d9501163a187090f120aa43cf830b063a1d7c022872e81df046c077807d14ce1c72077ca670f11034e06e80d301021c8a04ec00501ba13ac06980ef018e141425a89ab013a1c1402c80bb146503be002842701cf299c3c540d38e8a0146218858905521374148898d11920142050c779000a018405080d281cb1d14526870a81a700ac2ca80d301ca019c3c540e593561d3a069c0d3086200ac3a2870b018a02ec23e8157040e102c4c880150275034e015815f018b1d5406584271439028603080a1018a1d12063c9ab0e7d0316154820d000a037406280c7000a1e7c10389ab0cc9031e4d58704818b162421884dd0e16031c05d847d0fea26a420583e312790286002802b084e1d1405081a1009d02860af850b0056031406180a0818b162415482e903c20d043d882168143057c50e409d8e7e1c1433282a90f3d026e22283dd0825025e52480968003142c0d8862b018a15f414e829f06b61b5c000864f0c3e18544ba81f2813306c428580770056231404c83910a6e0dec04d8471088a282a04dc50b03620314315857d053a0a7c3658a8f0cf60ee204cc56d05ee18ac29b844708e101de28583570a7a1b4a037c00d0e79019e06580e680b314fc237404f800a057c4d4808502e203a2026c5a50f5900b628280588053165409e86d70dca22142d8845d0b7e0ecc290866302461e8c325891f0a850016002833b0de6019c030802d00521d4c00185c50f2a14643a28077009a1e62014c02d0de600a419d81ad000500a6379833b000617143cc8723000a1bcc030802d0e8a00a41dd404d80de0102014c74509d60cec00180670b1228243f785030ef200a439880430f9601343af8099014215fc02789d70a8e139c1b68009027e07fc11d85610a65026619d804d09620274042827712b61efa026c7cb0562022404d80990aba0714298804d05cd010e2ca80428143197c4e08098813b1f2c2bc857b0962197c20180af0012136c26f8325027e09a4128409b8f960ac404480990afe013c2a389fe809f0f841b4840b0166002402783a88133100c26c8584811315ec2d385a906d2100a014c27d123e06ac3e283c10c92192c24b849b0aaa15643da861b110a086c2a080290ffd00be13e81ab0426185c30c86a305ea13cc2b582bc805b00b401786f280c7065c1ea8820805f0cec08a8002805b1e4400286f300c21d1401687530f2a0cec2ca8067005e1d5414c806f0c4e191c36587a914620d042be80850aea055c09084530816289407d870b002a220c099402f8676000c106859509420f9c1698589023e21043bc8503005e1d7c02c88850afa285c29e845300c61c2c2388181015e113c221840b0232005409940638b2a01642be8453110a14f450b8831053612d422e86630c22018c34b8a73011206a40dd89c3020e1b6c30440898d2e189c47484d3010a21da031c63f0d461f8c1768827150a2a1a02cc29b096a1b2c368863f0d461f8c35c869b05da209c54283df14e6064c22c402f8676000c54a817b01a601644188731060a002401780b3020101661bd84b50b2a1b2c36886a30fc61a6c41384f1150a239c0f085550936125c09580590ffe0d5c0b2402d8f2200143798061005a1c8c3a2833b00061e542f28aa501121c2c23e8062811306c42ca813d0dae1b94442845d0b7e14f450b899c80c712843858181025900b600286f300c212d427587450b2a0cec001806715521c8c034802d1042010e229847d0b6208bc385402d8b2a059c39884b50676000c25083d5005a1d7c031870b013a010a031c595027a1a8436b86e509a2285c04488e7150a14f43d188810c96018a026c57f0af6013418140978b2a279c51c86270dae1b943d98a1702921aea033c43f0005010614c85950c4e1b2c4668a31110a068427140138fa21b7c2e0400b8676172a002c6f300c2001419d8003087202d419d87230082002c51280990b06101400984af0201002e21c80b50aee15d4415800a808329140e887fa802700ec01788aa800b1bcc19d820d002604540024013841a1bcc19d80050de601842d5833b09420104009815b0f29004e21c80b50f2a1e442f282070e62019c2c18405080e22ac257801280cf03bc166401380260402020c6f300c202d421c804100ce1d5404b8a130e61025e0f4827d02d20cfc3af86470c960aac3d9861b059a0a3c0d080c311f20842033c4eb0b2a083437980411552026c3aa87910142025c0f4875f06820a3437382a101ca18d408e864105dd0186006878280a7018419c80a914c1010600686f300821e0c21c80670e450106379820d067601042e2800480831e642c486f3041a0cec00286f300a616ac006833b0082056c2f1878080831bcc029800d0f060aa421f80b5059a0b2c2ca85ab041a0cec3ca85e5008203b4077837d0afe0f840ee832705ca2a2c280833300ae127c2a9817b020201ac17584530b2e16c20bec3b30c0d059e2838a0280a7162419d86f3000613ac2d5820d055200340be805305960b340e381d703b6059a029c00d0de605f419d800309d608340c282a9001a1e0c39884331352091c0ea81c3039e) (ReplayFast.packedGroup 6 0x2aa454284b50b82013c01089c5011a1034070404f86c2134c0d282350d590136020800108760cec1218327149a15d44e987990f22081c391404186161c2c184800502be1cc43cc80710f21009e36388c7014a27c2000c05300c201040008005009e009c026875e805f00bc065813100ca1c12017c7350e9e019c37e4027804e0df4017807f0b0e169415881fd00fa207c06d83f709fe0c4c32285ba80ff1d543c581310e8900be01387790f161e54248837b029600ba03dc7b30c8e22dc3854053800a000402080610b8a014c036c07b0ebd01960af808f1401013e2e2800080830004002804f00821d7c2e2804d92ca1e2a020c72300ca01043bc802b0b8a009c3a2878b092201b40d58731009a01fc3e3406d87ce16ac0368731009a02dc3e3406d82da27f43f980b707960332032c30d05561de41be80dd00c201940b78082809f0004002804f00da1d7a043c1b1111101b604385c50e8a1e2c034816d00d9021e2e2806100f701ec19080bb10c6069c3c5407b8f1621643854077801a1df2033c491011e260c06789e8809f018403385c5004e1de42d287230e8a1e2c01584910262013c3e28755090a0c4c04587310b761274228898680cf1de418680610b8a037415580650eaa009c3c587230056032c03340658b1225144318951032a263202cc08f106d013e3c580690e1610bc4624041801a0cec39e85c5020500fe15088c70b2a18d43d986370c821ed432386df05de285c442857d116e239c225885e804720c40db81270d9609e401187e314ad00764ba801c80630ac402c82e6805f191c4c5400180021e62014c04f00c9009e21384250ee500060008026803b026403d400180020184014801d000a10c428c802f0532179c020402f88621464420875480530074030843100020014017875f007e013c01487230e16271c398837d097e143421885890062250c04e854707c6275c4a3404f82be023c4ac40298862133439187950ef200a438580650a120dec02740658536165432386490c7e1f8c17a87b505de239c3df8885105e051c225808702f9013e213802b12ea0d044bb8157012a180c02788e70dca1b8c31886830f7e037c20c404f884e0a6c2ca848b092e1ba41e2838f0caa197431f863105de1efc0438108805f00740308431000200bc01fca3707f61c8a017c431146e10c400287230f2a1de40158509084e0dec03f8045035609f401781e700ed00760308001000a0cec02780650ebe1d1421885191082037400e81d103c2235c52280bd015202ec1ff85730aee1394164840100120c9c125884d01ee00fc03584b3091605743aa40658e8a10c428c884101ba00740e882ab03c20b3404280bb0eaa1de438584270196057c31982da809f01842188001000a01943af804f01221c4451b80890e85024639184310b2a026c2c3850d097e1d540488647123e22dc398870b03ae2362044c2490ea9013e03084310e8a1c8c00088410a0600140448731136e075c38580050ef200ac213804e8113162413e891f0c961de42ff861b0056109c4a9406580c2000400280650e8a027c39184310b0e143425f80890b2a1cc413e833f0c8e1f8c2df855306fa13da044c2ab03ae0a5427283fd080202242c2409f8e46026e3bc80838f2a18e43aa406580c200043a280050862162442080830a061c8c04d81e10f6e030c3bc80650e6200ac0af891f04fa22e432581a10bfe292c4d4409b800a026c01587788137020c032873102be09f410c8346813328bc0d18087121901fe0af808f118a18a407481af013101963a2809f0e15016603f8064800300043cc402d89221e4c0d8816d0669008e418827f0dae27742ec40018f22008c00280d90002009e00289ab0f150006000802300c21de402c8005037206a4013837b096a06dc21384a105a616541f380e501c61d7c14d802d110a16c450b853d138611c42f6867d013503960d481b9036e057c04783410c920bd43da82bf110a285c22e829f037501662188595000a009c25a850500b202dc071875f0536018c229862a81c710c4022c7310e1611f402240018046001400080d9818a26ac069c1430e9d031625081430ea900060008790813317fc362864b021501de45c821b00f6186417a8a2e8003008c00081b10b2a00143c5898b13921922000c77900c210c4250802303620b4c2ca800507ce01dc4f5802b0a1602dc04c84eb00861cc43858001008a1d7c14d8063111212dc3138861089211c2022c30f017e01142bd83e310a6002405c804902c5026600284a107ce026205bc15f011e20d41a04045808a101204cc42701321e52033c0670d8e213a011c79900461e42050c9ab0f0d027623e87f5008b20cc05380088047011405080610676008c01385ca80a326ac38e40278e4610c40df4023800a008c01387190e761dcc2128050804f0014213802700a2020639a873f00e7032c4454051800a039c028894d02da02dc3a7830b0cca032c3af8139106101464d5870500e2199405b40278e3a05b403940238ef2008c0af874508621c8c072870b0b060f8c05d8a610599008e28280c50eaa008c013842701960dec50282d9068214f429b81eb03da0142039c5050e26109c065837b140a0b6450e83410a7a14dc0f581ed0046009c028c6470cf61262022c0a100c2001406e837d008a1c6439d80510eee))) (q (q (ReplayFast.packedGroup 6 0xcec48b808f04ea1d14021806100e5023e3c581770e1500be3c180c3067600bc2c4875501961bcc521870b122e05dc434402f837e0cec5128779122e21a41bd8423092205dc385814b0d961a2c3bc837b10d2124448b85950eda0244361814d005e12342b6857d0b5e119442e86e10cce024c391850901a216f40f3808e8127030c3c1811b012a1bcc06580930eaa1d7c2c48150812b10e45214091922e1654009886880870dec43484250922245c2ca8043053604bc04886cb105e16bc232809308ee00ba049c85d0dca190c0a2408f8aaa023a048c9170ea221a2009c4910025023e32887830846023c25483cb0ffe0324043408f8186055c0a085eb02d61bcc21c8a40811b09d449b870a8117245c4688868811324540444007800e08e405f811681131e6429a825510d1021e00586f280e3163c038402980521e52018c4eb0061020e07e87948103099c3ca407f840a1e5203ec0f30f2901ee183879480f305643ca4077943e1e52039c3750f2901c64a1879480df20f43ca406d89fe1e52035c9b30f2901a64d0879480cf251c3ca406584061e52031c2010f2901860fe879480bb14343ca405b8b0e1e5202cc5150f29015627d879480a713f43ca405189ee1e52026c4bf0f29011e2758380806f024c162402d861e00b409b4029897e1442005c0370f060134014804f0676002c057870b02ee245a005c00b0e8a1c8c026804f09221e5421c833b00a223ec3aa858910ca245c281851711ce1e4403486dd096a1a643da8955008e1cc41a986bd0816114c417875f050e0ca41a7869280a3013c19d86370dbe173448b400b809a1c8c02880b50016013c3ca8319062e1e6438585cd08d21b7434c87b5020a16d43c885350a2e21b2028c0b505a20b2c407858303320174004400b8e620c5400582d0809f0cec434404d8b8e1e6421c804f146e1e6419d88690ef210e424885cd08461b7437187b50d060134061841507aa014438580af02fe246a028ca070f31013e19d88690ef210e4391879509221734211837b029e1b7437181e103d21ed43418755005e0e64061875f14862394385403786761e0c3a98795122e29d443484390ea617341c086dd0dc61ed43418037009e1de201bc7530872212401b404f88460dec01780c3009b290c503870a808f134c25a8794808b0bdc0c5856b11a9010e0b08a62807f24c43a4403d913a21a2017c491083100b61878a59046e0caa013c5171165000e53a800280430bb412f85be803b0fe4270400d816227840a6400b83aa203c00e4005819610940134001800200bc2e28021000a002c0068045010100360108754801700bc2e2878a800300040058061086a00b4006402f80c20084002803d005e010c01f89ab0e8e0116065842502a5010e3c680d30e7d00fe3a789ab0ead00f60108061005e128400287550f32050c3a2402f800210d4006800b005b1fa44e9857714c20b22013c491004d0086000800d0b122894030400d8002018421a8a0d001a00040308005004203741c0800f000a1e2c0b6874500d2124419a40298b0e1fc2010c00501ba0004030800b086a00840068028801f10d428b800e8053013c3c540218b12251415488631082254401083ea801b1714006402388060d8c1d4401d801200460e18730801b008c006878d0e4a00a43a3800501ba000403380110059003600280dd000200a40118067001a004621a8517003e003e1b2839b072e01ac01e8011001e26f2006c023000a01440118029001a001401780a1000a26ac0d880b7008a221450b857d0a7a11c422288e7066a1b943278631003900be06380048047001400080dd00c217941c08799004610ec28b836507360e5c035803d095a216a011c59500020014030843b00521d1455487230f2a1e440348043096a008c031875e80530cec2e580010bca001406e8001001600a4030843507ce0e04017851706ca0e6c1cb806b00f202f401e402f8f321c8c2508005005e1d7c3aa803f0f2100be2ca87950eaa1e440b381e901961cc416d804700f500a62c489450552218c2f28951129600862c482a912a20154137894f0fbd002e005802100020014014806500ce0204026805312ca10943af8313005d014e3a787870196014c36786ba80a723343d481b7011e1cac191870480530004002802900160084424843500ee014c033404d8b6e16e402d4029801601340368723000a05b4014831106261cc402c870a80db1d14032c06500160084002830d00d90196010806500cf0cec081806e80cb008403b80050016014e1868028808b1b5c31880450e39013e0398754809b00843c54041940e023c481400b8042002a014c9650ebd00862e28799000200a408f8021018a0012014c061000a008400080290f321c8c02086d70c62011604c8128808322142be853508a6016a014c001000a018401082bb08761e64391879100d21654011875f053600a4043862b132625d44bb86270f46177431f86d105de221450b844914ed008e04b8755016e008c02240218b8a01843a28001087600841b28041058e28fc504404195362822010c00500020f9c020875f0b4201343cc89910f2222dc32386490f661ed450b85af08ba14f433485cf0cc6188c32985e50042047c48e875480431c8c00288b70c9617fc32486990c8e1f8c31f815f0f22168400083830f2a) (ReplayFast.packedGroup 6 0x26c02785230f06026c2e3800100b60094018801f0b2200bc0288071004e0e9c2958003003a006c4e0802080030004006879900121d1429a85950b5e1b5c318801711ea1d52006c05b004a00c4016800d006d00060148001011100a6012805b006200b40148037803e01fa004c0250012210400f8037004e00fa004c025003e00bc004803c804f1624018805300a2019403a4003804e000a01fc055000500f60358002805f00bc00140298052000a01ac035000500de049800280630134001402d80ce000a012c05d000500863648002803b0074001400f801e000a00ac3bd000500260e88002800f0d9400140058a2e000e04d85c700161bcc3c8808b00061d1400b81b1000a02440208798800b026c2e38799000a023c0458791002e001c00180090e8a06c4037875f041a03740458329007e162401840098f22005c04580030e8a06c40038507008a022c00280030e8a0244232845708a61e4400b80070a0e023c01f85350a6e00543af802d065200241a840158f22198c00a862d0bc218bc34886270fc618fc0d8809112da0a6c01087ff004a124410d842500bd001e03c8783006e005c3c880050116000c3a281b100de1d7c19d8089011600fc194807b00120e640038063010900de3c880170116000c3a281b1011e00f40228091092200da01ec0050b12005c03c8503154a21943c140378122119422b85950f2214dc33185c10db200560d880370f81001604780050ea9002601f8095011a01f4196805700e6020c03640078116001c0258042800b00140484007811600f404b8069086a020402480150012001c204408f80161bca003c57b07c2001a011c4f9004500f6258803d00d2025c02480810011022e04880010f2206d448b4085811e022c004408381060be2021c043075100f615b803c8097021c025806880ab013404f402780b6017402a802680ef0dec213838c80730e6c1cb8039013900f601e8077000e021418040758a5e157a035c04d00ba016c029805100d609c42af852b00e9025e09a870a812b05d4385404980921c2a047c0b90e1502360c1870a8117029c385404b80961c2a043c4830e150216088870a810704943854081821e1c2a030c46500c101c62c68070805f01740174007856e001a01ec03d0e1501a609d870a80c30ec41d686cc80b314243bc404388f21c2a005c00110d2002c44e80828017020c04885ab0016284201fc0430e1500be02d804d032201c402a8066802f0034391400380060004008c76d0b8e005a001c00300b2004404d802f00d1000e00182ab00c20b22001c003005e0202001c08500020244001875f010e0aa401f4087931a0b32042c001055a1db401782c88107000448b4081814a1cc2003c0070e6100a6014873080fb1a74398407b92021cc2024c0490e6101de11c873080db094c398404b80961cc2030c3090e6101660ea873080870c6c398403d861e1cc2017c3150e61005e3c1803d0f31003604d8079001a1d54027800500f5003600b875f0b1200342e381510de61e6403e870a802f1e0c19d802f0eaa16240068a250de61de421385a1122e013c00b8491011a1d1200bc589144a0df43bc804300b20184040806d002e01dc029407d8032013a017c783005e0cec48786370dbe245c2e6804e80f70cec0278917113a021a03cc001122e00f6000803c80e708dc398406f8cee2222001c0030dd901a63f4800880ab14ac028403b86f61b0c20c83dd01921ffa01ac1c10069008e21a8022806b130c050402780ba01ba00cc42514e1005e0fd858900aa01ec136400d802e00343bc40178b120064034803b0a3a28940138441008e0852006c03501aa006400681d303820022006c035001a01a421c841b018600640d087910f060dec4798a791275003601a8383003206840348017001a023c0758589148a03b43c884170f05005e00c82251081003602780190202005c04281a100d216245228841043e0e6403980af015a171c1d081bd09220032039c0350032005c06a83490032005c01a80d501820f9c005400d815200343c140359032249c01a80ff083600d421c8073012100d600c821d006a0cc417140739032249c07c87830b12208c0348019002e0e843858463010a0dec24889e28033013c19d891700f200640fb81fb00e6021419d80a30f0610741eb808b0ea219ba039c927012a224407d401980e6089c01a83310032162447b407980f20cc41a5803500f901e603c80d701ea205403ec58f046101e600c858905cd006603c8019044e08c404c82df0b1e03fa00cc81502f201e406b80f9010a297c2bb8289044216044e080b30156006427282a908360a2c158807d0e6e1d04393873d0df6025c403407d85620a5c034833b0ebe20343c187910b4206dc25a8173058501e615a82b3108d01a603e808300fa01e401a822500f601a2054c7410f261d7439688f10d1101e602c8078805b1c2c398802d0ebd029649487e9001207543f040a18a36209204fc2a90b121612010c5a10041027625083d280530734014409b80021db204cc92703f603c440c40978a7e166c23688ca812b061c0fa402d82261a74122810d0059024e1f186750ff102460008868811f15d42c18927030e0cbc47b40738696205406b82e2805f0f9c0178439086a10c4379877906fa163c06180cb0eaa1624425875f1032)) (q (ReplayFast.packedGroup 2 0x10bc00b802b0f3216f42ca85590aaa215432a88dd00ee0184009803a8007171c027800b0006001c37a8005134e1e12003c003000a006444e86f0800b001400f800f086a001c0028039144a0edc47040038016013c000833b008e00440028007086a003c00a8039006a00cc1d183a5010e008a000c09b0b8e) (ReplayFast.packedGroup 0 0x136002c02785c70002000c00b86f30ef20164000837b0922)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h31 h43 h56 h58 h60 h63 h64 h92 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z958,Z2161,Z3439⟩,⟨(R u65 Z428 65),Z1199,Z2372,Z3721⟩,⟨(R Z598 u92 92),Z1498,Z2646,Z3968⟩,⟨Z797,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u121 Z2943 121),Z4135⟩⟩,⟨⟨Z155,Z1003,(R u43 Z2227 43),Z3524⟩,⟨Z469,(R u57 Z1248 57),Z2435,Z3783⟩,⟨Z665,Z1545,(R u37 Z2703 37),Z3994⟩,⟨Z864,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u63 (R u57 Z3118 57) 63),Z864⟩⟩,⟨⟨(R Z190 u67 67),(R Z1072 u69 69),(R u124 Z2269 124),Z3591⟩,⟨Z491,(R (R Z1312 u28 28) u58 58),(R u121 Z2519 121),Z3841⟩,⟨(R u7 Z710 7),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2773,Z4028⟩,⟨Z894,(R u101 Z1939 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z894⟩⟩,⟨⟨(R u71 Z361 71),(R u7 Z1148 7),Z2341,Z3663⟩,⟨(R Z567 u28 28),Z1384,(R Z2588 u122 122),Z3884⟩,⟨Z771,(R Z1734 u33 33),(R (R (R Z2857 u103 103) u120 120) u127 127),Z4063⟩,⟨Z917,(R u121 Z2096 121),Z3335,Z917⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z968 u67 67),(R Z2168 u122 122),Z3467⟩,⟨Z446,Z1213,Z2376,Z3756⟩,⟨(R Z621 u5 5),Z1531,Z2657,Z3975⟩,⟨Z802,Z1825,(R u124 (R u121 Z3029 121) 124),Z4148⟩⟩,⟨⟨Z160,(R Z1018 u92 92),Z2234,Z3564⟩,⟨Z476,(R u121 Z1265 121),(R Z2460 u64 64),Z3791⟩,⟨Z683,Z1580,(R u37 Z2719 37),Z4008⟩,⟨Z873,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3150 121),Z873⟩⟩,⟨⟨Z290,Z1115,(R u37 Z2285 37),Z3615⟩,⟨(R u43 Z500 43),(R (R Z1336 u92 92) u122 122),(R u121 Z2532 121),Z3868⟩,⟨(R u7 Z723 7),(R u128 Z1636 128),Z2788,Z4035⟩,⟨Z901,Z2026,(R u128 (R u124 Z3309 124) 128),Z901⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z1167 71),Z2345,Z3670⟩,⟨(R Z572 u28 28),(R Z1391 u92 92),(R Z2593 u122 122),Z3940⟩,⟨Z775,Z1755,(R u57 Z2926 57),Z4073⟩,⟨Z926,Z2126,Z3382,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z991 u28 28),(R u43 Z2188 43),Z3501⟩,⟨Z453,Z1225,(R u63 (R u43 Z2388 43) 63),Z3762⟩,⟨Z635,Z1535,Z2677,Z3981⟩,⟨(R u1 Z817 1),Z1850,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨Z182,(R Z1022 u92 92),(R u124 Z2261 124),Z3570⟩,⟨Z480,(R u121 Z1274 121),(R u128 Z2481 128),Z3823⟩,⟨Z699,Z1585,(R u101 Z2742 101),(R (R Z4013 u56 56) u120 120)⟩,⟨Z879,(R u37 Z1911 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z879⟩⟩,⟨⟨(R u71 Z320 71),Z1124,Z2325,Z3620⟩,⟨(R Z514 u3 3),(R (R Z1340 u92 92) u122 122),(R Z2563 u58 58),Z3876⟩,⟨(R u71 Z742 71),(R Z1653 u92 92),Z2799,Z4044⟩,⟨Z905,(R (R Z2058 u103 103) u120 120),Z3319,Z905⟩⟩,⟨⟨(R u71 Z370 71),(R u71 Z1174 71),Z2351,Z3708⟩,⟨Z577,(R Z1473 u31 31),(R Z2615 u59 59),Z3951⟩,⟨Z780,(R Z1760 u97 97),(R u121 Z2935 121),Z4105⟩,⟨(R Z940 u3 3),(R Z2141 u58 58),Z3388,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z995 u28 28),(R (R u43 Z2195 43) u59 59),Z3509⟩,⟨Z457,(R u57 Z1239 57),(R u43 Z2395 43),Z3776⟩,⟨(R Z651 u69 69),Z1539,(R u124 Z2688 124),Z3987⟩,⟨(R u65 Z845 65),Z1866,(R u57 Z3111 57),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z186,Z1054,(R u124 Z2265 124),Z3577⟩,⟨Z484,(R u121 Z1280 121),(R u57 Z2497 57),Z3833⟩,⟨Z703,(R Z1604 u127 127),Z2760,Z4019⟩,⟨Z884,(R u101 Z1934 101),(R u128 Z3200 128),Z884⟩⟩,⟨⟨Z334,(R u7 Z1132 7),Z2333,Z3656⟩,⟨(R (R Z541 u67 67) u107 107),(R (R Z1365 u28 28) u59 59),Z2570,Z3880⟩,⟨Z761,Z1726,(R u63 Z2824 63),Z4050⟩,⟨Z909,(R u57 Z2070 57),Z3325,Z909⟩⟩,⟨⟨(R u1 Z392 1),Z1184,Z2362,Z3715⟩,⟨(R Z593 u92 92),Z1494,Z2642,Z3961⟩,⟨Z790,Z1765,(R u121 Z2939 121),(R (R Z4110 u56 56) u120 120)⟩,⟨Z947,Z2145,Z3430,Z947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z961,(R Z2164 u122 122),Z3443⟩,⟨Z436,(R Z1205 u56 56),Z2373,Z3722⟩,⟨Z600,Z1499,Z2647,Z3971⟩,⟨Z798,Z1818,(R u121 Z2944 121),(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨Z156,Z1006,(R u43 Z2228 43),Z3525⟩,⟨Z470,(R u57 Z1250 57),(R Z2456 u64 64),Z3784⟩,⟨Z679,Z1546,(R u37 Z2710 37),(R (R Z3995 u56 56) u120 120)⟩,⟨Z866,(R u101 Z1891 101),(R u121 Z3136 121),Z866⟩⟩,⟨⟨(R Z191 u67 67),Z1076,Z2276,Z3596⟩,⟨Z493,(R (R Z1313 u30 30) u58 58),(R u121 Z2523 121),Z3854⟩,⟨(R u7 Z714 7),(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z2776 u56 56),Z4029⟩,⟨Z895,(R u101 Z1940 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z895⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1161 71),Z2342,Z3665⟩,⟨(R Z569 u28 28),(R Z1388 u92 92),(R Z2589 u122 122),Z3885⟩,⟨Z772,Z1749,(R u57 Z2923 57),Z4067⟩,⟨Z919,(R u121 Z2100 121),Z3337,Z919⟩⟩⟩,⟨⟨⟨Z35,(R Z969 u67 67),(R Z2169 u122 122),Z3469⟩,⟨Z450,Z1219,Z2382,Z3758⟩,⟨Z626,Z1532,Z2663,(R (R Z3976 u56 56) u120 120)⟩,⟨Z808,Z1831,(R u121 Z3040 121),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨Z161,Z1019,Z2236,Z3566⟩,⟨Z477,(R u121 Z1268 121),(R Z2461 u64 64),Z3792⟩,⟨Z685,Z1581,(R u101 Z2729 101),Z4010⟩,⟨Z875,Z1905,Z3158,Z875⟩⟩,⟨⟨Z293,Z1117,(R u37 Z2291 37),Z3616⟩,⟨(R u43 Z503 43),(R (R Z1337 u92 92) u122 122),(R Z2537 u97 97),Z3873⟩,⟨(R Z728 u31 31),(R u128 Z1641 128),Z2796,Z4038⟩,⟨Z902,Z2029,(R u128 (R (R Z3314 u120 120) u127 127) 128),Z902⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1169 71),Z2346,Z3689⟩,⟨Z573,(R Z1392 u92 92),Z2594,Z3942⟩,⟨Z776,Z1756,(R u57 Z2927 57),Z4074⟩,⟨Z932,Z2135,Z3384,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z992 u28 28),(R (R u43 Z2191 43) u59 59),Z3503⟩,⟨Z454,(R Z1232 u120 120),(R u43 Z2389 43),Z3763⟩,⟨Z637,Z1536,(R u124 Z2681 124),Z3982⟩,⟨(R u1 Z823 1),Z1853,Z3105,Z4156⟩⟩,⟨⟨Z183,Z1023,Z2262,Z3572⟩,⟨Z481,(R u121 Z1276 121),Z2483,Z3824⟩,⟨Z700,Z1590,Z2748,Z4015⟩,⟨Z880,(R u37 Z1913 37),(R (R Z3183 u30 30) u58 58),Z880⟩⟩,⟨⟨(R u71 Z321 71),Z1126,Z2329,Z3632⟩,⟨Z520,Z1341,(R Z2565 u58 58),Z3877⟩,⟨(R u71 Z745 71),Z1712,Z2806,Z4045⟩,⟨Z906,(R (R Z2061 u103 103) u120 120),Z3321,Z906⟩⟩,⟨⟨Z386,(R u71 Z1175 71),Z2354,Z3710⟩,⟨Z579,Z1475,(R Z2618 u59 59),(R (R Z3956 u56 56) u120 120)⟩,⟨Z785,(R Z1761 u97 97),(R u121 Z2936 121),Z4107⟩,⟨(R Z943 u3 3),(R Z2142 u58 58),Z3390,(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z996 u28 28),Z2223,Z3510⟩,⟨Z459,(R u57 Z1242 57),(R u63 (R u43 Z2401 43) 63),Z3778⟩,⟨Z652,Z1540,Z2689,Z3990⟩,⟨(R u65 Z847 65),Z1868,(R u57 Z3112 57),(R u65 Z847 65)⟩⟩,⟨⟨Z187,Z1056,(R u124 Z2266 124),Z3578⟩,⟨Z485,Z1288,(R u57 Z2499 57),Z3835⟩,⟨Z704,Z1606,Z2762,Z4022⟩,⟨Z887,(R u101 Z1936 101),(R Z3209 u122 122),Z887⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1135 7),Z2335,Z3658⟩,⟨(R (R Z545 u67 67) u107 107),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2579,Z3881⟩,⟨Z764,Z1728,(R (R Z2829 u39 39) u56 56),Z4056⟩,⟨Z910,(R u57 Z2074 57),Z3327,Z910⟩⟩,⟨⟨(R u1 Z398 1),Z1187,Z2365,Z3716⟩,⟨(R Z595 u92 92),Z1495,Z2643,Z3962⟩,⟨Z791,(R u43 Z1773 43),(R u121 Z2940 121),Z4112⟩,⟨Z948,Z2148,Z3432,Z948⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z964 u67 67),(R Z2166 u122 122),Z3446⟩,⟨Z440,Z1209,Z2374,Z3724⟩,⟨Z602,Z1528,Z2650,Z3973⟩,⟨Z799,Z1819,(R (R u121 Z2945 121) u122 122),Z4138⟩⟩,⟨⟨Z158,Z1012,(R u43 Z2230 43),Z3550⟩,⟨Z472,(R u57 Z1251 57),(R Z2458 u64 64),Z3787⟩,⟨Z680,Z1549,(R u37 Z2712 37),Z3997⟩,⟨Z868,(R u101 Z1892 101),(R u121 Z3138 121),Z868⟩⟩,⟨⟨Z284,Z1105,(R u37 Z2278 37),Z3613⟩,⟨Z496,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2525 121),Z3861⟩,⟨(R u7 Z716 7),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2784,(R (R Z4030 u56 56) u120 120)⟩,⟨Z897,Z2011,(R u128 (R u124 Z3302 124) 128),Z897⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z1163 71),Z2343,Z3666⟩,⟨(R Z570 u28 28),(R Z1389 u92 92),(R Z2591 u122 122),Z3886⟩,⟨Z773,Z1752,(R u57 Z2924 57),Z4070⟩,⟨Z922,(R (R Z2112 u97 97) u107 107),Z3339,Z922⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z970,(R u43 Z2177 43),Z3488⟩,⟨Z451,Z1220,(R u43 Z2383 43),Z3759⟩,⟨Z628,Z1533,(R u124 Z2675 124),Z3978⟩,⟨Z809,Z1842,(R u128 (R u124 Z3084 124) 128),Z4151⟩⟩,⟨⟨Z178,(R Z1020 u92 92),Z2238,Z3568⟩,⟨Z478,(R u121 Z1270 121),(R u128 Z2475 128),Z3816⟩,⟨Z687,Z1582,(R u101 Z2736 101),Z4011⟩,⟨Z877,(R u37 Z1906 37),(R (R Z3179 u58 58) u64 64),Z877⟩⟩,⟨⟨(R Z296 u69 69),Z1121,(R u101 Z2307 101),Z3618⟩,⟨(R u43 Z509 43),(R (R Z1338 u92 92) u122 122),Z2541,Z3874⟩,⟨(R u71 Z736 71),(R u128 Z1642 128),Z2797,Z4041⟩,⟨Z903,(R (R Z2034 u39 39) u56 56),Z3317,Z903⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z1171 71),Z2348,Z3690⟩,⟨Z574,(R (R Z1469 u30 30) u31 31),Z2607,Z3945⟩,⟨Z777,Z1758,(R u57 Z2928 57),(R (R Z4075 u56 56) u120 120)⟩,⟨Z935,(R Z2138 u58 58),Z3385,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z993,(R (R u43 Z2193 43) u59 59),Z3505⟩,⟨Z455,(R Z1233 u120 120),(R u63 Z2392 63),Z3764⟩,⟨Z644,Z1537,(R u124 Z2682 124),Z3983⟩,⟨(R u65 Z840 65),Z1860,(R u63 (R u57 Z3106 57) 63),(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨Z184,(R Z1046 u5 5),(R u124 Z2263 124),Z3574⟩,⟨Z482,(R u121 Z1277 121),(R u57 Z2490 57),Z3825⟩,⟨Z701,Z1591,Z2753,Z4017⟩,⟨Z881,(R u101 Z1932 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z881⟩⟩,⟨⟨(R u71 Z330 71),Z1127,Z2330,Z3652⟩,⟨Z522,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2566 u58 58),Z3878⟩,⟨(R u71 Z748 71),Z1723,(R u63 Z2817 63),(R (R Z4046 u56 56) u120 120)⟩,⟨Z907,Z2064,Z3322,Z907⟩⟩,⟨⟨Z387,Z1177,Z2359,Z3712⟩,⟨Z581,Z1487,(R Z2620 u59 59),Z3958⟩,⟨Z787,(R Z1762 u97 97),(R u121 Z2937 121),Z4108⟩,⟨Z944,(R Z2143 u58 58),Z3424,Z944⟩⟩⟩,⟨⟨⟨Z87,Z999,(R u43 Z2224 43),Z3512⟩,⟨Z460,(R u57 Z1244 57),(R (R (R Z2433 u103 103) u107 107) u127 127),Z3780⟩,⟨Z656,Z1543,(R u124 Z2693 124),Z3992⟩,⟨(R u65 Z849 65),Z1869,(R u63 (R u57 Z3116 57) 63),(R u65 Z849 65)⟩⟩,⟨⟨(R Z188 u67 67),Z1058,Z2267,Z3579⟩,⟨Z486,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3837⟩,⟨Z705,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2770,Z4025⟩,⟨Z891,(R u101 Z1937 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z891⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1139 7),Z2339,Z3660⟩,⟨Z546,Z1378,Z2580,Z3882⟩,⟨Z768,Z1729,(R (R (R Z2853 u103 103) u120 120) u127 127),Z4059⟩,⟨Z913,(R u57 (R u43 Z2076 43) 57),Z3328,Z913⟩⟩,⟨⟨(R u65 Z415 65),Z1193,Z2368,Z3718⟩,⟨(R Z596 u92 92),Z1496,Z2644,Z3963⟩,⟨Z795,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u121 Z2941 121),Z4133⟩,⟨Z952,Z2152,Z3433,Z952⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z966 u67 67),(R Z2167 u122 122),Z3449⟩,⟨Z443,Z1210,Z2375,Z3746⟩,⟨Z605,Z1529,Z2651,Z3974⟩,⟨Z801,Z1824,(R u124 (R u121 Z3027 121) 124),Z4147⟩⟩,⟨⟨Z159,(R Z1017 u92 92),(R u43 Z2232 43),Z3563⟩,⟨Z473,(R u57 Z1254 57),(R Z2459 u64 64),Z3789⟩,⟨Z682,Z1550,(R u37 Z2716 37),Z3999⟩,⟨Z869,(R u101 Z1901 101),(R u121 Z3149 121),Z869⟩⟩,⟨⟨Z287,Z1109,(R u37 Z2281 37),Z3614⟩,⟨Z499,Z1331,(R u121 Z2529 121),Z3866⟩,⟨(R u7 Z720 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2786,Z4032⟩,⟨Z899,Z2022,(R u128 (R u124 Z3303 124) 128),Z899⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1165 71),Z2344,Z3668⟩,⟨(R Z571 u28 28),(R Z1390 u92 92),(R Z2592 u122 122),Z3939⟩,⟨Z774,Z1753,(R u57 Z2925 57),Z4072⟩,⟨Z924,Z2117,Z3341,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z971,(R u43 Z2183 43),Z3500⟩,⟨Z452,Z1222,(R u63 Z2385 63),Z3760⟩,⟨Z631,Z1534,Z2676,Z3980⟩,⟨(R u1 Z814 1),Z1843,(R u128 (R u124 Z3095 124) 128),Z4153⟩⟩,⟨⟨Z181,(R Z1021 u92 92),Z2241,Z3569⟩,⟨Z479,(R u121 Z1271 121),(R u128 Z2477 128),Z3820⟩,⟨Z694,Z1584,(R u101 Z2740 101),Z4012⟩,⟨Z878,(R u37 Z1907 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z878⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1123,(R u101 Z2320 101),Z3619⟩,⟨(R u43 Z512 43),(R Z1339 u122 122),(R Z2562 u58 58),Z3875⟩,⟨(R u71 Z739 71),(R u128 Z1648 128),Z2798,Z4043⟩,⟨Z904,Z2055,Z3318,Z904⟩⟩,⟨⟨(R u71 Z369 71),(R u71 Z1172 71),Z2349,Z3707⟩,⟨Z576,(R (R Z1470 u30 30) u31 31),Z2613,Z3948⟩,⟨Z778,(R Z1759 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4077⟩,⟨(R Z938 u3 3),(R Z2140 u58 58),Z3386,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z994 u28 28),(R (R u43 Z2194 43) u59 59),Z3508⟩,⟨Z456,Z1235,(R u63 (R u43 Z2394 43) 63),Z3775⟩,⟨(R Z647 u69 69),Z1538,(R u124 Z2687 124),Z3984⟩,⟨(R u65 Z843 65),Z1865,(R u57 Z3110 57),Z4160⟩⟩,⟨⟨Z185,Z1051,Z2264,Z3575⟩,⟨Z483,(R u121 Z1279 121),(R u57 Z2493 57),Z3830⟩,⟨Z702,(R Z1603 u127 127),Z2758,Z4018⟩,⟨Z882,(R u101 Z1933 101),(R u128 Z3199 128),Z882⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1128,Z2332,Z3653⟩,⟨Z525,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2567 u58 58),Z3879⟩,⟨Z758,Z1724,(R u63 Z2821 63),Z4048⟩,⟨Z908,(R u57 (R u43 Z2067 43) 57),Z3324,Z908⟩⟩,⟨⟨(R u1 Z389 1),Z1182,Z2361,Z3713⟩,⟨Z583,Z1489,Z2641,Z3960⟩,⟨Z788,(R Z1763 u97 97),(R u121 Z2938 121),Z4109⟩,⟨Z945,Z2144,Z3427,Z945⟩⟩⟩,⟨⟨⟨Z141,Z1000,(R u43 Z2225 43),Z3515⟩,⟨Z467,(R u57 Z1245 57),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3782⟩,⟨Z659,Z1544,(R Z2696 u120 120),Z3993⟩,⟨Z859,Z1870,(R u63 (R u57 Z3117 57) 63),Z859⟩⟩,⟨⟨(R Z189 u67 67),Z1060,(R u124 Z2268 124),Z3589⟩,⟨Z490,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3840⟩,⟨(R u7 Z707 7),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2771,Z4027⟩,⟨Z892,(R u101 Z1938 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z892⟩⟩,⟨⟨(R u7 Z344 7),(R u7 Z1145 7),Z2340,Z3661⟩,⟨Z547,Z1381,Z2583,Z3883⟩,⟨Z770,Z1732,(R (R (R Z2856 u103 103) u120 120) u127 127),(R (R Z4061 u56 56) u120 120)⟩,⟨Z915,(R u57 (R u43 Z2080 43) 57),Z3333,Z915⟩⟩,⟨⟨(R u65 Z424 65),Z1196,Z2370,Z3719⟩,⟨(R Z597 u92 92),Z1497,Z2645,Z3965⟩,⟨Z796,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2942 121),Z4134⟩,⟨Z954,Z2158,Z3434,Z954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
