import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1482917) (lf 196819561496646) (lf 3187075)) (node (lf 10403094675) (lf 175926222913568) (lf 1666398938913718322) (lf 105564391079976)) (node (lf 10671579287) (lf 663631) (lf 3416479) (lf 14227767363)) (node (lf 3154452519) (lf 1126021967331868826) (lf 3547567) (lf 3154452519))) (node (node (lf 78582687194285503361908741) (lf 1531963) (lf 136904835899561) (lf 10470088732)) (node (lf 5704687637) (lf 55530236715013) (lf 17249018073) (lf 13087637548)) (node (lf 53330676293649) (lf 1728595) (lf 3408153) (lf 123158724870216)) (node (lf 32438613270563) (lf 105181121531399715726917660) (lf 3293515) (lf 32438613270563))) (node (node (lf 2751537157) (lf 12953428125) (lf 59930565189677) (lf 1105999)) (node (lf 2214780949) (lf 1630279) (lf 16846250171) (lf 116560312827956)) (node (lf 29140078338083) (lf 117112149942421) (lf 3178789) (lf 125358553464916)) (node (lf 4362477615) (lf 1153045214564909264) (lf 3318163) (lf 4362477615))) (node (node (lf 1433745) (lf 532543) (lf 130307497500845) (lf 98966515908636)) (node (lf 120407060603027) (lf 12175328519692063703106) (lf 210014908956734) (lf 16644522042)) (node (lf 125906229436579) (lf 6510288969) (lf 3522869) (lf 125906229436579)) (node (lf 3557187603) (lf 59930162274341) (lf 3457383) (lf 3557187603)))) (node (node (node (lf 1597573) (lf 4228177943) (lf 1908841) (lf 3416479)) (node (lf 12013723795) (lf 581699) (lf 2023603) (lf 11274936360)) (node (lf 35736342749213) (lf 1695943) (lf 3514795) (lf 15033172035)) (node (lf 385063) (lf 51133398294557) (lf 3227975) (lf 385063))) (node (node (lf 11074183301) (lf 9224227823600260169882) (lf 136355079848104) (lf 11543830572)) (node (lf 117110136283283) (lf 117111747322053) (lf 1024123) (lf 14362705964)) (node (lf 1008911880453079196) (lf 14698586323) (lf 3522841) (lf 14227767375)) (node (lf 1053944579064422562) (lf 12913153249393756454942) (lf 3375445) (lf 1053944579064422562))) (node (node (lf 40134926016521) (lf 16980025517) (lf 7315693613) (lf 1753095)) (node (lf 5972877321) (lf 1646665) (lf 208915598884972) (lf 16644472884)) (node (lf 24741763391493) (lf 117112082825364) (lf 3457321) (lf 15302574180)) (node (lf 35737416605713) (lf 1859683) (lf 3490145) (lf 35737416605713))) (node (node (lf 927837191354318982) (lf 4228341791) (lf 202317388120144) (lf 13087506460)) (node (lf 10478164982626875768844) (lf 1925339) (lf 141303956119745) (lf 109964048269376)) (node (lf 125906229502117) (lf 136904298930391) (lf 3473719) (lf 125906229502117)) (node (lf 3959840803) (lf 13134568226422339960868) (lf 3285391) (lf 3959840803)))) (node (node (node (lf 1597587) (lf 170428463366166) (lf 860233) (lf 3539325)) (node (lf 5704425491) (lf 1630403) (lf 1859795) (lf 123156577386536)) (node (lf 2214830097) (lf 6510223437) (lf 3162383) (lf 2031683)) (node (lf 10920940888539839889416) (lf 53332555767837) (lf 3424585) (lf 10920940888539839889416))) (node (node (lf 188423) (lf 12550840493) (lf 15906726115) (lf 12483354682)) (node (lf 810733704834072708) (lf 125907571875973) (lf 1007723) (lf 138550008840236)) (node (lf 2886000675) (lf 1744981) (lf 3277083) (lf 15033172047)) (node (lf 15906218149) (lf 53332690051153) (lf 3490133) (lf 15906218149))) (node (node (lf 110512261177481) (lf 1135012671697354924) (lf 68726792429645) (lf 15301640199)) (node (lf 1261056276323008520) (lf 99135754527527676485877768) (lf 17249050875) (lf 13087752250)) (node (lf 55528088969221) (lf 9076798002144061571222) (lf 3391789) (lf 16644833376)) (node (lf 4362477609) (lf 876643) (lf 3391845) (lf 4362477609))) (node (node (lf 5435957257) (lf 516143) (lf 202317119488048) (lf 14362574876)) (node (lf 4228128799) (lf 5167947789) (lf 3187075) (lf 14362869824)) (node (lf 8412526040113757855906) (lf 136903762026697) (lf 3522875) (lf 8412526040113757855906)) (node (lf 1482805) (lf 128108474179749) (lf 3457393) (lf 1482805)))) (node (node (node (lf 4630585349) (lf 16711688361) (lf 7047258153) (lf 3441023)) (node (lf 3557007381) (lf 46734412161093) (lf 17249018103) (lf 98967589650476)) (node (lf 53330676293661) (lf 6510223377) (lf 3326223) (lf 13422420040)) (node (lf 15637749925) (lf 68725718556749) (lf 3162443) (lf 15637749925))) (node (node (lf 1237127) (lf 16980074669) (lf 7315742821) (lf 1597575)) (node (lf 2080563219) (lf 125908377182341) (lf 8255135803) (lf 13087703092)) (node (lf 1351717) (lf 12544182333624451366932) (lf 3522845) (lf 2031823)) (node (lf 3154468903) (lf 12986944728738600517664) (lf 3277149) (lf 3154468903))) (node (node (lf 42334217805837) (lf 4362592315) (lf 130307900350637) (lf 16912449543)) (node (lf 50031738724379) (lf 7969930299079227113608) (lf 25636585566) (lf 116560715481146)) (node (lf 88255274378863047984037892) (lf 1777753) (lf 3391797) (lf 16913465468)) (node (lf 1466419) (lf 15772442787) (lf 3539301) (lf 1466419))) (node (node (lf 11879587985) (lf 175926223028272) (lf 1007667) (lf 138548935098396)) (node (lf 6375596055) (lf 15906513101) (lf 3260675) (lf 138551351017536)) (node (lf 1368103) (lf 6241869851) (lf 3440961) (lf 1368103)) (node (lf 1387137825643986964) (lf 1044961022799544484) (lf 3359091) (lf 1387137825643986964))))) (node (node (node (node (lf 1106053) (lf 1482901) (lf 196819561496614) (lf 3219847)) (node (lf 12013707411) (lf 1581217) (lf 2056439) (lf 11274838056)) (node (lf 14966579351) (lf 647239) (lf 3449251) (lf 14228676692)) (node (lf 335911) (lf 53332555817045) (lf 3178821) (lf 335911))) (node (node (lf 10000343173) (lf 11584834533905444192282) (lf 128108474212521) (lf 11274616839)) (node (lf 29139004465157) (lf 55531042086981) (lf 16712016089) (lf 109962706092076)) (node (lf 87046201075363972919820304) (lf 6107603027) (lf 3424537) (lf 125357748158536)) (node (lf 58827831877675) (lf 1826911) (lf 3342667) (lf 58827831877675))) (node (node (lf 4899020805) (lf 16980123821) (lf 68726792478765) (lf 1695879)) (node (lf 1543675913) (lf 12027628456416746422278) (lf 16846119099) (lf 14362771508)) (node (lf 55528357404707) (lf 118761551708356) (lf 3375401) (lf 16644735060)) (node (lf 35737416605737) (lf 1013431976446263456) (lf 3375457) (lf 35737416605737))) (node (node (lf 1302663) (lf 4362592303) (lf 139104127393965) (lf 102265050841116)) (node (lf 1286173) (lf 1679555) (lf 141304224751841) (lf 138550948364346)) (node (lf 125905692598437) (lf 123709622509781) (lf 3359031) (lf 125905692598437)) (node (lf 483379) (lf 13134568226422340206660) (lf 3506535) (lf 483379)))) (node (node (node (lf 1204359) (lf 170428463464486) (lf 860261) (lf 3441021)) (node (lf 7748434236364146507923) (lf 680003) (lf 2056419) (lf 13892911144)) (node (lf 4362346527) (lf 1827023) (lf 3547567) (lf 15033983072)) (node (lf 1384489) (lf 68725718605853) (lf 3342663) (lf 1384489))) (node (node (lf 13221666949) (lf 12953542829) (lf 1925227) (lf 12080021511)) (node (lf 117108525670533) (lf 125907840344261) (lf 8389615723) (lf 123156845821996)) (node (lf 1008911880453062800) (lf 14295916691) (lf 3162395) (lf 14228774996)) (node (lf 1417261) (lf 123710025195735) (lf 3391829) (lf 1417261))) (node (node (lf 4899282953) (lf 16980025501) (lf 8389501005) (lf 1753223)) (node (lf 1261056276323024916) (lf 57729796874309) (lf 208915598884956) (lf 138550545711156)) (node (lf 55528357437477) (lf 118761551593620) (lf 3506473) (lf 2031830)) (node (lf 4362477613) (lf 827491) (lf 3514795) (lf 4362477613))) (node (node (lf 1140957193) (lf 516155) (lf 202317388120112) (lf 109961632350236)) (node (lf 10537361557) (lf 1053962173398220994) (lf 141304157438144) (lf 12885549120)) (node (lf 125905692565637) (lf 136903762043081) (lf 3506487) (lf 125905692565637)) (node (lf 12550824099) (lf 130307766132963) (lf 3375473) (lf 12550824099)))) (node (node (node (lf 1597603) (lf 12953493673) (lf 860201) (lf 3359103)) (node (lf 29139004465171) (lf 1728707) (lf 1728691) (lf 125355600674856)) (node (lf 4362346525) (lf 6510223433) (lf 3211535) (lf 2031811)) (node (lf 10920940892388331929608) (lf 68725987057741) (lf 3457353) (lf 10920940892388331929608))) (node (node (lf 319495) (lf 12550840477) (lf 15906726059) (lf 12885426183)) (node (lf 954862087519248530) (lf 125908377247941) (lf 1007707) (lf 102266661453876)) (node (lf 87650737709102135901454371) (lf 51132995510293) (lf 3326235) (lf 15034081376)) (node (lf 8707655931444491223180) (lf 53332690051105) (lf 3539285) (lf 8707655931444491223180))) (node (node (lf 756683911430455428) (lf 1135012671697289372) (lf 68726792429613) (lf 15301927012)) (node (lf 1269787) (lf 99135754527527676485861384) (lf 16980599021) (lf 109963645616186)) (node (lf 29140078338053) (lf 9076770979996205891734) (lf 3457325) (lf 138553498501216)) (node (lf 3288670225) (lf 811043) (lf 3424613) (lf 3288670225))) (node (node (lf 3288604689) (lf 516127) (lf 1657384043480219696) (lf 123155772080156)) (node (lf 6375612447) (lf 7315628109) (lf 3195139) (lf 123158187999296)) (node (lf 8412526037914533249156) (lf 136904298930377) (lf 3350935) (lf 8412526037914533249156)) (node (lf 1387137825643986964) (lf 130307497435301) (lf 3482023) (lf 1387137825643986964)))) (node (node (node (lf 2483134469) (lf 12886376616) (lf 57731139051561) (lf 3473791)) (node (lf 5704491029) (lf 42336097181701) (lf 16712130793) (lf 102266124582956)) (node (lf 4362346513) (lf 101553310987325458780586000) (lf 3358995) (lf 13893173320)) (node (lf 1400875) (lf 51132995575837) (lf 3195211) (lf 1400875))) (node (node (lf 1630343) (lf 16980074653) (lf 8389501035) (lf 13422362631)) (node (lf 188435) (lf 7822338331541218279556) (lf 16980599019) (lf 109963242962996)) (node (lf 24741763391523) (lf 12544200348022960848916) (lf 3440927) (lf 16912449615)) (node (lf 26941189365801) (lf 12986944728738332016672) (lf 3211615) (lf 26941189365801))) (node (node (lf 9961593105864873607174) (lf 4362592315) (lf 139104127639725) (lf 16912539772)) (node (lf 10404224882845128286226) (lf 8560262138234951729288) (lf 25636585534) (lf 14362820666)) (node (lf 95119098552483) (lf 53332287332425) (lf 3424565) (lf 95119098552483)) (node (lf 434227) (lf 1053967672365564066) (lf 3359079) (lf 434227))) (node (node (lf 1204243) (lf 175926223028256) (lf 811091) (lf 94569274638376)) (node (lf 6375858207) (lf 15906480325) (lf 3285391) (lf 13422362691)) (node (lf 2751782947) (lf 6376087579) (lf 3473729) (lf 2751782947)) (node (lf 1387137825643986964) (lf 1062975421309026468) (lf 3391859) (lf 1387137825643986964))))) (node (node (node (node (lf 1204357) (lf 12148056213) (lf 1612345847780524070) (lf 3375485)) (node (lf 14161191059) (lf 2105537) (lf 2023651) (lf 13087604776)) (node (lf 14966841503) (lf 778319) (lf 3457285) (lf 1753155)) (node (lf 3154436131) (lf 68725987057755) (lf 3227973) (lf 3154436131))) (node (node (lf 11074084997) (lf 11585104751532957909034) (lf 136904835670185) (lf 11275395112)) (node (lf 46732801187861) (lf 55531042021381) (lf 1153058410315186392) (lf 13892943916)) (node (lf 123708011454621) (lf 5704933395) (lf 3473689) (lf 16644636744)) (node (lf 10994736874783114616866) (lf 6510338139) (lf 3178833) (lf 10994736874783114616866))) (node (node (lf 2751602697) (lf 16980123805) (lf 8389501029) (lf 14227767303)) (node (lf 2214780937) (lf 927851487757353094) (lf 2072701) (lf 123157382692916)) (node (lf 55528894275619) (lf 118761551708308) (lf 3408169) (lf 138552693194836)) (node (lf 26941055115281) (lf 1153045214564909216) (lf 3408225) (lf 26941055115281))) (node (node (lf 1433735) (lf 4362592287) (lf 1067481769849749676) (lf 105563585773596)) (node (lf 10477894764999764770828) (lf 1794253) (lf 141304224751809) (lf 12885450816)) (node (lf 125906229469349) (lf 119311441764553) (lf 3408183) (lf 125906229469349)) (node (lf 417827) (lf 13134568226422340206628) (lf 3539303) (lf 417827)))) (node (node (node (lf 1335431) (lf 170428463464470) (lf 7047258185) (lf 3473789)) (node (lf 1220629) (lf 811075) (lf 2056403) (lf 116559507521576)) (node (lf 6509830175) (lf 1712209) (lf 3178761) (lf 15301640259)) (node (lf 10920688686960707141640) (lf 53332555767885) (lf 3375433) (lf 10920688686960707141640))) (node (node (lf 13221798021) (lf 12953542813) (lf 7315742763) (lf 12080701492)) (node (lf 117110136348821) (lf 125908377215173) (lf 8389615707) (lf 125355869110316)) (node (lf 1335331) (lf 14698602707) (lf 3195163) (lf 1753167)) (node (lf 11068532859376786292772) (lf 1008928926708908190) (lf 3424597) (lf 11068532859376786292772))) (node (node (lf 79791760605864921497911300) (lf 16979959965) (lf 8389500973) (lf 15033171975)) (node (lf 1261056275651919880) (lf 44535120437257) (lf 1711436586065690716) (lf 105565599039546)) (node (lf 29139809902597) (lf 9076798002144061571270) (lf 3522857) (lf 16913186940)) (node (lf 3288702993) (lf 7181475939) (lf 3539297) (lf 3288702993))) (node (node (lf 2214731785) (lf 4228341807) (lf 1657384043480219696) (lf 13892812828)) (node (lf 10805813397) (lf 1679437) (lf 141303889002688) (lf 13893107776)) (node (lf 125906229436549) (lf 123709622493385) (lf 3522871) (lf 125906229436549)) (node (lf 12550824083) (lf 125909316706469) (lf 3408241) (lf 12550824083)))) (node (node (node (lf 873787397950718084) (lf 16711688373) (lf 7047028777) (lf 3383707)) (node (lf 46732801122323) (lf 1859779) (lf 1126035161941164210) (lf 16644374568)) (node (lf 6509830173) (lf 53331750363153) (lf 3244303) (lf 16912449603)) (node (lf 10920940892388331913224) (lf 53332555702301) (lf 3490121) (lf 10920940892388331913224))) (node (node (lf 581639) (lf 16980074677) (lf 15772442795) (lf 12886007872)) (node (lf 954862087519248516) (lf 117111747289221) (lf 1007675) (lf 105565196386356)) (node (lf 11476967587) (lf 12544200349672429731908) (lf 3391773) (lf 15301640271)) (node (lf 3288719399) (lf 12986944728738600517712) (lf 3359067) (lf 3288719399))) (node (node (lf 24740957921293) (lf 1135012671294636188) (lf 59930162339885) (lf 2031623)) (node (lf 32437673631771) (lf 128107132035269) (lf 17249050861) (lf 12482895930)) (node (lf 55528894341157) (lf 9076798002144061472918) (lf 3178801) (lf 16644866148)) (node (lf 4362477585) (lf 15772459235) (lf 3457381) (lf 4362477585))) (node (node (lf 5436219409) (lf 1581121) (lf 1007715) (lf 125354795368476)) (node (lf 6375596059) (lf 7315496973) (lf 3227907) (lf 125357211287616)) (node (lf 8412526040113556504708) (lf 1794139) (lf 3375425) (lf 8412526040113556504708)) (node (lf 169328347856932) (lf 1062977070778040516) (lf 3506545) (lf 169328347856932)))) (node (node (node (lf 4630618117) (lf 16644473000) (lf 7047028777) (lf 3539327)) (node (lf 3556941829) (lf 55531042054213) (lf 141303956185305) (lf 105564659515436)) (node (lf 6509830161) (lf 123709085556937) (lf 3490067) (lf 116561655005256)) (node (lf 32438747504683) (lf 68725718556701) (lf 3244363) (lf 32438747504683))) (node (node (lf 1122313) (lf 12953493677) (lf 7315742765) (lf 13422878792)) (node (lf 253975) (lf 8412634141899923931268) (lf 16980599003) (lf 12080242740)) (node (lf 29139809902627) (lf 12544200349672429617172) (lf 3178785) (lf 14363033684)) (node (lf 3288719405) (lf 12986944727638820388896) (lf 3244383) (lf 3288719405))) (node (node (lf 1187975) (lf 4362592303) (lf 139104127590605) (lf 92369446043676)) (node (lf 10404368998033204142098) (lf 8560262142083443769480) (lf 210014908956734) (lf 123157785346106)) (node (lf 125905424130211) (lf 6510288981) (lf 3473717) (lf 125905424130211)) (node (lf 3959857203) (lf 1876069) (lf 3408231) (lf 3959857203))) (node (node (lf 82814444134824463330082835) (lf 1441187619047604256) (lf 811059) (lf 98967321215016)) (node (lf 86441664369572614550798358) (lf 13758931085) (lf 3326211) (lf 13423370312)) (node (lf 2751782947) (lf 8255135771) (lf 3506497) (lf 2751782947)) (node (lf 169328347742228) (lf 1062977070777794724) (lf 3252619) (lf 169328347742228))))) (node (node (node (node (lf 1335429) (lf 12148056213) (lf 196819561267238) (lf 3391869)) (node (lf 10403111059) (lf 565315) (lf 2023635) (lf 109962437656616)) (node (lf 1318945) (lf 1712335) (lf 3482023) (lf 1753283)) (node (lf 319523) (lf 68725718605909) (lf 3211591) (lf 319523))) (node (node (lf 13221601413) (lf 11585104751532957909018) (lf 128108407095464) (lf 11543085063)) (node (lf 117108525670547) (lf 97926681079912863791333380) (lf 2056315) (lf 116559775957036)) (node (lf 864779649745649808) (lf 14430150867) (lf 3490073) (lf 138551887888456)) (node (lf 129205167022243) (lf 6510338079) (lf 3342673) (lf 129205167022243))) (node (node (lf 4899086345) (lf 12148121757) (lf 7315693645) (lf 14228185172)) (node (lf 5972959255) (lf 963883583311200390) (lf 1711436586065690716) (lf 125356405981236)) (node (lf 29140078370853) (lf 972894631594852500) (lf 3424553) (lf 15034138720)) (node (lf 3288703017) (lf 1153045214162190496) (lf 3440993) (lf 3288703017))) (node (node (lf 1695903) (lf 4228341807) (lf 1135037413930401964) (lf 10469531676)) (node (lf 10478164982626875818004) (lf 1925325) (lf 141304224555201) (lf 13087801408)) (node (lf 125905424130181) (lf 136903762043093) (lf 3424567) (lf 125905424130181)) (node (lf 417811) (lf 13134550210374361710628) (lf 3441003) (lf 417811)))) (node (node (node (lf 1335443) (lf 170427658059798) (lf 7047258153) (lf 3506557)) (node (lf 3556941843) (lf 1614019) (lf 2056371) (lf 14362673192)) (node (lf 53330676293663) (lf 5436448841) (lf 3211529) (lf 15302418532)) (node (lf 10920940892388331929636) (lf 68725987057749) (lf 3408201) (lf 10920940892388331929636))) (node (node (lf 73735) (lf 16980123835) (lf 13355992207901063921706) (lf 12482723847)) (node (lf 117110136283269) (lf 117111478853765) (lf 8389615675) (lf 16644407340)) (node (lf 2617548835) (lf 14430134419) (lf 3244315) (lf 1753295)) (node (lf 11068532859376786243596) (lf 1843297) (lf 3473749) (lf 11068532859376786243596))) (node (node (lf 110512261111941) (lf 864793395117523100) (lf 7315497005) (lf 15033491552)) (node (lf 1261056276323024904) (lf 99135754527523827993837576) (lf 208915598770268) (lf 12482797626)) (node (lf 55528894308389) (lf 8191327264458147414166) (lf 3309867) (lf 125359358771296)) (node (lf 35737416572945) (lf 6778806307) (lf 3375461) (lf 35737416572945))) (node (node (lf 3288473609) (lf 4228341791) (lf 202317387923504) (lf 116558702215196)) (node (lf 720662262378037388) (lf 6241755205) (lf 3162371) (lf 116561118134336)) (node (lf 6641602578041397330052) (lf 136904298930389) (lf 3359035) (lf 6641602578041397330052)) (node (lf 837768498751226002) (lf 130307766132933) (lf 3441009) (lf 837768498751226002)))) (node (node (node (lf 2483101701) (lf 16711590057) (lf 7047258185) (lf 3408255)) (node (lf 1946329093) (lf 1613893) (lf 16712130775) (lf 138549740404776)) (node (lf 53328528777233) (lf 5436416017) (lf 3260687) (lf 16913031292)) (node (lf 11342749833) (lf 68725987057693) (lf 3539273) (lf 11342749833))) (node (node (lf 1122439) (lf 12550774941) (lf 1941613) (lf 1105987)) (node (lf 1237015) (lf 125907840311429) (lf 8255266875) (lf 12080144436)) (node (lf 8338730055520019054755) (lf 12544200349672429731860) (lf 3490077) (lf 2031695)) (node (lf 4228259887) (lf 106389051217826615441096736) (lf 3178845) (lf 4228259887))) (node (node (lf 24740957888517) (lf 1564735) (lf 139104127639781) (lf 2031751)) (node (lf 32437539397651) (lf 8560262142083443769540) (lf 140754468946156) (lf 13893058618)) (node (lf 55528894275589) (lf 9076798001593970114710) (lf 3375413) (lf 138553766936676)) (node (lf 91880723694654925561987088) (lf 15369789603) (lf 3506533) (lf 91880723694654925561987088))) (node (node (lf 14026940553) (lf 1441187619047604256) (lf 1007699) (lf 16644276252)) (node (lf 4228112407) (lf 14027432133) (lf 3252619) (lf 16644571200)) (node (lf 8412526040113757855876) (lf 6376104027) (lf 3408193) (lf 8412526040113757855876)) (node (lf 169328347856916) (lf 1062977070778040484) (lf 3539313) (lf 169328347856916)))) (node (node (node (lf 4630814725) (lf 16644571304) (lf 136904835899593) (lf 10469212167)) (node (lf 5704425477) (lf 46734143692805) (lf 17249018089) (lf 11543273516)) (node (lf 6510092321) (lf 1008921229322190992) (lf 3375385) (lf 14362935368)) (node (lf 58827026571307) (lf 68725718491165) (lf 3260747) (lf 58827026571307))) (node (node (lf 40133315338245) (lf 16980123829) (lf 68726792478821) (lf 1695751)) (node (lf 86871553228934) (lf 8412670172895966150788) (lf 16980598971) (lf 13893009460)) (node (lf 55528088969251) (lf 119311307530437) (lf 3359011) (lf 123159530176596)) (node (lf 3288719401) (lf 141302345490593) (lf 3277151) (lf 3288719401))) (node (node (lf 1302673) (lf 4362592287) (lf 139104127590573) (lf 94568469331996)) (node (lf 10404369013426501148690) (lf 8560262142083443753096) (lf 25636356158) (lf 125356808634426)) (node (lf 125905692565667) (lf 5973385289) (lf 3506485) (lf 125905692565667)) (node (lf 3557187619) (lf 57731139018789) (lf 3424615) (lf 3557187619))) (node (node (lf 10134659219) (lf 1441187619047604256) (lf 679987) (lf 102265856147496)) (node (lf 14966595743) (lf 1695823) (lf 3350935) (lf 1695811)) (node (lf 3154452519) (lf 104576584825608357357961242) (lf 3522881) (lf 3154452519)) (node (lf 12148170901) (lf 6644359207) (lf 3449251) (lf 12148170901))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1414010400189f2000227ec4fd00011f6e3f387da90e700c4439485b883a216a430c28d10f520261ad88608eff103c3bf450d805e14323f4c49711210ea60f18808854f0a1c153431f860a0ea2026c02f00990b0e01a82c286370c0418d429185221fa215dc28f0575014e01b8052860f0c1c18f40bf807202fa1d6c30b07590af614782bc87b70a541ed42c785220b1a162c2910589021e01c808691630f2c20145178a2e016a095c39d025522be0f081df029a13da279c4f3000122b60c181908bf31dac1f445718b0215c22b7c6150add14be30a85f889eb037400084f50a5d22ae26c87e387460d3229ec7e303ed01a636b80688a23016c28886010a7904ae052812a86ab060c203434f869e121c1aa48a98952132a28bc5e90a2d229e0a786ac914b076c41b45618b02076c2b081f6857f0a3c15f41018c2a0402451c1f90a92063a450c43707f9227e0aa81470d2522760ed879491370c4c239412b825607da2adc0b706a101a631880688257156c09584ca913302dc1d183508ab30e8c2ad855909b1225e0b383f6912b12a426e44ef8c0213bc00045858bfa1612449c1b508d50cb61a98355065a0eb2448c36906a1223e0fb888d8f320cda2d1c5a305c1222e1ae80a11109222641d8280910f0f2c207882d10b20f92442c0d10f3607da441c1db041d22061938365068921fe1b6834a90fb171c1de45d58baa0f9243dc3d107a61d9243cc38f066d21de23b833690eb076c0fa4873817a02ec3b745ab829e1ff2167c5ab059e18242c74833853a20ca438c1f90fc711fc19b45498fc615222aac42107f1075e0eb855500b521be2ea83e28fdb04541de45d58fda1752291c5230bfe171c436c36110bd21161b0884490d7111426445298bfe148a285c50b0a51144e289805a90d31e6c068486787961002432c48d078e0bdc1a148638af2159c41b45078a0e15222a3c5ff0a8d218604d88448ee70c4c08f82d304fe1dcc2c8485f86260ef22cec59d05c12176089827a90b70744025819501a215242f9852490b317442a24857853a105c1f4485582f2063a429c0a50722213a428c3e708f60ce2427c35b053a0cf2422c11510892136241884b86e6212620f84a4908f0d7c422c04b01a1210e0508338908311741fb459f85660fea0a4c149032913ee17084fb0b3d149e2e58526907f122c26b483d85620fe241dc7730a4520e620e831305a120de0c1820a906b1024419c3cb07c520c63c18278905f0f9423a84c8905b103c0c1818e905711e43e7477983b61de2414c183082a0642413c36f069505de05081fc82e305c40038176904b0acc1a1482382ce0ae41fc482187560cb41a6481f84c209e240ec78b102d184e19483428b33184c30a855689e313c42cc82e0903707740fa481987960f9240bc4a9099120563c584c8825717fc305412984c2104c3b0405f8252017c095406d80de01b413f481381420d7c0fb847f0671204625a8224901f11d423c83e7101b1db40fa480b8c1616b62ff85ac901309ac106459b88f2132a29bc59b05c114262848536900f0c9c1a24805855a0d2a401c491068920063d786048f8b0e3c1de45db8f8a176a3ffc79906711ff60ed81f88ff71f6414047f987ce1754283855d03f914d622f83f6824f182429a40ff87820f1c07f81268fef0bec26b47f5850207ce2bb81db03e50b763f082db05ba0aac18f47f38952114c26447f1895e132a3f4c497058d1f6e3f487da8fdf12141fb47ed8be618323f5c2ad07f11fa616e82db05520c7a3f3c28f05220b6a3f2c76d07cd1f8e283855c8fc30c1c18482dc8a73142c29c45538be6154a3efc47307d217b42e8c6090ba11f7619483448fb70b7416d82f7057d14b6301852c8aa318242a847d98ec615da381c70300291f5e323872b00d1174e2ff85d28da31b4431880148fab1ad436584e50d911f4e37887d1847e1b0a3e7c7a104f11f3626c87cb8f5e170a3e4c0b70f86083a3e3c7750a851f1630a85ea8f87032c2b1c5630c2a147a3e0c05b05c2144c301859a8f7f15fc140433f89220cfc1fc477984c21de413c47bd8afa17262e585c88c0f181c30485c48f770c9c1a947b984c209ea3dbc7810bd91ed623584d90f671ebc2f547a189b61e8430945df8bfe177a2b6c50b0ad91ec621083f68f5f185430947ad8bbe15662ff86188203176c20140878202021c05f450182260a020f9c5010ab207ca3d5c3a309b11ea630c85678bfe159a3d3c32909291e960c184028f47047c13f47a18c2a15d23cfc50b0ac11e76193834c8f37156430485208f3316c42af45f98bf21202286c05b009a1444300850c8f2f100c23e820e8a33162c27fc05b09fe14623cac14703e91e4e0aa81f48f23053c0fa478f83ba13343c6c1f70f17140c30545b18a1216c23c4c1dd03ed1e1608f87848f0f1e0c13d478584f6132c3c1c5770f031824303477f8796052c0c183e50806173c3bec6150bb51dee0e18277830609dc3bcc20b0eef15d43bac6150ac51dce2ff85788ee303a4073805701ae03543b7c00100b613cc301851289ef000427ac4f709e91db62ae876b8be617523b4c1db03ed15fe285857e8ecf18242d5476580020b8427a85fd0b39140e281855a8ec718242ac45558a2218042aa47618306100c23e820a8ebf0624201439586220e541de475d855a0d0a3adc1cb04f1) (ReplayFast.packedGroup 6 0x61431c81270d5e1a643ed865f06b21a141b586a8824f049c0c2419f874a1f02093c639033e049c3bd42cb8b7e0c7a093c7130e2e049c1b584f4824f0d6427a83690c8e1c0c38381150722026c068851f0a4214942948775024e1d9c28385c701d20cf41dc83bd00aa0a1c18282150d7618ac1654703822a0e4404d86330dca1bac374804b108a147c29085250a521dd409387670a0e171c074833d077a0154165c2cb0e061dc430ac2670c2913d637881bb842a1b0a0cfc3590386067c38887370dc219dc12c809b022609e42ba85790a52034443d80ca833f0d640cf836b0ce2070c04d8113050215d42bc852901a2032c36d87050e5a096443d419f83860d6434286630c3e199c3358259009609e42ba85790ade1ebc294867106d219cc08f8669019e024404f80bd03c612d4408822709ba06841bd84f4830b18e40c28863112206ec1af835d033e1dea385c013002217020cfc19f09de1be4274875289df139427186f2833f1c2c0cf87d309dd224633e868110fb085434a48638d5e1a643edc2150d3906ee0dd87db0ef520ee0ce876e8fb71c4c41d87d50fb6085437c47db89ca138c37286eb0cca1bcc04d8391022a218c43e841f0fb6112437a487d84d600f416f877510f60ea216fc5a90b860cf41de8297061a0b7a43dc0450082078c3ba820b0c2a05ec439486384d6078c06886e70a3d20ee41d870a8eff11243bf483b833e1f4a3f3c14b10311f6e0e387e68fa721240e387d30fce08543ed86c68fcf1bd43edc14b110d1f4e22486f5047e1b1a0ddc1bb0ef71bdc3ac823f0d911c6614f833c83771c4c0dd87178cc2085433247138d9a1c3e10a86b2837706ec385c6f90d43085436541bb8d4206ea383c04b09dd1a8604d84e509c61ba43798391022a2114111c3130a5221f20ddc09b033e1294277804b044604540888647078e06ec066851f0eea0ea2180c1c708e506ee1868409037609ac18043158a8e17ba0ddc04b0a86163438182d105a60a24181829f10e605fc0dd81928603078c3734223833e13bc02584a50812026c068851f0a42149429487750ade1d9c28385c70d42191c1c883bd067a0c5414f87030752026c1c8833d050e0ef418080310e0e099c111470382f604ec0c846a18136012c06885250a0a147c3ba8409078e0c34169829f0752141402582d106060a24283864f04ce08240c98191038a04ec439464f83c620da323c6c50c43085437944ef8dd2085435d419f892e1f4a0c2c639030a1c0c0cf867b0cfe1a5c34a825910ba0d7c1ae857b0d0e1a3c348851b092e138c2528849078e1024349830d0892072c239419f89de070c089835f06ba0a042bc85470c421b8437186d30db61b7424b84e310921b7c0a5882c830b1a8438182c9033e19ec33f86890c461a0c34b869503c6096442e809b022615d42bb85790af61dd42b781270ece1744294851b0196034434780bd092e191c32782230a1a0614105464f80ae005c00c80e907221a4427184a51092102442886928c8f072402a807101d20e4434884e3094a212420486470d25067e0cf84ef8d3611060f1825910c621720cfc2610136044c0e182810af214a406580d1008a010401785770ece15442ba87750c42067c0f2864e833f1b5436780bb0386026c164887309ee13bc0bf8583041611fc19b833907360e24153859d0296067c22081ac8e0f026c1c883bd067a0c0414388728d431a84381c65f0cc619740e181e304b21bf643182788dcf1dd441b46b987f20fdc17d82ba8d431a1433d867f0d12188c341868703c6096442e809b022615d42bb85790ade1d9c29480cb01a2010c023822306fb068440842238176026c0f184fd10e60674111822506fa11dc25b83370736168a342c09b022619a633482590d361b4c0e1804b050220ec068466984f615d42bc87750a52032c06880410096011437d87190da618540f188730c9f05ec1054647889211ca31cc6d90d8218e43a146438296065231cc6a70c721a32310c1e30c4118e633781e3042a1bbc310c25902261dea30ac1e302fe082a304c48d0689180e0e0843b0f8118060ed85e903ee17fe3b185648bfb0b141a745fb87aa12522f9c1df03c213da2f8c4450d2517a60ed820c8bcf076c1054541802217820acc4ef09ee15042ce845102b10b7616e87da802b193c00a45cb8cb6172a2e0c6570b8116d631a85b48b4318b42d045e18c8e1c0a2cac64b0b29164e31085928b23194c2c845898c4a16222c0c6290b0115ce31e857285d7190c175429186120a42163c309058d0b1618482c485870c0c14482c285d718e4175401380260baa004c00905d5004600882ea802b1c2c00a45cb8e2e00522e0c713002916d637380148b431ae400a45958e0e00522c9c6690029164638780148b131a1400a45818d4200522b9c6fd00290a4e149801485c70b8c00a428f851e005214ac295002913f62b984fc8a6715cc29942e18b820b82000c5e9000115362fe85888a6f180c29b44f38c0613ca295c6010a5514fe2c0854c8a7717fc2c844818c12120227cc5cb09f114762e58594804317cc010451b8be617c228ac5f30bc114162f9859286ff18541bf41338c2a04ca03ec61500f912062fd8480885f179c217437f8b6a0dfa170c5a105c104ce29f813281fb14ec07e407d8a3601f227cc51d00f9016e28a805a8043)) (q (ReplayFast.packedGroup 6 0x142c2e380cb076e02dc1d1834f0e9925f623d88fa92f7060c41b8407012f14542b440418082025c068497988f2136a0d3c1a7026d07960f281e709e5258615683f909220d1a481c31306be012c2228961053a11d41f1890305a525de40b87b708d525d612f825d0a2525ce02589718306064a4b7c5290b8d25b63ca81470aba141c414496b8ed6183426449698992259e3db846892cb11140a7878b89921e2c0fa48d3859a1e2c3f845a3892e234a216c225044e10b406e85330b45211e04d8113108d257e274884a8f9b1f341da42cf86ba0e3c4af84c685170d7c144828b050e1adc167884292c714142d7450183a214023e2c35d063204743e2496186ba111420c804b053a0e3c18984c705a614ec305478586ba21e2134c38f0f09099e134826700b5257e30585ad06792576192833892b70e8c44a494983c602f44a449598a6e255e49c84da92ab03cc05e80ca90a317443b382a502a221424a9c513027a13ca0e7c1cf02360a021ccc39912a3112c26345a58b4a0c6a48ac915125e1f024a7c1cb0cf5052602380d0827704ec27b8041029104ee09d817b031d253608d805a852b0f5c14a494b87ae0fea0cac04102a206524a4c269041916de223843907c2168c27e832501220ce21d0c5b70741251e3d783c5128b0e8c26e4943823e09ea4a0c25b127f074413c41858e56061249ec4bb097a237249dc04502220342086c1c703a21a7207ec93910e6144c1d3810d01f924e613982710a2524de1218177028e1a6a08bc117077924d608c827a8a23144419b82ef0b7124ce1e9840492630a4c14a849485df0cdc17783388b7313ec2dc83a086ff0c8c06c83890a220dfa497c28b050e0ce2288c32306ee0cda166c0a10f1103ce07880f309b9048e2888122851b0c1426c426d85160a342974259896a09b426d4127824e19fc34686970d2a24cc12c892f096a24d449b82cd10ba15d42bb87750f5e1d9c1d484dd016e1a3c1d18497126124de125865c923f1a2c48f493584ea086a499c67f0d02085425a826b0d1a078c33e80a111ca07da498c351078a0c8447d8690925f139427186810d2224b608f892b84b224a645f827a924f028448c4925886e135a491c359067a1a3c1b483910d212486223859c923f002400980110b11226e20e889a923b10e41e683e487070c8c1c183368f6b104c3da47b38f6611aa01ec03d01a1061600481849237096c42e40b987ce17642eb879f0b6207e423f884280b3051c0bb855d0aa6157c0e281af035a016402b80b889f310dc23540b9814207740d0819d034616742d184f709fe0c9406b80b909f1237637688dc92331e243b18577122f096c13d45938012164a453c147114d2456018802f0199244e2a481949223051c477490f8fb209ea486c5750f5e137a485c5150ab924260a387f4920f098c132805a920b0f2c20783e49203026c1c889011011240e2e8858e920314843b3884e91ff117422b88e18d7e238247ec11f022619ca199c1d1023e0ccc13f48b78b920ee22fac31308e217dc2f785f50a1622da47dc35d01360e4419b43338afa17242bc853b0a520cca47bc1d111ed1f7e0e3844906261f7a47cc383071a168a47bc81b0ec615dc12d82788f9f12d412d87ce909b17442f6846a824f049c46c86e28dcf02840fc864f8aba141c31cc04b105108261b58848831b09ac3274127824e236436686e10db2090c389869b03b602840a381f90abe157429385090b92141c28d86e709ca090c34d86d50c5e09cc13882450cc608240c686dc88e7002431c418d838e11cc21b844909ae1b7c241884d031a1b4c025835f019911ce0e386db092e0da425283c708120c34239420986ba23c408a83910a2e032c1dc80e70a6202ec1d280de831b082436d818d031e012c20488c90da51b9e121869b028e076c05081f90dce155a385c0090e1523d62ff81f891e70e941d387c091e3011408e80d091df012c20e819491db0344065804510e523ae020819091d30c9405d807c838b071402a81ae91cf0a7c01048e5916a155a45cc0091171238e192833691c3004c00880090b41237e1b586e891bb004c00880090b69236e29f859691b309ac0f184b511aa20da46bc17f041623563d484da824f233c09348d386d21292468c7630aee207a3dcc5770f71233e13a88cd83e2086a465c0a103ed049e093887b0dc523261b584a48ee7012c0e8841d0ee511063a983690e99049e093824d08811c0e08f870290f721ec2b386191175231e18887c0918b0c2c184834d0e5d110622081269187068c3b248b38ee22242093c8b3024d23061b586da917f15d445ec7af11750cce08f83329177096438348b98022004c2c048b78a76172419948b58f5e136a342c2610d090cce1ae804b083a0c4c42382d306660ef2459c2750496086a448c1c304f121ee0f18261106d088e08a839106ba088c40447c7906e1f1c0c7486386d61b0a3e9c2590ef721743b8c5750e2f1ebc383c4b509b51106220866302261c0e13081d10d0b09fc2ba86478eea1df4094463980260044368444188821984124867884ef074413b4593802600442c9454180960d8441c418580261502093c639030a049c33e867f0cba1a5416684f5842a1a02166c09b06b20964089885d0aee15e42be87670a521724068868f06d60da4343869107220ef4166833c824f) (ReplayFast.packedGroup 6 0x1b6c15281ee816702cc00280b48a97028438742a58e1e0a9404680a10db20af61b38806854b0af420481830a961b4c20f86df07960a942d5454b80c21b7415e81db08121b3c36a81f703b60d840c1804b07e2155c2af855d0eea149c283883711e220a40c9813d029a06dc43942bd89ca0af4219c6db0863125c46442bd89ca1b6c15e84970db20d9c25242bd8da6086433f804b0306018436e8361042a1acc0ed82bd01420fc421885271012091433144318096060c0ed86cf0daa15ac2a58837032620a40db813d029a074c43943f1841e158c06642bd8432104c33f41ef843219fa076c1db03dd01860308219042a19fc35981db04861a6c07686d3009625b2076c4e301da1b7c20f85a281db018410a86b3043219fc12184e3057a1b6449b855d0ed6168c34d844901d90b560e388ee857b0dbc27181b3094a102403082430d3609d438982190cfe051c0ed82450cc6026415ac1c703df060c45141b3892e1b6a030c4e300c2168a07fc0a10c0101e62a488ee80c3018431884a3093601e43ff841f058a208436d40798d9a1b7c03c86d901fe092448086b281ff01e436c86df00c210dc366869b01da17643cf81b30d66085c07f867e8367055443a40ed8d36102441a829d0da610943f3867e80f31b7c24d84a30812018421b86d701da01e410b84250d66076c1e581b3052e0bec15e83e3000a001c01585d903de200c3cf87a703ea11cc0aa845b0d3506ce1a183270db501e633f80610dbe10dc366807904921a6c07fc14b0386221a076c6d7091a12f425d834305f611ca03cc67f0dbe1acc0a784a30812018421b86d700f203b4231845b049a11cc331832901320d0c0fe82970bf21572076c6df0d66053c251840900c210dc36684e30d36093c0e180ff01da0f1c2328433086206cc4138343011a029c055849303fa1b442ae81370a0e21520d9c409052e0b541f486d30bb206a629f88ee81db018421b86cd020e03b4413829707d21efc2ec40ff89c60bec17c882701da0f1a03cc1b102e1018627186d707e2218436c836f09ae123424184bd097618241a184a508e6080c15a82fd05ee219407680ff0162093c0308079001e06a40d9819902e521861f886df0d9a218448086b3042e092433f89538efe1a6a49dc14f03a2076c46881f48173028405c4901920219fc21286d303b60d7c14e88cb04be157c30b82610b62136c23b8842920310241e5814f014207f42ae85030ed615e41f284490d360934280866290c3138c2d1482d8a5e155a1f8c4e307e21b64416867f0842168e2d186da87e3138c41f836f09ae1234241886106860fc425246fd83a2098437e482d8316138c41f86cd105a1b4c20f83f710b7080410d482d8662062c262835f105a198c125824d0d661a6c050814710b6041c093482d83a2044c41648fb883e0fd245bc11f03a2012c189841d01a2149428d8470812f104c0c1820f012e100a455c4e30b4522263af887290c31b5c25e84bb0ffe167c239484f864e22aa423c2170d6520b644488469027085c33f477386c21dca3ffc6d708ae117423947c9842a1b32350c0b7074617f2323c35d03b6028443c85a78f3207da287c51b0af511b624b83670f390ede2798587058501c604e807101a214843b1876703f2007c421419582ae07e2038c01700320652026c11f017613cc28783b704fe15e42be85290b9203441dd8071062601321dbc1b503aa21ca1c4c49706ce1e741d180cb12de0eea064c65b01360edc0648697084a108439382c50eae0d7c14e874d06d2125c1c483a308da0d4c05b821704321b2c37c82610c0111b61908339043216a437c84278f5e098426f4389892e0da41a6834f064202dc19c8217043216a436586f90eea0c6e0ed82610419097e3b18767102503261db84090cb603243ab841f0e4e0b1412f85270b62211c37c86a100960d7c04d873b0cb2033405b874d06d2125c1a983210306076c05d8843066e0bbc14f838910c207dc152c90b0805097e0648757083e1c9c204856b0a96097c025873b0e2a19644b981d3037e060c0ed820f105202f405d814d12a5097e2a580c90eae107c393804b08121a8437c81d112e102e60a780b908fa11ec0cac7ff03f103261ee818b076e026c20483cb084e060c06486f9080617943cf85ab0d4103260c182c9032a0a8c15283cb075e026c39d87150cb2044c0e887c9027e0f8412f831b0c8e150c064819284bf07440c1851f0a4a1dd43be85070ebe064c0228873041e08440f2825f0a250c6e476893b01961d7c05d877d09fa17ac2d3831b08d91f260e88183079620b40808542832b0f2c04d87c9032a1be4350814f0ff106561e5873b0e2a19640e881830c8e150c0c981950193032402284030bca15b4107821103ca25d23e4c3cb01361cec38a865901721a8437c811303a20f2c04d8183109e0cf41c487c908052146161854d0b391f262f285dd0a7e1744428818f07c604fc2db40b9829e02e228cc4030802060428c45e38a4e1724065889907710ede3a983b70eae107c210872704461a5a1dbc09b0ea604541c884a306ba102439d8659076e1a5c48083cb0306213c47d832108fe1d343e4849703060f2c1a9835105820e8c20288b70bc5213e0c185a90b661df4285875f080a032c49d80bd0a33146416143b786ba196c2128727058a0c4c42785b30b5a))) (q (q (ReplayFast.packedGroup 6 0x1b6c02581290d9a013437186cf0daa007c080835906ce0da436c86dd06261c3c10a86b30dce028409e814d07e218c43e2888910e61df40df85eb0ee518c62e185cd0efa142c47888888203060c36984150db6012c31882c502521b3408085430b52064c0c881d3037e1eb4387884e8f5b125c09486cd016e0d4c19087ad1191213e00f80968203007c0c186d3082a040200fc1830da6105436d804b0c620b1423e8475003e213c0c985430eea1ebc45b484f8c620b1436981830db611f423a801f118e1d9c1e9847b092e074c0df88c9041e159c30c88d1109e1b62468c47d0306083c2b3861907a611d4025862f0d9e1b541af83f110d2255a464c4970d9e1b5405b88730f761b641af809f053e0ce2463c1830aca185c45bc20f0f0b02dc2a5c7ab069d007e1e9847d0306105436d804b02521b3402686e30d9e1b541ac836706d21b6436e83130a9615942a2858f0b8a083c41b819303220b4c3e281b7003e21ca2a5c04d0dc611ec3b3854b0f091c3e0ed870e8f5b04f4387412984c2013437184a9116e136c3d68128916f013437184a911a908460c182108f9713743e583b891630c9c1b38497115f10cc1a2421189b61ea41084897815a0d12446c3670db521a6048809f09e5219e1c387c08f671ecc26d4865895a132a1c2c4cb09920bcc1c2859c90c309842f3482b8952259c26346fd84c21bf40e8882a90ab21a40fe4847811a0d1241ac1fd03ea02742f948218a26016c27985f3011e07da40cc445029e2062407c0a1101e1844305879f0b5a14f2407c0a10b36132c46587ff88ee223205cc29d01711fee0a783e9101e25aa3f3c419029e063a3e1c08d03f91dce20984708e0710ec25584c88da30c4c34dc41108d1181e21f88168b47258c169446f83ee22bc0fe44018f5a101a1dac4c70c0e0ed213bc40b10cd048620588b08233012c0ed818310520fc40a6813d10e502d61cb88a880e3205c130878680c30c4c1dd404d80c21b7405a86cd0232128409086db04c2013435982170cfe0ccc3b983610db20a5c45b8327011a0d1a026c1db03e2046405a86cd04c2018409086db0dba0c4c24c84a10c5e1b3c36a811f06c2086c0c5827708021b64237856b016e0d4c1a78321074601c41dd85c30b9a1dd43cf85e703f204bc026456b8f8617a2237c121059218c4162443386a60d34081807f017d100608c81210db60b2424c84a10c620b1441043898ad6250a13bc1190db6128404680a1100e1b62090c6db024209dc20586de84ef046405a86cd04ee19fc13080610dba047c10b86b30da6127c31786cf0daa0e240e581d503821a6c22f816307fa0a5c15686d901420d743fd85b30c3a0cf41c686848713046405a86cd04c2018436e811f042e1acc24c84a1093e18bc36786d5086609fc05b80bd0aea15ec3ba87af0a36179c26d84df031212c425983a307120d442378491065e10dc1fb889702ba1b4213bc413024302d436680610dba048435982170e0619fa090c0b50d9a098405a86cd02321b4c36d84010942018436e862f0daa076c13b810f02421ffc3f386190b46202626d84750a311ffe160897a84ef076c13b44018232128405a86cd00c21b7431786cf0daa047c13081db08021b641ae80a10ffe15d42bb85790eea1df43d787630a52179c2f4880903f2034405b812f002e0d3c1d1804c8fff098408f827f0eee07543ff4401823202d43668261093212841938821058220d430d851508020f2c3ae86de906b20242f2856d09be22642f44821864e0d4c2368103017e01fc1a248098582200e26d847508011ffe31786cf0daa1fec2e685f70c3a137c1d383a50ffe0ef426d846909620bcc47947ff871212c426d47fb83b61b3c36a879f0a1615b42f385e9030e21cc04e81f9002e03423f3c5670bbe04a23dfc7bd07751e4613f850f08dd19a625886688eef098c0e0827e8e2710e449046d7864e0d0a342c4db09be12c4479466989661f022d1c5e50bbe15b430c84db09be11e41d1820d0ac702dc1a743898632231a0f7c099108906ce0a789048233018436e81ef0da60c4c05a86cd0ac6072c34d81190cfe085c359811f06c2076c0d986d91196157c2e483bd0722093433141b3816a1b342b181cb0d36046433f82170d66018436e81ef0da60d8436d811f062606cc3188367049a198c16280990f7602dc1c44563823219fc42380610dba07bc3698313016a1b3408f85a30ac6102423845a3816a1b343df85f68ac71b6c24b80b50d9a018436e811f094a0d9c36c80a103b6168a219c27f0eee17a20f7c1190cfe1094219411980c21b7405a86cd03a207bc36c85630d66076c08c8663049a1a6c46887948bf30c4c20e84708233046405285a3850215ae3ec81f68ac715ac36f81ef0db202d436681d100c21b74125866307220464140857d0b92158c36982a586260a922b5c56b0d6609244a9456b816a24ec36641ef816a1b340e880610dba07bc36f895304920934359866308e604643fd447383b61e420f7c0b50d9a074403086dd03de093433181190d0907be2b580b50d9a074403086dd0dae135c24584bd097611cc40f82b30af60fd428d840903dd15ae05a86cd03a2018436e84370ffe0ca408f82810af6146c2b5837111361b4a2b5c3450eba023436983610cd1158e20f8432854b0d6c1de41ef883e1b4c1898470816b) (ReplayFast.packedGroup 6 0x19c4af472f80ce1eb2004c0670011004603380108027019c009432d80ce0cb2395c3a309bd00ae1a1802b06891bb63b583e28d7f0d943ae468b897612f4385430b811a0284185444188821d62185c74d057a1d12184c29d1085019e39c80670e5d02fe4c9827e80cf0c24185846d0e561a2c3768067017e1cca033c49706120c2c03340bf817e085c35f880b84c2076c05083888e37075414041178632045a37fc43b0fbd1a2e10c80be8c7f0c4c208838f105502fe05f868a899f0dc44b040bf817e1ce2107c44b073e133a094c129041d132622684c88beb060c09040a3814607f22d1c8d511490ece42c859c866711143c1432f8826071c2268976817f0cbc399872f017e1bb4184830b08da1cac1d9836b06661c6a1d9c49713210cbe184830b0e5e125c033c36900ce0d3205fc0bf130d0bfe14e8445066a202c26340bf865e02fc17f873306d21cba17fc27105fe012c38d836b0e5d0bfe0ed83590dfe0c2417f830b0e5e11b41b5872b0e360284373814d027a060c1f8887303a604742fa40bf909a231439780678612019c18580be865f0c24033830b0e5e125c197830906161cbc236872b0142125c1ac836b06d21c6c399804b132a033406880b706ae0c841d9861d0ada22921d9c313083a1bfc31f84df09b60ecc25883370b4616bc14c851b12aa17e24cac313083a1bfc31f851f0a4a1ebc282851b09be136c16985f909620a644aa49938a1e11c24c8c30900ce0c2c197c34d017f0d3c19780be931f051c0fe498d890a04da4acc1e312b1262e2e8840c9313053c0c84783903e1e0c40b4987842a1afa0f3c1e70176083a4c2c14f101a06ca426c4970e5d069e11d81a68f630f5c3d8446582ba056c23244679182055440641a7842e08dc365822d0df21ac40e5884d0eae0f5c0ae842107ee0fe417d8467034e05e43bc484d88922304205884c8f6305743d849839182174c2f7840b130311240e5846a90271b1c222884d102525fe3ec876892f70e3c3fc482f8aba140c3b5860b105d25d6050838f06ba131c308860b0f3e16b4438479b8f36032a4b9c60b08fa174c1f249718eea02dc18d47e38efa1ebc13b84d905821f8a44cc89909b9169627885a492db062c10e496b8952136a4b3c1d10cf9167e0af84610b3d258e0e8869092bf1164230801292b7104c20586928feb026408987f492b309ac105459b8ec61e042cd81f68147028c2f9495786e21d722dbc0a1032a16dc0fc48e381420cda048c09111c525560e981bf0fc1254e25983a509b112e614e84b891a70e3c469492f871e0cf2485c81d03f9033e08e8045019d240e3b387810edd23ce3b3887090b3053409e84f690af25e4105433384c20cca321c14b0836112442c88568837106c32148af864e22ba207c49709491016207840491d315b42ec44058796060c2d5890b0809214624883f48a2324bc28844b9829612e2419c41712050a2614488508cdb024441943d9864e19b20d3c3d9034d1f7e14689588a230c1428845f5883a17d2373c1db0dcd12e620e87de825300cc094437f89720dfa3f0c30511e50b763f082dc90a30c1442848198826206245cc18b024d1dce0df87729067079c474440d881a20ca0d3c1eb034d082624b82088d4b1a9445c470b8e721c2a148c03b05210b1e01d82c6858b00ec1624937882607440c748f583b6028447a820e9243121420f87ea921f0ab41a34905871e203a3fdc4450ff524063a183270e95234605585c090a30e9442848c988460fd2463c2430d4d16de0a285b68b47168c19a48c182aa1124409470790021c1a45bc4a909b110be0d1842e911b0ae441180ab09220d22444c44d102d1ede3db84c690f31bc40e586a890ef1bbc0e586a690cb09ac383484f868a0d0c054828e906f13bc3a948138796102c1f247f9888a12a426386050efa0482370c235047e1b8412d86f68fd3027402180d08cdb0d8c1a240b986be106c05c4173800a003c0b945938cda164a3e4c73908ae117438547b980960d8406847ad80220024058476f90ee131a19cc33908f60f8a2dbc3e10b6e0c8c19c476d87162192387c3450686023414b87f886f303a41bc80de8dc706d420146db828a055c2f984f30127024c0fb467f828a13da301c14f07d112ae00f86e0888715d44a140c58186031448781f6833f1e7c410404d8956110c264401f8c06007c33f804d0dc6067c35981db1196155c3d782190d9a1b66254826109b51b3e22288168c5f0e3c1ae880e8c071b6430186d90dba0dbc00f867f009a1b8c10c82170d9a1acc13081db0db60c9c423860103ee02dc2ab87e90f5e256a301c88d0db60c9c00f867f04321b3410b86b3023e1ee40ed876302010f260ea844b0c05067e00f8812825305fc0bd876e8207040c05f4101908e07da00fc01f1182104c09481010d6504a636d81290db20c9c42381290db21b6c24b81db003e060c02686e30e1e1b7c20f82ad116212a4160876d080e17942ee879f090207e41e4813907f104a636d849703b6007c09486cd009a1b8c31786cf0daa028438786df12be1b741ae84a90eda21e42d485b30b5a1dd43d7852f0a16182c41b895509b20f44478839904e2067a3b6c183064211ec04b8403016e177c1a886190f551c3e2d5876d10311b4e3ba877d041e1014318c0b705820d4a080c1290f91007e0c186d3082a)) (q (ReplayFast.packedGroup 6 0x11fc2db412f821604ba1cdc5f31042148438d4109814a1e8c2d9861d09b611e423b84b1096607dc281857904f209ec0ea81c102121f04151839b06751e8e2bf879f00e51c5e22284a9102e26cc30246ed842e0b7a0dac41103690b7e37e82df0dda233c33e46ed846a007c3e781cb049219ea2e6c23b0472197433d882b03961fd2297c1e304b612d442e85750eea1ebc29783a9016e266a2c9c49706a5161e22e86a48ac312ec25e85928ab722642ab452182162532286c2310cf50a1e143870d08321fea16fc2df04d1132e025819285bf09d437e821b0952098426d82df0c2e19743c088890793091c33d42ef89520e64130881f04ba09ec265870303aa042c43342df82260bba152c2bf05b106d64c08449131617b2036c235132d00f601e875104ea0cc400b803d00da1b12097c11b0a25043e45a8604804f009c15d403d84ea0cc400b803d025e06d408782170549043e130810e854b00f4134c6fd0d2d06d613086cb071e12a408f835d0f960e941d384eb036a1b2c25486bd0d6e18ac2e685c50afe1e043d183c9098d06d6365838f023e1b0c15281b50d760824363412f807a098409741b58952111426d8801098d04be3ac810f895209a2036c217025d00f6087803d042e01b4097c6fd0d21043e3a8806d807a01b411a892d003d01b601e824b0cee1b8404d8391126a15d42bb87af0ece06d201ec0170d8a143403682610cfa047c0878661007a1ef413d410f823e08ec405403d8722026c08f835d021e0ef4097885f0d860c6435d836b084a148428f803d05bd148635e86b70c561dd43d789b113520624105450d802e1b14130811f0d7a18ac404406d8d92005e03686f30dde005c1d9c35d120a1be20bbc425086103de36886e881970d74050838301220eca00bc1770ac201b437686f30dde08ec332855b072204541ae80a10a7a1bac29085c5019603441de80f7002e0c6418982710a19156e0a382390d3905de03686ef0de605dc1c886650ab615820bbc06d0de61584377835d014223cc37b85c502ee157c2d8833706421bc424b85870ab709ac2ad46ed84d61b322f1c18b0435158603686f30dde158436682cd0e2e155a2b0c561072208ec332456186ba028429e8617036a15842d945878cca04541de85e30626237a2adc23b0d9906d61ae81b480db156c036873f0e8a15ae13084a909fb1e844a142ef873a1bb2036c2610ab601b4050875300df12a4472876880db249c2ad80a109d618bc1ae811f0e2a1cec0ed856b00da18742bf879f0a1615b403787fc80db18bc0ed874d0142047c1ae856b017a02ec39d86590e2a01b43fe88e30eae06540a284f309ee13f42c3840b09b60bbc25884b30586167447c88030622170c1de48e38e76196438a82090e4e0bbe189841109b602fc23b84b1096607040ea87c1071a2424177406d8142047c1ae856b017a076c2af85b111c60e34036455b8ab61cfc493890d003e24b439f490d847609844de4809901224324dec66f126a15dc3b189bb81321da2404c4131011202e495801e8ab7249c405855a81bb0c8c19280dc8ab726ec11c824d0dba096c2ad49bb8d5626ec00f823b04c2156a4ddc2cd04b6140c2bc875a8ab719cc47e855a8f2302843b4427f85460cf20dac1b5066d04be1c68311077901be3bb827f01a2082c037812e876326a426f81c107621e424dcc53d0b8926de0468768936b15dc3b1887492ff0f541fb48f38ec623ca493c743124e1d44317875891c7238c0dac47709b501b613085570abe140c3ba87af0a4e15e410580d104fe06d403689a8924f1d0c3a8811f124e12ac4bf8391047619da4bfc7510e860d74050853d0aee09844a1495d83c225fa288c4df056311dc2588510825f005c0978872852b107c1fe83f705620a52450c2970272228204ac0950b4e257249bc183126d26ce13088b480e709e413d825d00e6042436d48038efa1ebc40146db8a26016c36d80a290ef1bbc11d824d003e21dc3e749b18f5e09844bc410f874e043a4bfc09512fd09f60e5885f0f7a09f24aec09512b90cce0e8833291331dd43d788990bd11a8635084dc935f22641d449ad8c3a136a4d5c7750f5e083435088948ee31dc449a49a98cd2136a430c1db0eea14bc43081890cd120260e883a704fe02fc2ba831306321df43d78808921b0744486827e934f12d44ac87a98f5213724d2c24b049a1a624bfc325111d158e16085628ab70294244c97f04f5076624481d90926156c1064787814a1da2376c787115116be2d784750dd905b60b681610b81268e3be87af080611d426c49a1855a108c16d47ad8c121eb24cfc2390d3122460a381f31121265e11886b08127265c0f080928b370e5c2cd499d8fb2245a4cdc32108ee25141ab4999923212aa29ec7630ece14f24cbc8590147028c0fa410f821e0ee2484c5ad0b8e217a3ecc7d91035070e0e18908900f02b4403416b857205ac1fd499582ce05742e0453582c614d212ec25d038209e24c9c4250589234605388d0932310cc1a34059838e01624c3c0110012004c00a495f801205ba159c2b905662316175801100260a3a417c82f03e9229e01c803b06a5116e22d891e86130d7c184484d811a0af23dfc11f0f7e09ea415c89f114e19ea3d6c34b07de135a081c10306991ce6248843707ed1cce156885112ad1afe19386be80cf) (ReplayFast.packedGroup 6 0x130600b86c088b7053c40d43ff86de24644ce808d08b620aa1f5c09910a90dee039873c85a3138c1b784d7094a117422b83eb0f5a1e9c39741c38132070a0f9c41706c2026442a81fd008e157c2ae85c90ed601841ca891d0fc106d60e581550fe9040611c86a8818b040432b8759095209840f980c50d9200f43a18901036a097627e8750836b076c1b18345135602340da40c5820209843ac84a903e603143a189010f42250c13d8751022619dc1b1889683e704043a541e5898217ea0acc15903e5072613182650fe6055430881c90afe1e7c14088350a4104be3b182d0820304bc080837b04ba108413a874d092e01cc3a2836703c90dee08080730e8a0ffc162837a87ff04043a6425d84d20406097825d02020ffc21082750ad60d9c24b81e48ad715ac3a343ff87fe097207ac2df03ba12a42ba826d01e90ffe2b18108820304bc12e83ff0b3e0dbc21084a9136604021bdc36f0a5d0b7e0898099123103d60ee825b095215d42bb856f0f5e1d8c3c08227112a1e2440b87f101ea0dec04782de8bab104420986868b3f09741ff859f0956098410b836f09520b1446a83a9016e1b0c2dbc4970f75167e10b82610952136c30e857f103e09ec0e581130a1b1a6411b866087ff09d41ff84ab043612a443d825b09b61f3c30e81cb0afe19ec48d82470cb90ffe13a821b09521bf413084db0c3a15fc40f81cb0a190c6e37e868c84bb0a84037c0730c8a1ca438082610952136c037861d013a15fc2b6825c839f15fc3cf81cf120e0b4641a8859011e11ba150c31b0dfa01cc346412f87fe0b442cf8697025e09d43a68367092e0a82185c261136a250a097c2d10b3e1a5c097875707fe0ccc0ab81450b6e12ac12d87150e76046e495811b0616155c3ba87af0bd20964439430b86161e222dbc2d1025e1d5c1ff859f0d2e0ccc0aa86b104c2169624482370cf11226089809909110cce1b783330956096c25a881b0aae1d34193849711310cce1b7865b0b4a19e43a68327034e0cca2d2c26103e5167e097818b119d0b4609783ff05a20d9c19d41c98fe60724308805b0f3e20d2168c7170e9105660a2815702aa044c04c827b0aee1d8c3c081f7102e181c3b681e102b100be01a802f05a1164e40b8973105d07ce089809903e609ea097c3ff025e158e16288b08ab71ebc3ba84b50d420ea2097c74d025e1b1c2ad83ff0e92098419383670ca6225c33a85010aea26ac15881e30d5a08c4255455b842e1a4a150c2a1116111f6015884e86670d141a1802b014e0a3a097c3ff066604bc2ad42a19326079627584a4825f0d9c24b8327114e158c10b84450c561adc35e86bb102e1e0c038841704c2181430581c11356174c097847d03ca0a841f145638cfa17c444b853500e1156e19983a10d1d14d6089865c8a5f125c45743ff80e61d1438b8740863701cc10b86c0862f207c2ba8775063615ec28d87af0822200c26d84df08e20ffc23b80f9061e0c5c43045118c3a15b42f3402d805a0a3a278c03d0e85130e271884b090e255a25bc79f0f8512ce24684c1098612c6159834288b7138c3ee88270c121fdc22d84d6820f12d41308875133a155c0838946885b053c2164481864e0f6424b88ab132610ca080c1db0aae181443a8101102e04e439c433b892e12a419382bd011a0cea216c4a908322594222847d0baa205a16fc2f3085900f601e82df00e61b2223cc1130a02253c14042df85be01cc23c824b0ced11e613084790ef612aa23cc23505bd05fe3d7877502fe215a220c23b0472197a1dbc43d076d10be13888d687c309ac4d343b7896e10ba04ac1e101290e6e20f873285df0f5c2cf40e5846a267a051c79f0a72028c0fb80e5003617ca16fc073018b03143ac425d84f6097409780c103ca08320efc1df0735031613080730e22195439b80c48563072c418888882131bf434740c788be20fc29a407380e600f6050806f04c2028401e83af0ed203fc2ab855f0a061ebc4d985b10af2137c13d8113018e0ac2037c26100dd01ce16f8073084200f408488ab0741042616f821704c21adc31586bd0d96031625484db0c3a185c2bf878105dd01ce084803d00e60b7c0628723084a22ac3a440c582121bb436381db04c200f403984c5075e0d7c05080ff119603142ab855f110a1ebc4d985b1022614420dac5570ed106560aa86a8821300f403981b5014204241b488ab081209840ed87690aae1ebc3958562821304240ca801e821308ec324872d0e0a19c41308108836b01cc1e5803d05be0edc24b88ab084a264c10b86bb036a267c00f852f134a19821dbc2df0743085c361433b84c2156c3b442cd8c6209da0cac2cd117a155a039c6ed00e61d5c328870d0e6a1b1c05087690a0615e430582ee80e71c5c365826101421cec38a8659007a102c0ed848100e6137c30e861b08f21e7c2b6851503f206541068277028a02ec1db4073896612c423b81db0796102c050873b0e2a196401e83af074611043a685930592158c2ab85750b52173c2f581f90b4a01cc22383e109e20e8419d45a587c611ac23482a303aa16922b1c7751006158c10645938e4e0b14184834f12e216a2240c1db0796102c39d87150cb2136c30e86170c3611e42b684810a2a1c9c106832104ee0dcc05b874d0582164a23cc29d06be028430e86170f3e1d9c2e883090672)))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc02f8327135d017e13a801b00da092c02f8235098a049a038c275003601b4125805f046a01bc262869104060af445c406f80da006c062807101ca01bc36180a30e8e1d2413081b5061609340ca40a386e2109406380a281d721d43b4815501321aac126867281cb085c038c06d018a09d41bd837100e2107c06384a510b62482063c4d5073501c603680e50d8601c4347811f018e12ac48b85770e921d8c22d40c7823e08e411d80c681cb01b411a82490956098434788b30d51031e35481c30ce101c6036801b0d221d3c362814f12c623dc3fa84ab047619ca037c2750b3d01b600d80c504ea00f4275806d083e0824037807109820dc4051c2ad094a0b1c16d8197124101c610b806f84ea2334062801b04ea13ac0368209083e01bc1b884a512420804361406f807a0c6a036c01b04ea13ac062806d084a01bc00b837108621d3407581c080df03140368425003609d42758431074101b6072801b00da12ac03780a3048e01c2051c87b0cf901be12d88fd125101b64ad806d01c608cc0cf86cb0d8e19f44b3814b102501b647e826104f615d43d786d904d1006e062801b09c601cc03684c304121cf2036c0c506e6006c03681f100de028c06380f5020e12aa07ac1f10201028e037801b00da028c2558071049a21ec29a83fe814708e411d85cd105607443fa8441130619d2037c01b00da01cc13a874110ee260c33786a705be08e4255401b80da07c4062827500de006c07a80a3084a09440b187eb021312444ab40a3814609d4062806f00da07c400d80f50cb6098408485a504a904261568425111a21fc0d38957014e0a4a051c06d018a01bc07a812f0c221e7c00d842506e6098415880a302c626dc4b040f581ea1d5c036806f00360ccc0aa86b1028a055c13087150e76169408d84aa81eb0314037806d06e6098407a833b0e9103d6254810881d7098415880a3046e122419d867081470cec354401b818a03d420f806f00da07c413a801b0d2e03ac4ab839b09221fac05181b104a1028e4ab848709260ab443f808d0cb608dc358889104ae028a075c1d1018a0ab433c85010fea15ec09c84130a3613e41fe40a3855a107c1b9887f12ae12cc05580eb014e12441148931026a1faa00dc06f018a03d409786050f5e25ac12d84ab04420314036806f01ea0ab40978611095218143d7828d021e1a0c31185390f3e15fc132826302b219ec11b865d0226026414081fd03ee07540f081df120e144c00d80a30a5a0de20acc41f03960a042908957106a124409c87ea821f15fc062810f127e250428084ab02b2073c31382370c3d056633382370d3d04be40b84370735043e44481470c2212dc43f40f580da0396072875712761a5a072c4a901ca12ac12d80f50d260426087886a81eb10b44a0873501e9039607286890c461a0c34981090cba08dc33d81c905610426254886b0c221e7c2bf811302b20a043bb826503aa1b6a072c287085a194439a80e50c22205c444844b0d5a042411b867480df01cc3a2806f00d9042638185010eda15dc097859c81cb15fc0e7893e80db0a84062806d0212130c363840b01ca031c36140e58cfa21ec25582390476039433089810a1e11e2084c06d042e08d412484ab00e321ec4a787ce80db0a840368071018a1afc36140718d961c5c363406d818a01b4100841f06e6080c4b0406d80e201b425581090d62091c3e986788213085c25a825b0fa604240e882790aee1e0443586ad048e19d2084c3c90cb901c603684ab04b6031413a81ab04a602b443f8297042e072c13c85770ba21e0444487570d2e112420c814b07d101b6119806d021219d433c845303961e0a036c2310226097403686ad088a01c212ec21703960a042bd851b0aee1e0444487570d2e10644c0419f8a1a042611982310cbd031605f819f0956096c25a825d033e12ac25a825b062e042419380c5017e0e2432b836307b200ac13e86af049a19dc058891b00fe17c42ba427d817e042418b8363033e12ac12d865709fa1d6a0cfc0bf0e4a031411d867702260e243648099084e1d441b08261128615e429480d1008e15f42e485750f5e08e435784bf0e6e19543888275033e09f41ca84ed074e24941d84427817e031411d8677022608e4357831702120c9c1c4865706c60f6401580b100fe17f40e583a30502109c2ba4389817e0e243a880c5046a1b8412584ab0ee219da1c4c0bf018a092c33b823509561b8418b865710ba15d401e874306c6156a18bc0bf0e95067e3a883130f7d042e12d81550fb21d6a084c4f1017f17ec2b180be818f0d9c24040bf84c2031406380bf09561d1c45f8942817f08e413a871f0e8e21e408f8313082202fa063c109021615ac13080c509c6108406386c304ea1c7c39687050c9221e418b8778821715ac13080c50216067c0e0c4ab125a1d1a0dac6c3091219c20cfc7490e5a1c1432487470d86260c1c48440821715ac2fd80c5020212ac1b7810789c61cb438286490e921b0c45d87cf020e24ac30e81d50382055c0a2810b033d040611d87490d8604040da86708bf7042413080c504ea15ac1bd807309821b0445584210e82260c24486a7049a19ba2b5c2170213042437e856a8be31ebc4a285fc8b3f01cc260438981321e8c1c4861d12f115ae03985630d1913f62ad85748963123425d84bd0961) (ReplayFast.packedGroup 6 0xbec32b803b006e068431e822105b1068609082fb0cae0194031805d03421f5c0ac864a834304840068003001600540d082290cb6118c314865700da18d432984b9040d08a6329829d082e01b431a843710660834312847704260b3c050862c83430034001800b002a0c4c1b081210cae1174230865b0c520e3c407862d042e189420a81c7034217dc0c1853f034d083614e835b071e0bfc2d78334840f086431241218242082c3124121801a000c00582010826048432b80690ca6107c31e84a30233195c3258497030600ec31b8641001a000c01c800b0f760d3c2f083a306be085431680a11346150c0d38049037e0462090c41305ca195c031803b0072048431e80690c96194c24b8207094a13a419642078cae192c24b804b00c600ec00680030072002c1ac8369002a0eb41898357092221441fb829702720b4c46d8206824308a43298069830604842ee85d10bca15b432b806500c601744ac8069045e196c40c820c845300ec32b803705560b6c110c36b0c95082e00680030016082c100420d842a18b2105c2190cad03d61c380f4840f012c4564205801a002c00182008407117c2c0420180da16d20ffc4af099107f61af880e83e711142d587ff12e901de02d87c1021e2472037c4a902550136026806f013a01da0d0c44d060105fe138817e807f035c3364021807e0082099c3cf02f6068409941ed87221fb2085c3290682042a0f4c4450b25078620f84ce80cf019c4a5410b89220cac085829283bf04541f541d9896a089c40880d501ae20ea0eac2eb00260024008828f05260d0a0e8c455035e0bc41f441818302101a024c049032f074c0c941098212107c0cb4109832e042415681cf8fd6020c1a54197858a065a0e5c26b0ab50726230845911b906d60a3818e83630c540d3412983c62524094409f813e1c620d3c4150995067e3f281fa816b1da428180b4832f22c4378417590de131a0b8c1d3037e1f0205ac60b016904be0ee8792818f122c246893d08ba0d2404183fa810b1a740868910802f138c00b40838dee020c37c84a9040a1ad406381710dea0214340808d027218cc37586e502e607f437485570aba140c3d785070c1623bc0d3881711521c0c0e981bf0cca112c1c587c109b603ec26c4083818e05c437a80850d02081435a8029011a04e40b981fd0dd2157c2ae81950a4e141c0d386650162211404186f305a20dbc25840c782e21bd40428681040a1ad4046813903fa157c2ae85270a0e031c37481a70cca2114277819f0df1031e04682050d6a04e40fe85030c1605c437a80c7025e1be20b9c37100be0a444244171810a0814014813907ba05c40b986b5011a02c40fe824d0a061be40adc60b0d9d021610286b5010a056c046813903fa15743b5869d02ba230437a4085805216d405382050d6a023409c81fd0a06182c04286f904aa058c36786f4810b1bdc01485b502ea058c0d882390d9a1bd410286b50272066404284d70906070c2524085811a07f42ab87af014e199404286330dca13bc12c811503e606d437441758dee081401485b5014e02140ba824f12ae12fc04682050d6a04e40fe855f0b92029c332808500fe1ba40e484d7032e13ba0e4c3f30686070e1b386f0838315743b588c0836b0dc41e5840b0e1d069e0148139014e16d4477815f0219067e04682050d6a04e40fe85030c16157c293876d033e2114379419f840a1ad4046813903fa140c30587030aba141c2ab87af005218cc37586e506de205c25488a9089a0bcc34e815f0b6a0214041834307da0654477849503a606fc25987c109b609bc3664197859218d408a836100c21bc41d183670bf9065624b86f082b30d9c36b41578efa1dd420981830f2d04ae0ed812a828b136426f81b70cd1050615e86f0809b01341c2413580da1abc272869c81f303e42f4411f80860a6c169411b88b225fa089c79b0ed1023e2ce84ad070901be2f981f7011e01ba087c1570cfd042e03383fa820f03a417a84cc820b1d3c39080b90d2104061c6827e814712bc05140f586460cda075c39101cd039638886550e6e1c2c17687c0818b07a41be402785fa009a051c1dd105a1e2203bc15303f901be27b85f3028207d2036c06d018a006c03780770ea90206105820d0312061c439406f803601bc36482610102122433b406f803601bc11a84ab03c612d4130806d0662195c06280a30ea2250c3a589010aea0d941a2847d0eea15bc3d7820703fe0ea44ac881109ba02dc0bc819b074604dc242835081470314036836d003601bc11a84ab03c612d4125867704c20cc432b891b0aea1dd42b787af0752256440884dd016e05e43a5890103360e8c1ec847d03b20d44103898c810301bc00d823b049a12ac08586ae80df006c062806d00de01de35f874a80e30d943a5406f80361d6438b875480db006c278405f86e2107c0124053891a12ec25e802b80560d0c15488c4804b0ab416d82d700ee014c012802312c1006e0628275003601b4037849706d6017c2128217086201cc26884d509820e6c15e86d7064e22c404682af058201c408f80a3133208ec058800f03da020403f849506a20f6c1748435075a041411440a38d8e09842058803088501c6362874f04c203ac20588030aad017e13a821b018a01bc1b5849700da08d4255825b096a01c44a185750eea)) (q (ReplayFast.packedGroup 6 0x1d0c34587110caa0bb4122867704860294357826b135a050c0ee879f0ae207ec1138225018a054c06c80d7118502a61af80a506260e444dc81ec811701b425e84bb0916022a014c06d097a12ec245802900e2084c045c6f711ba108442040718d6a08643644029897e12ac0368007097a12ec253848d091e122c03888ff11c21ad433e824507f60aac15b86bb04861a640e3867d0306078c05981a70052150a038c23f097e12ac03688d90d0100a62b78775075209ac4ac80b7044e08940bc80d3033604dc045805c800f12f425d848b0566066401483fb08ba01b446e800711fe08543e44029897612f4159848d005209a41a48071017e0584054805c817f0664364806d000e1bda038c0710592066425d84bd056602fc0ac80c7000e1f42134c4bb097a0acc01481990022004c03685b5000e08fc4704071833212ec25e82b3091601c41fa83f904d211740148161002212c42b983710d1500a624680290691077e03688dc833312ec25e82b3091a122c0cc83f507f2208c22e816500220d2447f806d03be020a058c0e30161066625d84bd05661234245819907f61174008801300120d2403685b5042623fc0efc0b101c6077a003c00703bf091425d84bd056607c413d81df04d109ee25d84bd0566122c13d856108ba0fd40efc1df0ced09ee25d84bd0566122c246834904f60fd41fc845d08ca0864468427b897612f4159848d0692122c0ef827b0f920fea13dc15d11a1001e07181f1097612f4159848d09160d24397800708ba0fec014824302dd077e03884bb097a0acc21081df02b21a3a038c4bf00e2007c210841f11b21a1a038c4b100e21c920efc27b097612f4159848b03be0564122867083bf0d8402581ef03be149409c851b07f610dc368427b846612c213cc68d0e86107c122871d0cde09be04c8119118d09a625e84bb09160fd41fc845d08be081e009895e840301b434e41bd837a11c20a1c201040d04ce0a181328303104c0c04049883a0122029c20d00a509961d7830680b30f0c02c4263878a0162130c3c100b109761e3805884b70eac02c425786c60162129c3bf00b1094618e8058849313a402c424786d20162119c36f00b1049609280588453138c02c422189ce0162106c36d00b1082e1b98058840308041058689060a0c0c0c188b708261002105c2190e6d081e03686ea84031cec39b830500da1bac11786d507c2060c10c868882ef05dc37840c7897a12ec15980c682431dfc3404007801e001c058405982421b7403686f304560162090c12111b21a42090c06d04021bca02cc0590d8a04843a8413b8276064c022805a840b108c41e41a1814a0e7444740598d56076c0d085030c16222402c41a18ea21e540d0869084070ab44b0833f0691080610c8750836b12a4209844d038e1eca0bac1c712ed0486036862080b3016403686f280b31d4402c82150d89016602c8750820b09c444985e680e7071c0da40598ea605d439f805900e613ba02cc1750e7e01cc0ba87530e7e016437981050e9e193439882190d22053c085c4190215041637982c90432041202cc73f0de60484117801f09ae115c22e898706ea091433982430d5610dc32687090e62086402c869082431bcc24584bd0976261c121845d048a1aac339812103970aac47d412182421c820bac75300da1bcc41b82430d5605d410c869102e61c840258147048a19cc04c81c7083a244c4c741758e9e01b4379817500da1bcc117801f04861aac0ee84491309068603682190de505d610c86908243026437982190d2204660a3864f131d042e0c183cb03b6028447a87fd080a228c05e85570aba0b0c3be85070b161b8c4c4804509fd040e04c80b48007000c08540f38006072a016c003005901a6001829480cb000c427406380060a4a02ec00305c5013600185fc80770b0c4994039874e03cc1dc403786ce00560818352801b12a4026400b871e105c14e8445041a11dc23d81748007082c00a8003001a002c2ca8657007600e41b385b6802b000c006800b0b120484032806300ba1f5c08c80370ae60aec100800d0006002c32b84e50b9612a40348015071e0c4c1ad8063007600e441985910b2a125c3e6832d074612741ab8851086e1edc3684037801a000c0058657006e0dac2ca4037824201a402e83070cae00ec01b800305ba107c1524119801a002c001859500ba019403187d700da16d42c480690cae048401d8037042a16840d08591057e02e42b9836b023106860058003001a195c031806d0b6a08542d08595092e1624034803b00720684251832c83430034001800b0b2a195c10485730096048415d805d00ca018c3eb80a100d200541ae82030342172a101c00d0006002c32b82090ae6017403280630fae01a400a838f040a04e41014205905223cc2a2420380ba019403187d7001a000c0058069002a0e3c090865704120aec2b98497007600e41fe86b9086e12441ab8313074612a41da41a1801a000c00585950cae08242b986e70272051c10183fc82330c1c16c40698cae0034001800b00d20da42ca4069841600340058003040a16240348573082a0462034c205000600340058589034201a42c841a1800600340058657040a13a410485948243068432b812106d2192a090c00d0006002c10081a102420be432b84e905060f1a0d0c12105f2) (ReplayFast.packedGroup 6 0x15e357805705920b1435786a906ce0c9c1a980b7036f060c441419d90720b4c16082970d5204d624b8367064e2642091c2010d5e067409182450cbd048e09186ad013204d433d81a18b56155c0b0c77d0be904d610c86ae82471abc10c86af033a1abc2628135048a197c0ef867b0132014c34f86a303de147c29287750a0e0d8402581db082a060c452882907e2069c0db813d029a011403d40538d5e0684357805300af125c354405384021abc09186b10492129410c82150cf61a640c181db00a61ab420f80050d460b1402586a900ae1a9c1af80a107e202dc1a7825b09ae115c2c34057800a135c22e816080a71abc10082190cf60f7402986a3058a072a029c6af0402086433d82150d32053c1ee81230d62092431382c902161a9c029805709ad048e35781230343091c35441238d5e080410c867b049207b409186a3083e0762091c6af03da126c2048201042a1a640ed82190cf609d431382c900960b140c186a903d21a9c050835f07e202dc05e834f06a60e8c19081a10952268c217851f0a860344022812283d31abc10082190cf608540f68409093607a435482c9058a1e743dd832704b610cc1a380150566022446c81e5095507a634c882b0d5a07a434c41ed8d5e0804124840f0d51077e10486a883b301c435641cb8d52080435686af042a22c434c80b90d4d06ce10c867a833b085434c4071888a106425485f50efa177c2f5861900e1058622b83ef0c261a9209ac1350d61015e02b867b0d5e086410040578d5a10dc0d985d90f3e11cc356405580ae01540f181608333084c34a419784ae1eea0c2c70703fd05de2af855d0b621dac19c4167887a049a0b2c06d0de1058606281d882a3108c101412d8a5a037a031c32b00c5046619582af00c503fe0b3820481ef08d411f86cc81a7034c16540d788a6035a02dc14d013a1ff201dc0bd00b601ec2a6803a81cb0d741c780a1029e07ca06ec15111d5035e0aa8592808b01140cb407988461faa038c4d908d20e8c1868260807b035c06c81d6805b01b43774029848e1292010c4af0f1d006e194875c8023026408c400f843e006c3404007800e1bbc004c1c30211001e35a80090de20cc400b82090dd2125c003845f0d3a028408c868108421294054824680131ad40508331002e001c21b86650476007c0ee81f70aba146c2f18681084205dc3788497094a03dc1234007800a001c08484a109ad001e002801709ad0016262848b0906129c25f84bb097a001c01481390012003c00d801f000a058c0b28219084201c40ef86ef0dca1a741fa81dd002e0bb414b84a503ea0d6412785570abe09ac07f80a101c615bc2d880bd044a089c421833d03460c8c06e81ed0a660662002c00f0036001427a800f003600a400281610022097c374841d02d2043425f801f0272004a002c007000a1b043468007001e006c37784bb097a0614122866f039609bc38e40058436090c0024011801e002401484bd0976122c20f81cb07ea00440164005897e003c00d8007098a001401086b4800b12ec25e8029040e0014004848b00f200b41fa81cb001e12fc00f80290272120c24680e50142077401e40e5858a128c00a868e80f3003c00d84bf003e077425d84bd0052081c0e582ed0272129c09680790d0219ec31186830d0e091432e80a503f6155c2af87750ade149c2d8835f04d6252401f837f044a06740d181d701ca04443f44079805212ec25e8207039601e412fc007097e13140104079801e006c25f801f03ba00a409c810d00f21ba20e5c00f0012122c0e5400f801e050e03686f6811f050c047413b828604ea085c143021500360a1800c80ef050c03b425d82861c4a0b8c14302e104a60a18128828b050c0a241d9828607620f6c1430b71075e0a187648103050c04040cb8286032a0cdc14303ad06660a188f882f3050c342416f828614620b6c14304cd048e0a1812281fb050c07e4137828624e2093c1430f8103960a1891481ab050c17040d3828613ea063c1430a6d02fe0a185168167050c2ce405b8286016a045c14311d901ee0a1887280bb02843a1400f801e001c11f8029027212fc12284ab0e861b2433b81dd014a00f605f81fa80430a0c093400f80421a52002c005001e05ba010c23f0d16090c12282ed000e00240148139097a12ec25f84a70916059c0ae805d00f600f425587430d5e1b2433b872503ba02940fd85570aba15bc13581430caa1c441138225018a035406c819d034603943b28055053e008201ec2ab1191004e0f1826b03061f1a004c4bb097a00a422e80110012004c0038185007a16d404588ff042a05b2045c029097a12ec22e80110012004c0038185007a16d422f81f102de08643e44079814201e40fd401789ca005a014c08b005201b4003848b09a60fdc05982790ddd02ce059848b09a60fdc20f8409011612fc255802903ba01b406386e90d0e0914121866b0d4602940a382b4818f00a4059848b09a60fec14b84d1011612fc25581dd00da12f425d80c7123e1a0417b82450cba02a4069828304b9034e05285a71245031e014848b09a60fec14b84bf095601b406380d30cca097c12685450109034e12282430cbe097c0a381c70a8a23ba063c0a50ed202fe2ff818c81671a2c24584bd0f920fec15583f70852022e01484bf0956001c253808b0432))) (q (q (ReplayFast.packedGroup 6 0x74458866f0dce051c0f941b383a2197403686650306104c10a801d03b6199c0f58679095210b42178675083e07b40ec84a1036619bc02f82c1058e07a419385e5121e1e7c2b6853f011a016c0fc81b7008a01ee09e807a8367074432e842d0cea12a4050835d036619c20f6c1d10cba07ac33c842d0cea107c0368665049200a433841eb80da19940e8865d11b208bc33141d9841219c20e8c21903a1074e2ed86d083a301b433240d186c2148c068415f89521eaa033c15f00cd0646050839d03220cf20e5c1ab0039042e04c859a806b02842028035029e042a0e4c4310de106b6436896f0f7101e603c8344835701b410a82170d0205ae46c81ad0955058626381610c0904be0d5812e807705ac01d4003800600ea0e2c1c9007502160d580848237046c01d41bf85de00ea086c1ab021906ee22c803a835f093401d41ad846200ea0d1c2410075067611b803a833708f401d4193835609520c8c5b3031b1e7c3c840f981f603e2033c0670075024e3c08092830307340d74169886e11341fd8169007505f6106875c82df104c189831906220e9c0b783d10fc20a240c04171842a00720b2c06d0de9058e226878a82bf057c01d413f892e059206ec4190e0a060c0b085430aae011406e816300f604fc49b81910de2030c2d581ba82c705842a18183037e1f9c361821502c904a60b1803a81eb0f441db409f803a1b2203ec39312a101c60f1826b102100f61e981ca8053125c014401d80fa04a404f86c7003a00f4038409f82520b24162806d0d6a01f404f86c10466086433e81830d86125c0ec8135064e1eec1d1825b006e0acc04481e507c21aca04fc6c3013e0e8c09482c9058a01b435a807d048e0d3c10c80b70cfa055c0c188d90a86069c0ff84aa813f027c36584a902520d7c208806d0d6a1adc31584d90c3a185c30d856d0a7e1d9c3c085150732086433e81830f4a1d8402483d307a209c41398137024e21a407a409f80fa00f403686b5043201b435a867d013e0e8c11786b3019b12d413587a90319027e03e806d0d6a09240f6407d80da1ad40fd807d096a0334360812906c20c4c35b862b0096107404f838f0f9a066c1698299053e05c42e285ed0f8a1b443b9819c82e30e3c18983610f9a0e941d387670f020244263843b02e2075c0be819283370e3c25a858d0b1e14ec3d787810b8e09641cc84c70f8a067204fc19b0cc201b435a82450d9501f603686b5095601f411786ca80fb04a40f7867d00fa060c0c9407d819a1b041c7812903de19f420e83610d6e074c0df88a90c0a182c2d6809f00f9067621d87e08327107402581930a8e17bc2fc419b819a1b04094806d0d6a088c0fd40cd8d8603341b3849702520b2405b82c50f750336094836100da1ad410c867d0096066c42680cc83370d9c24b85250a0a150416088ae82970a5c09a4133871e131a094c6bb10c6066a03ec1830eea1df43d2879707a601ea00ec1eb003a00f612386c2803b09d43658201045e1acc121801d03de19f200ec04b03c60cc420b86b70c5600ec0ce8449038e052c330841b0a8615143ba81330aa2174430a81d1038a06b40d783e90346007414b803d00f60d0c1a581290642023403e42018d961b04121803b03de19f402581c70c8507b6141826280e307bc33e81ed00e21b1a0ffc1c703e708ac01d41ef80da086435a41ed83e61b1c0cd81ef088a002c36084a903d907ee10c867c83e709240f541ef80da1f520f6c19b0da21b0c2f58497064e1f8a0cdc19b03d701b435a41e7889206d611c803a83371aec0cd86c7050a0824361413b8826060c22681c7036a11ac13882730bd617dc3ba853f03ce04ea0cdc2190cfa07ac36585f50bca15b40c6819a83d7086433e84450796104c0f586c103da17441f182970dae1b0a0f6c5dd0be907ae10c867d03061fe41c78249030625ec03841df848600ea0ecc2570f3905761de83770775014e0ae8052833b067412286f6833b067401d824503b100ae1b8802a83b307c400386f504761b340ee8466833b067409781df03b207ac35a88070de107ae1178219042a1acc46c867c83bf067409786c90e4a02b4440874a83b30dc412286e8825f04bc0cec2450ddd066e117801e825f00ec122824b04761b3437b86b5025e001c37a412f882e0554224812f0aba1dac1f4829702b21bc2091c51b0da1022e1cb87ec808301040454119864e095c1a240e5841a006a059c3d703d61252026c087009901d6235846900ea066a049c20f0eda024c38180b280f304641a5405387ae01e201dc6af033a080434c803b02461ac402986af0952127c25082190cf60764353835d0142039435486ad036706cc3be81df058207a6209835483bf1ebc3c2815683b31abc10c803b0932128434c867b02461ac421686ad0d5222bc35f82c483670e3c2ab85a90c0a1ff449788a10edd015e478896f0f8900ee09186b100a61abc34f862700da1a7402b86a30432085433d86990d520824356882b0816060c40c844501ca221c2e785d90d4e06fc0e9877d0f3e06cc02d803a836701b434e86af042a1a6410c867b00ae1a8c09186b102e61ab40c1881911d2220a02bc06d0d3a1abc02b81b2839705f4201419d80da1f6a02bc06d0d3a1abc10a81230d62014c34c80570c5e1a9a02bc6af083a012c029831306c2015c2b485050339) (ReplayFast.packedGroup 6 0x1be0d1816480270594009806984321d52009c69303be071c01c86c7113e08bc36f895b002500e601c875480cf049c0eb80bb019d00e601c82150de900e613a8164806f02b4440402d845e01a2013c22f0285006e05580628013140c0ad4007829e20343014003800e00b40a08007005a000c194808700120b1409f84330de1002603a86f5010e001c00d802c8007001c0168083011a024403a86f500121ad403486f90dca18cc001842b07aa00e405380ab0b6a009c01b8297055a0d04374813f012a1044189806f00ce1a02037c0750dea01a437c87b1086e25a2033c36100960b4c2cb858f0f3e1e04237808e806f002435a80690aaa0fe40338681083e07440a3810d00ee1ba2013c007005a00e405580a70b6a01d437a800307aa020c03486f9004e15540428066804f001c0168039014e0d0403a86f5004e0b14003802d006e1bc201cc0750dea000c1ea8007005a020c05182b900ea1bd4003802d010602cc08d842100721ba4162808d001202c4037807f000e00b4378813f032d02ce034800901c5028e03a86f500d21be41fd8555038a021619786808007001c016808300ea1bd404388dd0566000c0e28207104901be03486f9072e01bc3404003800600e43748007005a020c042403980ea00e437a408580ea1bd400486b5010e001c01680110d02209424885548007001c016808300ea1bd400486b5010e029c05585b50dae0f5c0df82c70aaa017c34086e9000615240424091800e00b403a86f5014602cc03486f90896002435a80910c2218340ed879f0a3607d409c81e10d361ba2059c0750dea0c3c18880270dd1028e04680690df2002435a81db0f1a024204ac0690df2129c25780b30d99024622588168007002435a8087000e00b41a58343011a020c05584910aaa000c4c7868080a30b6c16b805104c901d620580090d6a01a437c809101ae062c22283cb0c6612a404a86050c1a1df43d7851b0ebe136403a84da812b01a440b86f8812301a437c80090d6a10b43404087800e070c0164077835217da034c007005a070c00486b5000e00b408486f500d2055409f86f1064e01dc0da86cc80ef219430e861b0ada145416683a880df04540d64009800e00b400486f50356085c0904069800e00b437881db064e01a442381f880d30f2c20585570aba1df43b5827707ce0b040a54039800e00b41b88108804f107c003802d055a0dc401382d70d7e0b1a013c007005a039420f82ad06e2094446e83d5039d005e0508767019623ca005c24702be0d3a003c0f7043603dc35a80070dea005c374829d082e02841af80390c66076c372800b088a1be40f386cd035e0f2c3c88095033e155c2af810f0b6207dc12e400b802e1ba407b86b5000e1bd4378829d082e02841af8039001604fc01385cf0bae16c4184832108ee091c3f14027800e1bd400b840d0dd1002e07b86b5002e1ba400386f50016009c37c4039889205540bb87fc804f06bc3c8879910a5005e21280f70d6a0cc401386f9002e0722013c027000e1bd407b86b50dca18cc1c784450952131c30286110c16183430787750f5e1e7c2d685d30a361724050835d10e200e41c187c5059e040404883df020a01da013c20b084a001c37a80f70d6a02840ed8069010e067401380f70d6a0cc400b806f0df1021e07b86b502aa07040fc406984160f2c36680f70d6a02841988027002e1be422281d90145009e09f84a4800f03dc35a8007034a1be2003c12901ee1ad405080fb084212a44548817073a10dc22681eb07fa0fdc08d848b0922001c03482ab11ba03843b485590701001e003842106620b1401386f1048e00a41a9834d0866021c12980ee825303dc35a818d0c21001e07b86b5076603dc00340fb825203dc35a81a50df204e405081ba808305fc02040f782ae06ac3728633042e1a0407d86f911b203da0abc15703d90616135818482af06ac372863302ae08a409d86f882af06ac0ab820b0efe1bd40ca884882af085c34086e90356043420882c50306069c37885430a8e1df43d781570bde1e9405b85f908ea091c2a54145903a1e42071c0e3032503be0778144835f06bc0a240ab8156051210fc22d028903a61228144814f029c0a240e181c2051201bc497006d0216036808481730e440744035817200d2108c8c700590196031806480770f5401d41ed842e07b2083c39f020d081e248834107f503a604d811501d106760ce8144840b12bc0ee826c825f0264050812f0289080e3b4809e83e307c410e4201849200a20ffc9590bfe1e1a0ddc44d121506960f88006825b04b409b403b837600ea026c25b009a0e02079c78901e6155a08cc08d023103561128227034a036406a41fb8136026436041f781360dfa0b1c1470952058a0e8c6e903a21be20f7c6d30a8502b6056814483db0854007416f855a0394033413390fa003a06ac0d50a9d03ee0e384a9089a04cc0b787b480e7060c03985450ec6227203ac0fb00e907ae21b844d02521fba0b7c4130c0a18343be851b02de11c20d1c1a30289076623f8477102a07da0e8c1c7089a226a049c7630125049609281448367116c2554145836619da04bc22109ad012625481db0306055c0db80970422150c2f586050ace0f4413980490bf201f430c8955028906ce0e8865d00da199446c8663036619ac33882c5042a)) (q (ReplayFast.packedGroup 6 0x2dc05e80bb0ade1ebc28e80f5044e031427080d907460c7c069834f0b7a0c3c1ac811f09ed003e04f87110016003c0158124801f1d2c005809f0e2200ac013805d0346003c44440278006046412b802701e612aa015c4a91376155c28187750f5e182c26c80f90055009e00187250822009c0f9402b8eda1c0c10780d2804f12a42268007102e0c3430280590f5e1eaa012c1110291008e08585c50115006e208858f0b8a17b430b895306261b440178471037a113c21e81cd02f2049c3f080f100c1002e00580030036027c32a87110e4a077c010c4110626076c08a809906c21da408988850aae157c2ae80bd008e1ebc2e4851b12a60e5423481bd02cd006e074800b813e002c00187590e4a12a418984110346001e22689688007001c10a8007003a000c272804503be00843478147038e104c00d809901d9008610c8007800608fc04f8003000e08bc25581dd01d2077c01087430e2219540fd82030aae157428187750ade1ebc01f855301ea25644a484b504d606240c384e100aa089c06c831f0b7a16ec2df84f7018e02fc0a9844f030100860018221006a0014042820d014a025a003c007047e000a003c0070caa027c3a1805d003600661c8811506ba076c3c3853d12ba223c089855f0b8a185c23b8323017a142408b88650032136a00dc0e90005001e010874a8007006c0038003004e0924100821900da085400e874d095204ac39e40038eb2000c0cd832f0331000e001801b004607ec01540238006006c1ce87428007001c0118021058e08340018213004a1024016809300ca1244051809502e9008e0cc800380420b1c003803900360834042802d012601bc19580b100460b6412881d5065e000a01cc00700360834049806f09220cac05880710d2900ae454800f8c221e7c1014007801e001c3a682850089003e00381710206006a003c74b0eb2008400786950e861c4432a80070035006609680ea800f026c1ae8183022a015c2098019007a100c003897c803312a404d835d072e17742ef87670f02240c30c838300fa1bfa007c21300360e5c164802b013e026432a87110e860454323820303b60d740c8853d111611dc19283230abe140c08985650032142430580bd0172041c073800f00d6160c2c2852b0072037a015c01b1102023405a809e8037006c01580270402086434788d9011d00ae00d8215003600740d1802b006f086434b81db0306051c0e38413031e15143b187948057068c00d801d006e0b1c015862f0e7900ae013802d06e2017c033805100a6013c17282e7005500de10c8037065e0074317868c806f00b40ac401b80fe00dc3ac801b12da027c34a844d00f205143a1401b813e006c02e821f095621942cc8788803700b410680a30696006c1a14037806e01fe32a87110eb2066409d816a806f087c01b87590112027a01bc743006e087403cc05300fe00b403c834906560242041c0110105022646984aa806b001401a84d6802b0d4c0448014814b01040ea404d8652095c026403b828e0b52001c03b0005028e0b78002812b05a4001409382fa000a048c9950005014e0298002800b0014001408581ca000a03cc151000501c607f800280df2014001406d82e6000a034c1e500050096012800280bf017c00140679342000a031c2b30005011610480028083115c001400f801e0a9a01ac45d000500b61568002804f107c00140218d7e000a007c3dd0005002e08187588013049c033817b0089001e2d485b30a160102001c085001e001c00182110e89000e003800f0e8601b40018083001e001c3a1808503560074216800a800f02140368003034600240038021073a12a40b0800a8013001c2548085001206ac095801c801301b400186950012024a003c08500da000c0348007004e062c031802d0016062c01a406383e201a2013c06d0006009c10c802d0d2d009e01387588043111400540078956008425a800b00da000c0428069029e06cc0ee85570aba15bc136876b00de104c00383e505460f34031406f810a01b4001806903ba12d4136856f010a01b4001807100d10086005806f073a01e404f80a50f1200842ab843f08a215bc102806280f301b403b800280df01b4001809100dd01c600584470872018e0ee84b5010a09ac0ff80710372018a037c0a70d2d003e007801280cb0194057807880c704c406a402b80c600aa007c085001e01a60cd809e801f002c007842d010a02ac0e580850156003c0058069036e01bc24b80dc801f02540078095010a077c34b8695014600740d18009801600244dd40ab83be1d6204ac06d010a025400181df014f08643ac4095812a000a051c1ab033101fe053807e812b021400586cf0c0a07cc3d788650955024e109809e812301b4001808503bd023e10f84aa810f086434b4037806e1d2a042c06d0006021403b877f0015021604f800b03b6119a041c2190d1901fe05585c080ef084c099406f83b610641e58183034201a40db80c301ba2624193836703dd01a62b485150be900d601a86968073078c0b68080802701b4001c0030ded002e03780130eae00e4363810300d21a4c3aa80130eae01bc01c86c70e1a194404985650bba185c0db81e9016e0b04005874880eb0e740fe406f80de01d4034c06d00d21bd203ac0390d8e076c009875702c61a4a02bc35d00ad) (ReplayFast.packedGroup 5 0x26000c000823f000208543ac4003800e00040cd80030306104c22681c7036211aa001c00100061bec31d8004800f01dc00040058e4a04ec0d54001800a001c005801d00120004007801501d2004413a812f001a1a34311868306be1e1c0ed85570abe15743ba856f0a4e0094117801f04d6020402a81530086239a002c007001600740048001001e00540748011049200d400280030466025c10c804103aa013434740158016007400a803b028e15143b1874d0ffa028408c8744802b021c005400f8012002c00e88890c221e7c4dd821f030a007a004c00b0002068c00481df0492003c3a280c900521d32007c00b003a00240d18001000e01d4380802a8013002c0008233034608640ef801d00060b14004874d0d2e125c2368327026a096c1d1801500c60334034801e801308cc29787050055001e0048006801b086400540098016000c00e82190baa01cc34340078002002c00181df0e4e007437d802b03450006000800f001a002c00e80070152020a003c00b003a0c4c208800701d200da003c4a9000d0006007800d0016077c00487450002088c04340018016007405081df03b61c5432c836104321a5c02588d903061b9c1f8814d027a02f405d84f3000214c406d87691116155c281811d02fe03f2004c361001600742088313095200bc10c80190096002400d828b071e18fc3e6843b002e00c401981db07e1005e1b08955002e17b42fc401b805e0024254836108221c04322804903b610bc05d80270a3e150c2ab88f10c72016c03d400989520d84208831301421c04322804903b610bc05e800907a210ec0e987a4803312a41b083130c461a0c34680a1071e18fc3e6843b074a031c00c87e10fbe04dc0c485108033047402380d0801f0034005801d00061c74050863b0c5e00640748726801b002c00e8003058a22c4007800d0e3e1c143248020801b003c001800b058a22c400e80230e0a19241b0801b0ec61e0400680e90e99008e001800b058a22c438f400f8006002c16288b1003a003c38f831306c2008c0ef874c801f000c00582c5116200b400740278306076c3be802707a21e92017c4a900fa112c091860c804f268c0138955029a228a016c1af0e9a0d84324870508220c4c005801d0952076c4b4843b08960864347804b0306168c217804904e600243b488850aae04743f089a2801302ec04e80c1004e147c2a185c302ba0022013c77d0f5e00f44a981d6801f000c38f400b813e000c392800b058a09d4007875903be03a4097822f095609ac25a841103b61c4432a87690c02155c2af85030e96)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h43 h51 h56 h58 h60 h63 h64 h92 h94 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u94 (R u92 Z1325 92) 94),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3866⟩,⟨(R u65 Z418 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3984⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1962 7) 37),Z3331,Z4085⟩,⟨(R u51 Z924 51),(R Z2325 u110 110),Z3620,(R u51 Z924 51)⟩⟩,⟨⟨Z61,Z1447,Z2688,Z3898⟩,⟨(R u12 Z456 12),Z1728,(R u92 Z3097 92),Z4004⟩,⟨Z778,Z2064,Z3433,Z4107⟩,⟨Z1028,Z2353,Z3668,Z1028⟩⟩,⟨⟨(R u12 Z155 12),(R u94 Z1540 94),Z2760,Z3919⟩,⟨(R u12 Z547 12),Z1765,(R u121 Z3149 121),Z4025⟩,⟨Z869,Z2152,Z3488,Z4134⟩,⟨(R u56 Z1191 56),(R Z2482 u110 110),Z3756,(R u56 Z1191 56)⟩⟩,⟨⟨(R u71 Z321 71),(R u63 (R u27 Z1560 27) 63),Z2798,Z3962⟩,⟨Z632,(R u37 (R Z1888 u5 5) 37),(R u63 (R (R Z3237 u55 55) u59 59) 63),(R Z4062 u60 60)⟩,⟨Z899,(R u12 Z2241 12),Z3570,Z899⟩,⟨(R u57 Z1245 57),Z2560,Z3789,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1358 27),Z2647,Z3875⟩,⟨(R u65 Z427 65),(R u37 (R u1 Z1672 1) 37),(R u121 Z2938 121),Z3988⟩,⟨Z761,(R u101 (R u71 Z1997 71) 101),Z3337,Z4089⟩,⟨(R u51 (R u27 Z935 27) 51),Z2336,Z3645,(R u51 (R u27 Z935 27) 51)⟩⟩,⟨⟨(R u65 Z69 65),Z1499,(R (R Z2698 u115 115) u120 120),Z3902⟩,⟨Z476,Z1749,(R u63 (R u57 Z3106 57) 63),(R Z4009 u43 43)⟩,⟨(R Z807 u76 76),(R u121 Z2096 121),Z3439,Z4114⟩,⟨(R Z1075 u69 69),(R Z2404 u43 43),Z3707,(R Z1075 u69 69)⟩⟩,⟨⟨Z160,(R u94 Z1544 94),(R u56 Z2766 56),(R Z3923 u43 43)⟩,⟨(R u12 Z555 12),Z1818,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4031 u60 60)⟩,⟨Z876,(R (R Z2168 u110 110) u122 122),Z3512,(R Z4141 u43 43)⟩,⟨Z1196,Z2488,Z3762,Z1196⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u27 Z1565 27),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3967⟩,⟨(R Z678 u30 30),(R u101 Z1901 101),Z3309,Z4067⟩,⟨Z908,Z2255,Z3577,Z908⟩,⟨(R u57 Z1253 57),(R Z2567 u58 58),Z3823,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u56 (R u51 Z2653 51) 56),Z3879⟩,⟨(R u12 Z444 12),(R u101 (R u65 Z1698 65) 101),(R u121 Z2942 121),Z3992⟩,⟨(R u12 Z769 12),(R u56 Z2025 56),Z3382,(R Z4097 u60 60)⟩,⟨(R Z994 u28 28),Z2342,Z3654,(R Z994 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1531 94),(R u101 Z2732 101),Z3908⟩,⟨(R Z487 u76 76),Z1754,(R u63 (R u57 Z3116 57) 63),Z4015⟩,⟨(R u1 Z823 1),Z2117,Z3446,Z4118⟩,⟨(R u94 Z1120 94),Z2437,Z3713,(R u94 Z1120 94)⟩⟩,⟨⟨Z186,(R u94 Z1548 94),Z2770,Z3927⟩,⟨(R (R u12 Z572 12) u28 28),Z1843,(R u94 Z3188 94),Z4052⟩,⟨Z880,Z2219,Z3528,(R Z4150 u60 60)⟩,⟨(R u56 Z1200 56),(R u57 (R u51 Z2499 51) 57),Z3776,(R u56 Z1200 56)⟩⟩,⟨⟨(R u7 Z341 7),(R u63 (R u27 Z1571 27) 63),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3972 u43 43)⟩,⟨(R u7 Z713 7),(R u37 Z1912 37),Z3318,(R Z4071 u43 43)⟩,⟨Z912,Z2263,Z3596,Z912⟩,⟨Z1288,Z2583,Z3829,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1438 92),(R u56 Z2660 56),Z3883⟩,⟨(R u12 Z452 12),Z1723,(R u92 Z3085 92),Z3999⟩,⟨Z774,(R u56 Z2031 56),Z3390,Z4103⟩,⟨(R u92 Z1011 92),Z2346,Z3661,(R u92 Z1011 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u94 Z1535 94),(R u56 Z2754 56),Z3914⟩,⟨(R u12 Z494 12),Z1758,(R u57 Z3124 57),Z4021⟩,⟨Z864,(R Z2141 u58 58),Z3458,(R Z4127 u60 60)⟩,⟨(R u7 Z1141 7),(R Z2458 u64 64),Z3746,(R u7 Z1141 7)⟩⟩,⟨⟨Z267,(R u27 Z1554 27),Z2786,Z3935⟩,⟨Z609,Z1866,(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4056⟩,⟨Z887,Z2223,Z3564,(R Z4165 u60 60)⟩,⟨Z1235,(R u121 Z2532 121),Z3783,Z1235⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2925 57),Z3978⟩,⟨(R u7 Z723 7),(R u101 Z1934 101),Z3323,Z4077⟩,⟨Z917,(R u37 Z2285 37),Z3616,Z917⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2591 u122 122),Z3833,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u94 (R u92 Z1326 92) 94),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3868⟩,⟨(R u65 Z421 65),(R u94 (R u92 Z1644 92) 94),(R u121 Z2935 121),Z3985⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),Z3333,Z4086⟩,⟨(R u51 (R u27 Z926 27) 51),Z2330,Z3632,(R u51 (R u27 Z926 27) 51)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1468 u30 30),Z2689,Z3899⟩,⟨Z457,Z1729,(R u92 Z3098 92),Z4005⟩,⟨Z782,(R u57 Z2070 57),Z3434,Z4108⟩,⟨Z1032,Z2382,Z3670,Z1032⟩⟩,⟨⟨(R u12 Z156 12),(R u94 Z1541 94),Z2762,Z3920⟩,⟨(R u12 Z548 12),(R Z1787 u43 43),(R u121 Z3150 121),(R Z4026 u43 43)⟩,⟨Z871,(R (R Z2164 u110 110) u122 122),Z3508,(R Z4137 u60 60)⟩,⟨Z1193,(R Z2483 u110 110),Z3758,Z1193⟩⟩,⟨⟨(R u71 Z327 71),(R u63 Z1562 63),Z2799,Z3964⟩,⟨Z652,(R u101 Z1890 101),Z3302,Z4063⟩,⟨Z903,Z2250,Z3572,Z903⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2562 u58 58),Z3791,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u56 (R u51 Z2648 51) 56),Z3876⟩,⟨Z436,(R u37 (R u1 Z1677 1) 37),(R u121 Z2939 121),Z3989⟩,⟨(R u12 Z764 12),(R u101 (R u71 Z1999 71) 101),Z3339,Z4090⟩,⟨Z970,Z2339,Z3651,Z970⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1528 94),Z2700,Z3903⟩,⟨Z484,Z1750,(R u57 Z3110 57),Z4010⟩,⟨(R Z810 u76 76),(R u121 Z2100 121),Z3441,Z4115⟩,⟨Z1076,Z2409,Z3708,Z1076⟩⟩,⟨⟨(R u12 Z161 12),(R u94 Z1545 94),(R u56 Z2767 56),(R Z3924 u43 43)⟩,⟨(R (R u12 Z569 12) u28 28),Z1830,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4032⟩,⟨Z877,(R (R Z2169 u110 110) u122 122),Z3514,(R (R Z4144 u43 43) u60 60)⟩,⟨(R u56 Z1197 56),(R u57 (R u51 Z2490 51) 57),Z3763,(R u56 Z1197 56)⟩⟩,⟨⟨(R u7 Z335 7),(R u63 (R u27 Z1566 27) 63),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3968⟩,⟨(R u94 Z684 94),(R u101 (R Z1904 u69 69) 101),(R (R Z3314 u120 120) u127 127),Z4068⟩,⟨Z909,Z2257,Z3578,Z909⟩,⟨(R u121 Z1279 121),Z2568,Z3826,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u92 Z1431 92),(R u56 (R u51 Z2654 51) 56),Z3880⟩,⟨Z446,(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),Z3993⟩,⟨(R u12 Z770 12),(R u56 Z2028 56),Z3384,(R Z4098 u60 60)⟩,⟨(R Z995 u28 28),Z2343,Z3656,(R Z995 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 Z1532 94),(R u101 Z2736 101),Z3909⟩,⟨(R Z489 u76 76),Z1755,(R u63 (R u57 Z3117 57) 63),Z4018⟩,⟨Z833,Z2135,Z3449,Z4119⟩,⟨Z1125,Z2439,Z3715,Z1125⟩⟩,⟨⟨(R Z188 u76 76),(R u94 Z1550 94),Z2771,Z3928⟩,⟨Z599,Z1844,(R u94 Z3193 94),Z4053⟩,⟨Z881,Z2220,Z3531,Z4151⟩,⟨(R u56 Z1201 56),(R u57 (R u51 Z2503 51) 57),Z3778,(R u56 Z1201 56)⟩⟩,⟨⟨(R u7 Z342 7),(R u63 (R u27 Z1572 27) 63),(R (R u56 Z2885 56) u64 64),Z3973⟩,⟨(R u7 Z714 7),(R u37 Z1913 37),Z3319,Z4072⟩,⟨Z914,Z2266,Z3613,Z914⟩,⟨(R (R Z1309 u28 28) u30 30),Z2586,Z3830,(R (R Z1309 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2663,Z3884⟩,⟨(R u12 Z453 12),Z1725,(R u92 Z3087 92),Z4001⟩,⟨(R u12 Z775 12),Z2033,Z3401,Z4104⟩,⟨Z1023,Z2347,Z3663,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u94 Z1536 94),(R u56 Z2755 56),Z3915⟩,⟨(R u27 (R u12 Z496 12) 27),Z1760,(R u121 Z3136 121),Z4022⟩,⟨Z865,(R Z2142 u58 58),Z3463,Z4128⟩,⟨Z1183,(R Z2460 u64 64),Z3752,Z1183⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u63 Z1557 63),Z2788,Z3936⟩,⟨(R Z620 u5 5),Z1868,(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),(R Z4057 u43 43)⟩,⟨Z891,Z2234,Z3566,Z891⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2537 u115 115),Z3784,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z387,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2926 57),Z3980⟩,⟨(R u7 Z725 7),(R u101 Z1937 101),Z3324,Z4079⟩,⟨(R u27 Z919 27),(R u37 Z2291 37),Z3617,(R u27 Z919 27)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z2592 u122 122),Z3835,(R (R Z1313 u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1328 92),(R (R u51 Z2618 51) u59 59),Z3873⟩,⟨(R u65 Z422 65),(R u94 (R u92 Z1645 92) 94),(R u121 Z2936 121),Z3986⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),Z3334,(R Z4087 u43 43)⟩,⟨(R u27 Z928 27),Z2332,Z3635,(R u27 Z928 27)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1469 u30 30),Z2693,Z3900⟩,⟨Z459,Z1732,(R Z3099 u122 122),Z4007⟩,⟨Z800,(R u57 Z2074 57),Z3436,(R Z4111 u60 60)⟩,⟨(R Z1046 u5 5),(R u63 Z2385 63),Z3689,(R Z1046 u5 5)⟩⟩,⟨⟨(R u12 Z158 12),(R u94 Z1542 94),(R u56 Z2764 56),Z3921⟩,⟨(R u12 Z551 12),(R Z1814 u115 115),Z3158,Z4027⟩,⟨Z873,(R (R Z2166 u110 110) u122 122),Z3509,Z4138⟩,⟨Z1194,(R Z2484 u110 110),Z3759,Z1194⟩⟩,⟨⟨(R u71 Z328 71),(R u63 Z1563 63),(R Z2802 u120 120),Z3965⟩,⟨(R Z673 u30 30),(R u101 Z1891 101),Z3303,Z4065⟩,⟨Z905,Z2251,Z3574,Z905⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z2563 u58 58),Z3792,(R u57 (R u27 Z1250 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u51 Z2650 51),Z3877⟩,⟨Z440,(R u37 (R u1 Z1678 1) 37),(R u121 Z2940 121),Z3990⟩,⟨(R u12 Z765 12),Z2011,Z3351,Z4091⟩,⟨(R Z991 u28 28),Z2340,Z3652,(R Z991 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u94 Z1529 94),(R u37 Z2710 37),Z3904⟩,⟨Z485,Z1752,(R u57 Z3111 57),Z4011⟩,⟨Z811,(R u121 Z2102 121),Z3443,(R Z4116 u43 43)⟩,⟨(R Z1098 u30 30),(R Z2432 u127 127),Z3710,(R Z1098 u30 30)⟩⟩,⟨⟨Z164,(R u94 Z1546 94),(R u56 Z2768 56),Z3925⟩,⟨(R (R u12 Z570 12) u28 28),Z1831,(R (R Z3183 u30 30) u58 58),Z4050⟩,⟨Z878,Z2217,Z3515,(R Z4145 u43 43)⟩,⟨(R u56 Z1198 56),(R u57 Z2493 57),Z3764,(R u56 Z1198 56)⟩⟩,⟨⟨(R u7 Z339 7),(R u63 Z1568 63),(R u56 (R Z2882 u55 55) 56),Z3970⟩,⟨(R u94 Z690 94),Z1905,(R (R Z3315 u120 120) u127 127),Z4069⟩,⟨Z910,Z2260,Z3579,Z910⟩,⟨(R u121 Z1280 121),Z2577,Z3827,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1433 92),(R u51 Z2657 51),Z3881⟩,⟨Z450,(R u101 (R u65 Z1704 65) 101),(R (R u121 Z2945 121) u122 122),(R Z3996 u60 60)⟩,⟨(R u12 Z771 12),Z2029,Z3385,Z4099⟩,⟨(R Z996 u28 28),Z2344,Z3658,(R Z996 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u94 Z1533 94),(R u101 Z2745 101),Z3910⟩,⟨(R Z492 u76 76),Z1756,(R u63 (R u57 Z3118 57) 63),Z4019⟩,⟨(R u65 Z843 65),(R Z2138 u58 58),Z3452,Z4120⟩,⟨(R u7 Z1135 7),(R Z2456 u64 64),Z3733,(R u7 Z1135 7)⟩⟩,⟨⟨Z261,(R u94 Z1552 94),Z2772,(R Z3933 u60 60)⟩,⟨Z602,Z1856,(R u94 Z3199 94),Z4054⟩,⟨Z882,Z2221,Z3545,(R Z4155 u60 60)⟩,⟨(R u56 Z1202 56),(R u121 Z2519 121),Z3780,(R u56 Z1202 56)⟩⟩,⟨⟨(R u7 Z344 7),Z1606,(R u57 Z2923 57),Z3974⟩,⟨(R u7 Z720 7),(R u37 Z1915 37),Z3321,Z4073⟩,⟨Z915,Z2276,Z3614,Z915⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2588 u122 122),Z3831,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u56 Z2666 56),Z3886⟩,⟨(R u12 Z454 12),Z1726,Z3095,Z4002⟩,⟨(R u12 Z776 12),Z2048,Z3408,Z4105⟩,⟨Z1025,Z2348,Z3665,Z1025⟩⟩,⟨⟨Z141,(R u94 Z1537 94),(R u56 Z2757 56),Z3916⟩,⟨(R u27 (R u12 Z499 12) 27),Z1761,(R u121 Z3137 121),Z4023⟩,⟨Z866,(R Z2143 u58 58),Z3469,(R Z4132 u43 43)⟩,⟨(R u56 Z1186 56),(R Z2461 u64 64),Z3753,(R u56 Z1186 56)⟩⟩,⟨⟨(R u71 Z319 71),(R u27 Z1558 27),Z2796,Z3960⟩,⟨(R Z621 u5 5),Z1869,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4058⟩,⟨Z894,(R u12 Z2236 12),Z3568,Z894⟩,⟨(R u57 Z1242 57),Z2541,Z3786,(R u57 Z1242 57)⟩⟩,⟨⟨Z410,(R (R Z1630 u30 30) u64 64),(R u57 Z2927 57),Z3981⟩,⟨Z728,(R u101 Z1938 101),Z3327,Z4080⟩,⟨(R u51 Z921 51),(R u37 Z2296 37),Z3618,(R u51 Z921 51)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2593 u122 122),Z3854,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u94 Z1331 94),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3874⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z2937 121),Z3987⟩,⟨Z758,(R u101 (R u71 Z1988 71) 101),Z3335,(R Z4088 u43 43)⟩,⟨(R u51 (R u27 Z932 27) 51),Z2335,Z3644,(R u51 (R u27 Z932 27) 51)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1470 u30 30),(R (R Z2696 u115 115) u120 120),Z3901⟩,⟨Z473,Z1735,Z3105,Z4008⟩,⟨(R Z805 u76 76),(R u121 Z2093 121),Z3437,Z4112⟩,⟨Z1067,(R u63 Z2392 63),Z3696,Z1067⟩⟩,⟨⟨(R u12 Z159 12),(R u94 Z1543 94),(R u56 Z2765 56),Z3922⟩,⟨(R u12 Z553 12),(R Z1817 u115 115),(R (R Z3179 u58 58) u64 64),Z4028⟩,⟨Z875,(R Z2167 u122 122),Z3510,(R Z4140 u43 43)⟩,⟨(R u56 Z1195 56),(R Z2487 u110 110),Z3760,(R u56 Z1195 56)⟩⟩,⟨⟨(R u71 Z331 71),(R u27 Z1564 27),(R Z2803 u120 120),Z3966⟩,⟨(R Z675 u30 30),(R u101 Z1892 101),Z3306,Z4066⟩,⟨Z906,Z2252,Z3575,Z906⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2565 u58 58),Z3805,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u51 Z2651 51),Z3878⟩,⟨(R u12 Z443 12),(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121),(R Z3991 u43 43)⟩,⟨Z768,(R u56 Z2023 56),Z3352,Z4092⟩,⟨(R Z992 u28 28),Z2341,Z3653,(R Z992 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1530 94),(R Z2722 u55 55),Z3907⟩,⟨Z486,Z1753,(R u57 Z3112 57),(R Z4014 u60 60)⟩,⟨(R u1 Z814 1),(R u121 Z2106 121),Z3445,(R Z4117 u43 43)⟩,⟨(R Z1102 u30 30),Z2435,Z3712,(R Z1102 u30 30)⟩⟩,⟨⟨Z183,(R u94 Z1547 94),(R u56 Z2769 56),Z3926⟩,⟨(R (R u12 Z571 12) u28 28),Z1842,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4051⟩,⟨Z879,Z2218,Z3524,Z4147⟩,⟨Z1199,(R u57 Z2497 57),Z3775,Z1199⟩⟩,⟨⟨(R u7 Z340 7),(R u63 Z1569 63),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3971⟩,⟨(R Z700 u110 110),(R u37 Z1910 37),Z3317,Z4070⟩,⟨Z911,Z2261,Z3589,Z911⟩,⟨(R Z1282 u91 91),Z2579,Z3828,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1435 92),(R u56 Z2659 56),Z3882⟩,⟨(R u12 Z451 12),Z1712,(R u121 Z3028 121),Z3997⟩,⟨Z773,(R u56 Z2030 56),Z3386,Z4100⟩,⟨(R u92 Z1010 92),Z2345,Z3660,(R u92 Z1010 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u94 Z1534 94),Z2753,Z3913⟩,⟨Z493,Z1757,(R u57 Z3123 57),Z4020⟩,⟨Z859,(R Z2140 u58 58),Z3456,(R Z4126 u60 60)⟩,⟨(R u7 Z1137 7),Z2457,Z3742,(R u7 Z1137 7)⟩⟩,⟨⟨Z264,Z1553,Z2784,(R Z3934 u60 60)⟩,⟨Z605,Z1865,(R (R Z3205 u110 110) u122 122),Z4055⟩,⟨Z884,Z2222,Z3563,Z4156⟩,⟨Z1203,(R u121 Z2523 121),Z3782,Z1203⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1627 u28 28) u30 30),(R u57 Z2924 57),(R Z3977 u60 60)⟩,⟨(R u7 Z722 7),(R u101 Z1932 101),Z3322,(R Z4076 u60 60)⟩,⟨Z916,(R u37 Z2278 37),Z3615,Z916⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2589 u122 122),Z3832,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2687,Z3897⟩,⟨(R u12 Z455 12),Z1727,(R u92 Z3096 92),Z4003⟩,⟨(R u12 Z777 12),(R Z2061 u120 120),Z3432,(R Z4106 u43 43)⟩,⟨Z1027,Z2349,Z3666,Z1027⟩⟩,⟨⟨Z154,(R u94 Z1539 94),Z2758,Z3918⟩,⟨(R (R Z540 u76 76) u91 91),Z1763,(R u121 Z3138 121),Z4024⟩,⟨Z868,Z2145,Z3477,Z4133⟩,⟨(R u56 Z1189 56),Z2471,Z3754,(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1559 27),Z2797,Z3961⟩,⟨(R Z625 u5 5),Z1870,(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),Z4059⟩,⟨Z897,(R u12 Z2238 12),Z3569,Z897⟩,⟨(R u57 Z1244 57),Z2557,Z3787,(R u57 Z1244 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1631 u28 28) u64 64),(R u57 Z2928 57),Z3983⟩,⟨(R u71 Z740 71),Z1958,Z3328,Z4082⟩,⟨(R u27 Z922 27),Z2299,Z3619,(R u27 Z922 27)⟩,⟨(R u94 Z1320 94),(R u51 Z2610 51),Z3861,(R u94 Z1320 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
