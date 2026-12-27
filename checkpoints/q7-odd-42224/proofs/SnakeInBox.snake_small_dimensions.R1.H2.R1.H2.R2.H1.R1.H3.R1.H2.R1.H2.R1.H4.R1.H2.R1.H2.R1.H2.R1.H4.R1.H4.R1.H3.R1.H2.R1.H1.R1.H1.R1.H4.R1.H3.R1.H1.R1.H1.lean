import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 59926403915789) (lf 1013431976714764496) (lf 3318163)) (node (lf 10403111059) (lf 33539064438813) (lf 59930565189677) (lf 125358553464916)) (node (lf 32437539397651) (lf 15705260236) (lf 974951) (lf 32437539397651)) (node (lf 12013854883) (lf 123159866687700) (lf 3482023) (lf 12013854883))) (node (node (lf 11074183301) (lf 12819226795) (lf 1876069) (lf 3309935)) (node (lf 117108525703317) (lf 69823216705567) (lf 139104127590605) (lf 117108525703317)) (node (lf 85837127663781805736280084) (lf 5436448785) (lf 8389615723) (lf 85837127663781805736280084)) (node (lf 1026915284316102818) (lf 53332555817045) (lf 3522841) (lf 1026915284316102818))) (node (node (lf 83572548509828) (lf 837769598262853778) (lf 131407277777063) (lf 3391869)) (node (lf 10256777031044749778962) (lf 12685090977) (lf 15973843176) (lf 10256777031044749778962)) (node (lf 14966595743) (lf 14430134419) (lf 139104664527037) (lf 14966595743)) (node (lf 127005875298467) (lf 123709890928797) (lf 3522871) (lf 127005875298467))) (node (node (lf 1302673) (lf 9076653869361651925142) (lf 7047258153) (lf 126455112319016)) (node (lf 1261021641035644936) (lf 125358554316997) (lf 2007251) (lf 1261021641035644936)) (node (lf 10805813401) (lf 12618104422856248672326) (lf 1148555360443678910) (lf 10805813401)) (node (lf 1044928033423917192) (lf 140202833862875) (lf 3178833) (lf 1044928033423917192)))) (node (node (node (lf 10872832132) (lf 90673421238059478307602444) (lf 1013430876934635680) (lf 3424613)) (node (lf 1220629) (lf 12685107357) (lf 68726792233005) (lf 138552827412566)) (node (lf 120407060603027) (lf 100344827939109294114897932) (lf 8523800631) (lf 120407060603027)) (node (lf 1351717) (lf 6376104027) (lf 3547567) (lf 1351717))) (node (node (lf 1122313) (lf 1071961176664260774) (lf 13134568226422339960868) (lf 3424627)) (node (lf 954848893111279762) (lf 17114325179) (lf 61030076833839) (lf 954848893111279762)) (node (lf 121506572230797) (lf 14027432081) (lf 8255266875) (lf 121506572230797)) (node (lf 25841275035683) (lf 53332555767837) (lf 3522851) (lf 25841275035683))) (node (node (lf 24740957921293) (lf 34638307581975) (lf 8781695141208057757862) (lf 3383707)) (node (lf 100615985504407) (lf 12617973920) (lf 974947) (lf 100615985504407)) (node (lf 14966579351) (lf 46734814781461) (lf 1139548161054703804) (lf 14966579351)) (node (lf 1035927981531652258) (lf 139103053717709) (lf 3547567) (lf 1035927981531652258))) (node (node (lf 1187857) (lf 12416639145) (lf 15638257833) (lf 1490998)) (node (lf 119307817394327) (lf 6912925767) (lf 2023635) (lf 119307817394327)) (node (lf 10805780625) (lf 122610110881991) (lf 1040509) (lf 10805780625)) (node (lf 32438747504683) (lf 140202699612375) (lf 3424597) (lf 32438747504683)))) (node (node (node (lf 4630683653) (lf 1062952877763674252) (lf 6778806307) (lf 3359079)) (node (lf 15944596496389) (lf 16980091037) (lf 139104127639781) (lf 139654889193596)) (node (lf 837756402579759250) (lf 14832738501) (lf 17114783975) (lf 837756402579759250)) (node (lf 55528357437477) (lf 14967087323) (lf 3244303) (lf 55528357437477))) (node (node (lf 2751537157) (lf 1466419) (lf 8707908163813707907236) (lf 3408249)) (node (lf 30238247673875) (lf 17114325167) (lf 16040943791) (lf 30238247673875)) (node (lf 121508719730829) (lf 5839167571) (lf 16980599003) (lf 121508719730829)) (node (lf 56628003282983) (lf 105180088500219139439820828) (lf 3309863) (lf 56628003282983))) (node (node (lf 112710479126669) (lf 11437512780695877238806) (lf 1908841) (lf 102264782405656)) (node (lf 118209782210711) (lf 6778691653) (lf 1007699) (lf 118209782210711)) (node (lf 18144022470681) (lf 1531274456545656852) (lf 2089087) (lf 18144022470681)) (node (lf 10920940888539839889416) (lf 9298167940976811278492) (lf 3457353) (lf 10920940888539839889416))) (node (node (lf 5436088337) (lf 101717040758936) (lf 7449960547) (lf 1835104)) (node (lf 6789122479188201341064) (lf 1477237857751449668) (lf 2056371) (lf 6789122479188201341064)) (node (lf 1335331) (lf 9076798002144061571270) (lf 3195139) (lf 1335331)) (node (lf 129204361732267) (lf 1144036915530088606) (lf 3359063) (lf 129204361732267)))) (node (node (node (lf 13221568645) (lf 4228243495) (lf 15772459235) (lf 3359083)) (node (lf 86321931657363) (lf 34638576148527) (lf 15906676909) (lf 86321931657363)) (node (lf 51129505521691) (lf 14832738445) (lf 16577781943) (lf 51129505521691)) (node (lf 125905424130211) (lf 16846151899) (lf 3440913) (lf 125905424130211))) (node (node (lf 2751668233) (lf 3959840787) (lf 108203214782563847118798918) (lf 3506553)) (node (lf 47832447000599) (lf 140200551833759) (lf 140203773485287) (lf 47832447000599)) (node (lf 1302559) (lf 5839151123) (lf 17114816699) (lf 1302559)) (node (lf 100616656707747) (lf 139103053766869) (lf 3309873) (lf 100616656707747))) (node (node (lf 918828891648401540) (lf 105015642742935) (lf 860263) (lf 1376296)) (node (lf 1253401) (lf 46734412128261) (lf 13651140118577370775602) (lf 1253401)) (node (lf 123705863954589) (lf 9003002018649834406036) (lf 140204310388927) (lf 123705863954589)) (node (lf 128104447402149) (lf 53332690001951) (lf 3260747) (lf 128104447402149))) (node (node (lf 14027071633) (lf 105016045559979) (lf 15906726115) (lf 2080894)) (node (lf 7969822190145161576584) (lf 181426532859980) (lf 16980549845) (lf 7969822190145161576584)) (node (lf 11476967587) (lf 123709622509781) (lf 3326211) (lf 11476967587)) (node (lf 1053944579064430763) (lf 123710025113761) (lf 3539287) (lf 1053944579064430763))))) (node (node (node (node (lf 1204357) (lf 59927477723149) (lf 1013431976714764448) (lf 3514795)) (node (lf 12013723795) (lf 68723570860077) (lf 68726792478765) (lf 138552693194836)) (node (lf 50031738724379) (lf 1679437) (lf 974935) (lf 50031738724379)) (node (lf 15235080355) (lf 119311374647448) (lf 3490053) (lf 15235080355))) (node (node (lf 13221666949) (lf 12819226791) (lf 13134568226422340206660) (lf 3482023)) (node (lf 117108257235077) (lf 12819325111) (lf 139104127590573) (lf 117108257235077)) (node (lf 85837127663781805736280076) (lf 6510223377) (lf 8389615707) (lf 85837127663781805736280076)) (node (lf 1026915284114751620) (lf 51133398294557) (lf 3277083) (lf 1026915284114751620))) (node (node (lf 92368641532036) (lf 1499191) (lf 128108608413863) (lf 3416479)) (node (lf 10256777044239291965458) (lf 12752224440) (lf 15973843152) (lf 10256777044239291965458)) (node (lf 10671579287) (lf 981902380739747986) (lf 139104664395965) (lf 10671579287)) (node (lf 127005875364007) (lf 139103322218701) (lf 3359035) (lf 127005875364007))) (node (node (lf 1433745) (lf 9076626847213796245654) (lf 7047258153) (lf 138549740404776)) (node (lf 1261025489527685128) (lf 116561924366468) (lf 2007219) (lf 1261025489527685128)) (node (lf 10805813393) (lf 12618104422856248672278) (lf 1148555360443547838) (lf 10805813393)) (node (lf 1044936279962468488) (lf 140202833862871) (lf 3244369) (lf 1044936279962468488)))) (node (node (node (lf 1089541) (lf 103915460010125) (lf 1859683) (lf 3457381)) (node (lf 15944596496403) (lf 16980091067) (lf 15906726117) (lf 139652339056726)) (node (lf 120409073885339) (lf 14027432133) (lf 7986798679) (lf 120409073885339)) (node (lf 24741763391523) (lf 6241869907) (lf 3383707) (lf 24741763391523))) (node (node (lf 1140924421) (lf 26941189365801) (lf 130307766132901) (lf 3506547)) (node (lf 954848892909928580) (lf 12819292335) (lf 1648386740300103726) (lf 954848892909928580)) (node (lf 121506840682637) (lf 15101206673) (lf 8255135803) (lf 121506840682637)) (node (lf 30239321546787) (lf 53332555702301) (lf 3178789) (lf 30239321546787))) (node (node (lf 24740957888517) (lf 11437260579116744491030) (lf 9076843046387410583718) (lf 3441023)) (node (lf 118208171548823) (lf 1613893) (lf 974931) (lf 118208171548823)) (node (lf 14966841503) (lf 1531274456545771588) (lf 1139548161054572732) (lf 14966841503)) (node (lf 1384489) (lf 139103053717661) (lf 3375433) (lf 1384489))) (node (node (lf 3288473609) (lf 12416639129) (lf 15638241449) (lf 1523770)) (node (lf 119307817394325) (lf 1753287) (lf 2023603) (lf 119307817394325)) (node (lf 123705863905425) (lf 122610110881943) (lf 1040481) (lf 123705863905425)) (node (lf 58827026571307) (lf 140202699579551) (lf 3473749) (lf 58827026571307)))) (node (node (node (lf 78582687194285503361908741) (lf 1062952877763625100) (lf 7181492323) (lf 3408231)) (node (lf 46731190542357) (lf 139100905906333) (lf 139104127639725) (lf 46731190542357)) (node (lf 981886983818403986) (lf 15906480325) (lf 17114783959) (lf 981886983818403986)) (node (lf 55528357404677) (lf 14832853203) (lf 3260687) (lf 55528357404677))) (node (node (lf 22541666230281) (lf 3959873587) (lf 9003074083391570215076) (lf 3424633)) (node (lf 47830433718291) (lf 17114325151) (lf 17114718439) (lf 47830433718291)) (node (lf 8117414157133615939732) (lf 6107603027) (lf 16980598971) (lf 8117414157133615939732)) (node (lf 56628540153895) (lf 123709890978005) (lf 3457321) (lf 56628540153895))) (node (node (lf 112711552868493) (lf 11437512784544503480342) (lf 7047274597) (lf 117657945423896)) (node (lf 819742003801809042) (lf 5704818693) (lf 811091) (lf 819742003801809042)) (node (lf 18143888220177) (lf 121510330785941) (lf 115457101795695841518534718) (lf 18143888220177)) (node (lf 10920940892388331929608) (lf 1826911) (lf 3490121) (lf 10920940892388331929608))) (node (node (lf 5436219409) (lf 94905178124558541550665770) (lf 8255299691) (lf 1867876)) (node (lf 7969714099905612644488) (lf 1477237857080344584) (lf 1859763) (lf 7969714099905612644488)) (node (lf 2617548835) (lf 9076798002144061571222) (lf 3227907) (lf 2617548835)) (node (lf 129204227498147) (lf 1843297) (lf 3408215) (lf 129204227498147)))) (node (node (node (lf 10000375941) (lf 7449468967) (lf 15772475619) (lf 3441003)) (node (lf 117108257235091) (lf 34638576148511) (lf 16980484301) (lf 117108257235091)) (node (lf 15944730714125) (lf 8707854109071898083468) (lf 16577650871) (lf 15944730714125)) (node (lf 125905692598437) (lf 14967070875) (lf 3211543) (lf 125905692598437))) (node (node (lf 84122371432581) (lf 12550856883) (lf 108203214782563847118798886) (lf 3539321)) (node (lf 47832446984211) (lf 9371806279240076607646) (lf 1144045712696983726) (lf 47832446984211)) (node (lf 4228128799) (lf 14430150867) (lf 2072701) (lf 4228128799)) (node (lf 100617059377319) (lf 139103053766813) (lf 3359031) (lf 100617059377319))) (node (node (lf 918828892453732493) (lf 135802505322647) (lf 7047274537) (lf 100066832859176)) (node (lf 18143619768341) (lf 125908377247941) (lf 2023669) (lf 18143619768341)) (node (lf 10805829785) (lf 9002984002601856041108) (lf 140204310257855) (lf 10805829785)) (node (lf 128105521160357) (lf 69825364418591) (lf 3342667) (lf 128105521160357))) (node (node (lf 936836693155217544) (lf 9224227824150620029098) (lf 16846266603) (lf 117659958689846)) (node (lf 7969822190145161560200) (lf 1794253) (lf 16443547861) (lf 7969822190145161560200)) (node (lf 12013838499) (lf 119311441764505) (lf 3350935) (lf 12013838499)) (node (lf 1053944579064422562) (lf 123709890961617) (lf 3359067) (lf 1053944579064422562))))) (node (node (node (node (lf 1335429) (lf 90673421238059478307651596) (lf 1013431976714698912) (lf 3375461)) (node (lf 14161207443) (lf 68723570860061) (lf 68726792429613) (lf 139652204838996)) (node (lf 10404368998033204142098) (lf 6241755205) (lf 974903) (lf 10404368998033204142098)) (node (lf 12013887651) (lf 123159866687640) (lf 3514795) (lf 12013887651))) (node (node (lf 13221798021) (lf 16040452263) (lf 13134568226422340206628) (lf 3359091)) (node (lf 117108525670533) (lf 12819325103) (lf 9298226494919463764140) (lf 117108525670533)) (node (lf 85837127663780156267462668) (lf 1513262256791060496) (lf 8389615675) (lf 85837127663780156267462668)) (node (lf 1026915284316102788) (lf 68725718605853) (lf 3522845) (lf 1026915284316102788))) (node (node (lf 92369178402948) (lf 34638307680279) (lf 9076870068535266394310) (lf 3441021)) (node (lf 100615582834835) (lf 12752224416) (lf 15973810384) (lf 100615582834835)) (node (lf 14966579355) (lf 1744981) (lf 139104127525053) (lf 14966579355)) (node (lf 819750800968704162) (lf 123709890863261) (lf 3440955) (lf 819750800968704162))) (node (node (lf 1433759) (lf 9076653869361651826838) (lf 860201) (lf 1409068)) (node (lf 1261025489527668744) (lf 125358017388676) (lf 2056439) (lf 1261025489527668744)) (node (lf 123705863938193) (lf 12618104419007622332438) (lf 1148555359906676926) (lf 123705863938193)) (node (lf 1044936279962452104) (lf 123710025162911) (lf 3375445) (lf 1044936279962452104)))) (node (node (node (lf 1409359877) (lf 1062952877763674276) (lf 6913040483) (lf 3506533)) (node (lf 46730922074131) (lf 12684992669) (lf 16980484331) (lf 138553766936676)) (node (lf 120409073901723) (lf 14832771277) (lf 7986798647) (lf 120409073901723)) (node (lf 55528357404707) (lf 6241869851) (lf 3162383) (lf 55528357404707))) (node (node (lf 22541666164741) (lf 26941055115281) (lf 9003074085041039229124) (lf 3252619)) (node (lf 954848893111279748) (lf 12819292319) (lf 16040943847) (lf 954848893111279748)) (node (lf 103914386137229) (lf 123159329734800) (lf 17114833147) (lf 103914386137229)) (node (lf 56627600613411) (lf 51132995575837) (lf 3211559) (lf 56627600613411))) (node (node (lf 42334217805837) (lf 11437512784544503578662) (lf 9076870068535266164902) (lf 92369177608216)) (node (lf 118209782161559) (lf 5704884293) (lf 974899) (lf 118209782161559)) (node (lf 8191210140627843104918) (lf 1531274456545771540) (lf 1139548160517701820) (lf 8191210140627843104918)) (node (lf 22542605918217) (lf 139103053652125) (lf 3408201) (lf 22542605918217))) (node (node (lf 5435957257) (lf 101717107875993) (lf 128108541542568) (lf 1736788)) (node (lf 119307280490633) (lf 1884359) (lf 2056419) (lf 119307280490633)) (node (lf 15100813465) (lf 118211661586583) (lf 1024097) (lf 15100813465)) (node (lf 32438613270563) (lf 1008928926708973726) (lf 3490133) (lf 32438613270563)))) (node (node (node (lf 10000343173) (lf 4228259887) (lf 6913024035) (lf 3424615)) (node (lf 46730922074117) (lf 1135011022429847708) (lf 16980484325) (lf 46730922074117)) (node (lf 981886983952621714) (lf 13758931085) (lf 17114783927) (lf 981886983952621714)) (node (lf 10773348923200854310916) (lf 16846135515) (lf 3293455) (lf 10773348923200854310916))) (node (node (lf 1677860873) (lf 3691405331) (lf 9003074085041038983332) (lf 3449251)) (node (lf 30238650343447) (lf 140200551866543) (lf 16040911023) (lf 30238650343447)) (node (lf 8117414157133615939724) (lf 5704933395) (lf 17114816747) (lf 8117414157133615939724)) (node (lf 56628540137507) (lf 139103322218715) (lf 3522857) (lf 56628540137507))) (node (node (lf 95118293049477) (lf 105015642841255) (lf 7047274597) (lf 1277980)) (node (lf 963857191877664914) (lf 6778560517) (lf 811059) (lf 963857191877664914)) (node (lf 53328528777241) (lf 121510599237781) (lf 140204578824383) (lf 53328528777241)) (node (lf 10920940892388331913224) (lf 53332690034775) (lf 3195211) (lf 10920940892388331913224))) (node (node (lf 82209907429036952849055752) (lf 94905178124558541550665754) (lf 109412288176133265261609002) (lf 1884262)) (node (lf 7969822190145161576596) (lf 1477237857751449608) (lf 9224480056518695862450) (lf 7969822190145161576596)) (node (lf 87650737709102135901454371) (lf 9076770979996205891734) (lf 3252619) (lf 87650737709102135901454371)) (node (lf 102816082649251) (lf 123710025212113) (lf 3473751) (lf 102816082649251)))) (node (node (node (lf 11074117765) (lf 7449600047) (lf 15504007331) (lf 3244399)) (node (lf 117108525670547) (lf 69823216705591) (lf 16980484269) (lf 117108525670547)) (node (lf 51129237020685) (lf 1712209) (lf 25233899624) (lf 51129237020685)) (node (lf 125905424130181) (lf 9224371956933029675162) (lf 3277079) (lf 125905424130181))) (node (node (lf 92918464454789) (lf 12282388643) (lf 108203214755541699262988326) (lf 3187075)) (node (lf 47832447049751) (lf 12819341497) (lf 16040960209) (lf 47832447049751)) (node (lf 4228112407) (lf 14698586323) (lf 14020088513050138345532) (lf 4228112407)) (node (lf 127005338443943) (lf 123709890928845) (lf 3473719) (lf 127005338443943))) (node (node (lf 918828892453707908) (lf 7010591510958326464662) (lf 7047274537) (lf 117659019165736)) (node (lf 13745439023113) (lf 125907840311429) (lf 2056437) (lf 13745439023113)) (node (lf 123705863954585) (lf 9003002017000365523092) (lf 140203773386943) (lf 123705863954585)) (node (lf 828755251310133384) (lf 12913288357932669026334) (lf 3440973) (lf 828755251310133384))) (node (node (lf 1543675923) (lf 9224227824150620029082) (lf 9224444023324234498218) (lf 138550679928886)) (node (lf 1269787) (lf 1925325) (lf 138554908639444) (lf 1269787)) (node (lf 15235063971) (lf 123709622509721) (lf 3391749) (lf 15235063971)) (node (lf 1417261) (lf 123709890896033) (lf 3277149) (lf 1417261))))) (node (node (node (node (lf 1335443) (lf 90673421238057828838834188) (lf 1013431976446263456) (lf 3391845)) (node (lf 7748434236364146507923) (lf 68723570745373) (lf 59930162339885) (lf 125358687682646)) (node (lf 120407194837147) (lf 7315628109) (lf 8523800663) (lf 120407194837147)) (node (lf 8338730055520019054755) (lf 1794139) (lf 3522821) (lf 8338730055520019054755))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 13134550210374361710628) (lf 3391859)) (node (lf 702645114753925252) (lf 12819325087) (lf 1957999) (lf 702645114753925252)) (node (lf 85837127663781805736230924) (lf 15101206733) (lf 8523833403) (lf 85837127663781805736230924)) (node (lf 1368103) (lf 53332555767885) (lf 3359011) (lf 1368103))) (node (node (lf 92369178460297) (lf 30239992635415) (lf 9076870068535266394278) (lf 3359103)) (node (lf 118207768879251) (lf 12752191648) (lf 15839592656) (lf 118207768879251)) (node (lf 12819095703) (lf 51132995625029) (lf 1139548161054703836) (lf 12819095703)) (node (lf 1035923583082487970) (lf 139103322218653) (lf 3522875) (lf 1035923583082487970))) (node (node (lf 11678236816) (lf 9076653868811560468630) (lf 15638257893) (lf 125355869110316)) (node (lf 88520954929289) (lf 1630279) (lf 2023651) (lf 88520954929289)) (node (lf 15100813469) (lf 12618104422856248573974) (lf 1148553160883421374) (lf 15100813469)) (node (lf 1400875) (lf 140202833862815) (lf 3391829) (lf 1400875)))) (node (node (node (lf 2483200005) (lf 1062944631225090188) (lf 7181475939) (lf 3539301)) (node (lf 46731190509587) (lf 16980091053) (lf 15906726061) (lf 139653278580836)) (node (lf 120409073868947) (lf 15906513101) (lf 7986667575) (lf 120409073868947)) (node (lf 24741763391493) (lf 104576584825608357357961242) (lf 3211535) (lf 24741763391493))) (node (node (lf 1677795333) (lf 1369121227842879504) (lf 9003074085041039229092) (lf 3375481)) (node (lf 1237015) (lf 17114325175) (lf 17114718443) (lf 1237015)) (node (lf 121506572181645) (lf 1728595) (lf 16980599019) (lf 121506572181645)) (node (lf 30239724216359) (lf 68725718556701) (lf 3227943) (lf 30239724216359))) (node (node (lf 95118293082253) (lf 11437512784544503578646) (lf 9076870067985174806694) (lf 1245208)) (node (lf 118209782145171) (lf 6778626117) (lf 1007715) (lf 118209782145171)) (node (lf 1318945) (lf 1531270608053633044) (lf 1139544861982818492) (lf 1318945)) (node (lf 10920940892388331929636) (lf 8265136760400524181660) (lf 3424585) (lf 10920940892388331929636))) (node (node (lf 3288604689) (lf 12416524441) (lf 1925227) (lf 1753174)) (node (lf 119309428007061) (lf 4765294601) (lf 2056403) (lf 119309428007061)) (node (lf 15100813457) (lf 122609976533143) (lf 3162371) (lf 15100813457)) (node (lf 58827831877675) (lf 1144037465621479582) (lf 3539285) (lf 58827831877675)))) (node (node (node (lf 11074084997) (lf 7449485359) (lf 15504023779) (lf 3457383)) (node (lf 46731190509573) (lf 1564735) (lf 15906676941) (lf 46731190509573)) (node (lf 1286173) (lf 15906611405) (lf 16577781975) (lf 1286173)) (node (lf 95119098552483) (lf 14967070931) (lf 3326223) (lf 95119098552483))) (node (node (lf 2751602697) (lf 3959840803) (lf 1892455) (lf 3473785)) (node (lf 47830836387863) (lf 140200551833775) (lf 17114718383) (lf 47830836387863)) (node (lf 8117414157133615890572) (lf 6107619411) (lf 17114816731) (lf 8117414157133615890572)) (node (lf 10846928735012546469922) (lf 123709890977949) (lf 3522861) (lf 10846928735012546469922))) (node (node (lf 918820095555379332) (lf 105015642841239) (lf 57731273498665) (lf 125354795368476)) (node (lf 963870386419851410) (lf 55531042086981) (lf 679987) (lf 963870386419851410)) (node (lf 53328528777233) (lf 9003002018649834406084) (lf 140204578693311) (lf 53328528777233)) (node (lf 92919941079177) (lf 69825498701911) (lf 3244363) (lf 92919941079177))) (node (node (lf 14026940553) (lf 94905178115550791936065562) (lf 16040960235) (lf 2064508)) (node (lf 7969822186296669536392) (lf 1477237857751433224) (lf 16980549861) (lf 7969822186296669536392)) (node (lf 11208532131) (lf 9076798001593970114710) (lf 3285391) (lf 11208532131)) (node (lf 837765199746654370) (lf 123710025179297) (lf 3490135) (lf 837765199746654370)))) (node (node (node (lf 13221601413) (lf 11745452199) (lf 15772442787) (lf 3285391)) (node (lf 86321931657349) (lf 69823216705583) (lf 15906480301) (lf 86321931657349)) (node (lf 85837127537679366701088780) (lf 6510223437) (lf 2056315) (lf 85837127537679366701088780)) (node (lf 774711505958748292) (lf 1810525) (lf 3408153) (lf 774711505958748292))) (node (node (lf 92919001391241) (lf 12282388627) (lf 108203214782563847118569510) (lf 3219847)) (node (lf 10256632915856673923090) (lf 12819341473) (lf 15906709713) (lf 10256632915856673923090)) (node (lf 6375596055) (lf 14698602707) (lf 139105067049149) (lf 6375596055)) (node (lf 127005875314855) (lf 139103322218709) (lf 3506487) (lf 127005875314855))) (node (node (lf 148437157003280) (lf 9076653869361651925158) (lf 860261) (lf 125355600674856)) (node (lf 1261025489527685140) (lf 125908377182341) (lf 2007267) (lf 1261025489527685140)) (node (lf 15100813471) (lf 1761367) (lf 1148555360443678942) (lf 15100813471)) (node (lf 1044936279962468516) (lf 123710025195735) (lf 3457357) (lf 1044936279962468516))) (node (node (lf 10134659219) (lf 1548349) (lf 1941613) (lf 125356808634426)) (node (lf 32437673631771) (lf 1925339) (lf 1040503) (lf 32437673631771)) (node (lf 11476983971) (lf 123709622493337) (lf 3416479) (lf 11476983971)) (node (lf 59926403964965) (lf 123709622460577) (lf 3211615) (lf 59926403964965))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16e411743b18aee0ec2153c2af054d1da601a80e48ecf0a6c1274765845a0752396c03302a60392388c4950ce5199e24a86668c931414334438f807207421c4c33302060e8c1c7833307120d32000c331066a00040614643851e0b2231fc33307420d322f3c10104ed167e04983a90b3e179a31ec6c50b9918d630784268b3f167c351870c8c5b12842488300884b0644212462b815e0382042c08509e90e9e1d083a705f118a628681b308ae189e206843c88c7118c16887108c470a3c24e854c8c3707b420a85908c33126c180457d866a0d32169c09700960b4c018818f0af9185e0f48574835f1c7c0d7822b03a5180e0d5818b03a11426284824c84fb137413e4601883213d22fdc31706260d7201ec03d00f5139e27d8432889b03ec078837b01ad112622484e70899043e08780088bef123c18045d58a621cb202fc60100bd16be31685ae8b9318fc2ea45718c7e15c22c6c63d0b1905d62e481748027172400945b58b9216d22dbc5c90b6d16a631a85a88b9f18d42e745a78c86169a2bec6430af9160e30185828bbf180c2fb45d38c06174a2cac6230b29177631186168ba3188c2e845998c9216621c7c649071d1646324859089b318ac26c45a98c5213622d3c62709b111d630d84748b33186423a438f8bf60e3a184c5dd061116562ef830882eb16a40ba45918b4e05d203ac59900e9017e2ca805e8b1b163402f45878b22017a009c5870025160e2c180128afb15f400946a985021aa236ac26d0da916ee13785ba8e5b0cf439646e788a61b9a2a7c2330a9d1b4e23586d28d8f09a436341bd88d206f22f8c4f90be1162e10f858a8dcb103421d45938b26017a000c0010dca166a2b8c57100011d8e0d981d08ec307cc106475f85a20bc23aec6370d4e10a22e3c5c90b8d170e32485c28eb7119428e45ed8c9217b23acc03f0aca03ec18c801b00b91d5e28d80d104c11d561ca83910ac51d4e05580f08ea312dc261474f84d20b223a6c30d062e130a218c49908611d2e22f851c8307060c0c0c18109e91d2624c819b08611d1e25384c08c3f018c03082ba8b27187c2c9467b8a06141433d4745893e130a3a1c26f0591051e0a380868693134c1a484268e83031c1b9473f86620d3236ac26104be032436a473d8376097a39dc02101551ce615682ab00cd1cde14b86f68cc3119422c866085730abc16342b7856e0ae40334567834a18ba2b2c03f00f510d62b384e50ac910c621a84df0861111e198836487ab105c20c84ba837b136c26f81bd096a111a19bc33707aa0d822b7c63d0ade000239ac4d306c11cce05783648d771aec1a5473189ca136c364c49b0a8d176e13486c885f3176c17c472f89d20d5a396c3b907391cae19182f48e530a5c133472788d61a3a392c4e504bd1c8e20984150d411c86268834c8e3f02d405885748e3b069c131471785a21c5a2d9c0b90a1e093a2d0c2e9087916262c485a08b1f163c02f4145881a10e208ac145022916062c085b28d5706fc12f422389e21394003807f0d56098c11182608e37140c198851d0d760d3238cc467085d179e04987088aff179c2bf86310a3a132426584270c160d3a303c0cf04c5175e2eb82f88bcf179c30387108c4b18942f34717881a108a38ac0cd06e91c4e1d4870c8e23109c269834e8e1f0b4435a470d85a20d42385c0cd04c11c260aa870780720392382c4dd0dc51c0e29686788e030c2c26346ff8a0217f622c851c8bb3039c0ee45778bfa0be42bb85d88dfb06bc14c824c8df714f426784248df3033413146f78a1a06cc12646f58a0a1472378c1b308ba07422f8c3b90de1069632485f08343068400281a48de705a413782c68ddf13bc37746f1867a0d72377c3570a5e14c416dc2db06011bb606583728dd713dc24a85468dd3032403346e7881a1092372c63f0ae11b8e2a6854b0dbb123424d86dc80db0bcc03682f08dc3149c13945e98c6a17a22a7c509053a093a2a6c54d09ba153a2eac5d505f10a9e28a8260854b0a9415346df8a5e1b7629883008db713e41e582910a951a6615886988db3078c0bb81e48daf0a8c13046d58376019a369c19b03c91b462a484e304f91b3e18983110a8d1b3629685468b03160431b46cb837208f413142a7854e019a305c60b0c4617aa364c1bb0d920aac132c4eb04c91b26155825c8d8f06ec0f145a58b12169234dc69b0c0d1b1632186068d8715b433b46c183ca078c0bb81a28d7f12742a444a389ee128c2a446bd869e1aee35186308d73103422984268d6f026c00446b586620d3a304c6350c111ace02f82f90b1e18fc2ea464b86760dd22e0c5890b81191e32486468c2b185431a864a8c6718d431941438c2218ba040c1430102034a358c1b308750dc619d83708c4b190c2cf45ed8c4a13622ddc15b058d165e286843b09aa09422bdc05f0af6165a2c5c17f039116162dd858b042318bc28e41fb8b0a17b20bcc213042205e40fd46418c861902357c6ad0c5d184632486108d5b19242dd46ab8012071c03f82628d53049c090804b020203fc2bac00100be15c431f858e8ae700042ba85728d4f188c30546a5867e0dda351c6430bcd1a8600082f90ae618b42eb469f8a7a19042bf869d8c6214722bcc0010af615e234dc6430c611a6615980668d2f11a40df81e28d2b06cc21d84d504991a4e1b184d7049d) (q (ReplayFast.packedGroup 6 0x171e230851c805f117401745c18466171c2e0824d04e6069c3c7456785161f9a13cc279044207da1b9c46b06e50d9e1b385670a391a9628182e908b210f209dc13b0d491dee28081430b41188631084aa8d5f125c26345b38a3a1abc2d9439987320fc2171c2e30ced050e0a1851c8c4b18943bd46078126181a197c0af065e0dda3cac50f0f291e6e29a83008f330ea438d4785831606b430d471d87520482312c6250e7d024604a8090862b08dc0f686e0803f0c5400f45e18e3a10ba244c7850c5d120e244848305f116362c685e106491e5605c86ad034a1e542d9441789d21dda0e0c41708ce1c6421681c10ebb009400442d989361d02048c2d906a1004e04880128e67117c3ae44578a02115a283c50d0a0d0ade28a82b68c6b146c31a430f861a0c3c2a6401385aa004a387c50b0f35008e27c802288af115c3cc450788ae1fca1ebc50707ad1be627b87e8817f142c05f46d78a161fda2d0c50b0b4118d613586d6843f05a43e040cf8a36033a0e0c519038105fe10f817e8c4f146c37c423186621c3c2f282e9034a1ccc11841d3807601ea017c03903a5004e0258193005e004c31a42318c22103431382310bd9173e1d682d7069501d62e780748fef0cc43ee40bf88aa02fa355c5190d550b8e27b8672803f007c17143738932131a067c341019e0dca0eac03908ca075210cc21908751fae37587eb0f450c1e18283068f1b181421147758eea1e320a2c453028913660fd84d88f371174174879a8feb0ee416d47f383661b923f8c1b30a110c1e18384288ee3112c22281770ee11a6e37f82d10d351fbe16886b881ef03dc34747ed8ba218da3c7c1e7030d16b62b885ad036d02b616880ac87af0f5c3c747eb86221fa21f7c3ef06ed1fa63d1849505c6009438c47e78a6615223f2c099013e00223c4c52f0f11070620e81c08fab1f5433c43eb87d6158a251c28f09450fae1f5806682b705a40ad80668daf033436b40cb81ea03ec065803f00cd1b560c2847c8383070422542b7856e1b523c0c2910f01005e0df80170ae91b3e315837689f713ec1e484a10d991a9609e80e286b30fa4352401980320b92011c35706b21b3c01147e380ee078a3f0c39909e91f7e14585488fbb0ba41b047db846609320bfc17f03891f6627783768e17146c385424b8366092a284c2330a111f5e1bd83708ebb0b443ae851c846b1b1438b40b1846a02c412842538ce6118432c424b84a6133412547d58a0e19ba395c4d50992093234dc69b0d7115f601b872a8a130a74284408d811a15f23e9c4f10b451f46262830f09811f3e17683768b730b442dc47cd891a1532310c05f0c411f2e219831105c51f260ed84c08e831234180459d86821d022c9c5930b3a030a3e3c26b04c10bc62e982f08bef127c2fb47c58e0613e43e1c3b90a8d1f06137803f01e103de28580f68d27143c34947878a1e1e1a34ac50d0d290e2629583888f17142c3c5478184d21e0230dc2370c35088e00182228e2f115438b47158a361c5238cc4170e31099628d82648f6b146c3da47a3892a1e8a333c49d0ccd1efe110822708f90d3e1c883f0817f103419882e905a210f405f834e81ef0ba4198840d08aa0b4421386050c1a06942e981fb06ca0bcc1a780af0052022407b4493892615223bdc0b90ef517d60d985f48f7b018401f80d701f117d622e85f48f170694308878b06c91e0616187810e71124624885488eaf1ce43ab80668f770a441e6854c8f730a3c16147b781261c4a313c4550c4d16660f785988f6b0d0406783768b43115420685a08f670c8c17b47b1859e0b5435047af803207720efc23f01a9005e0ef801703c5175e2eb83648f5b0a8c16145a3856212dc2b041058b26168c35981050a5209d23d5c41b095a113a3d4c04301f1005607a801501f1110e22182ec8c0f0ebc39f4265847e181a12ec26504b91e9e14082748ec3123c3b045b9869e134c211440f881e16e23d2c1cf0b03160428e46e98a321ba23d1c467082e1e8627b842c8f3f15ac381479d82c21d0a3cdc5d706c11e660c887978bfe1b9a3bcc2e906c2069431786fe8bff1b1434e45f98c821a8c1a584d10a79053e0a782c687bb17fc1ee45f58a1a02e417485f506ca135c26982510ef210f22fac50d0bf217d42e085dd04a2135421e479589ae0d923c9c50d01721e461748446849316242da824901c51e0e04585728c7b108c31e82f0817f17742f5407d80fa02fa11ec23d0a320704133471d8f0610b2118c2310e391e3e19883608f1b0cec1ab478b89a610e23c4c41b09e91e1e05c85b309ae0d8a3c2c61108711e0e01282e2815b115420680ac8be70ba421c41cd8a620ee42a540ad8be617d436285d10bba109c17981cd087902a6054800301591e060b182c88eff0cc41a683610d4617ca305c4230c160d2a3bec63b0b121c223bdc15501bd1b5e11d86d68ef317742de477786ae1dd61ac802380460b92041c08301ad00b6016809101c91ba6135873904be09840e186e88edb12043b64575847a08fc00440b7816e02cc2ba474586521d123b9c48508491dc611281c48edf108c269834a88e311c42f6429b85360a642c3476d881e1092258c4b10985169e11b84110b4d1dae20784228dfb08cc37e4767846602d43b345d789a610f22dcc5d7082215ca124c24903a515de11986f6845f) (ReplayFast.packedGroup 6 0x18bc2e1863105a6098405b80c30c9e16d40d2853f0dba13dc13581c1034e05dc37d819f0eba1d2400e87a3052e0c6c38583270cde0ba41eb40c38b6a162401c80930e5a03840e881af0e9202bc0d387290cd102de3818119031214cc33580a70cda13fc3ad863105a618ec2da858909aa08cc11b82390cd215c42cd81cf0c9e00e4049872d03aa0394070822b02a202dc06141cf814e19b438184ff0eb618ec2da862f0c22069423286dd02320624296853109ca13bc27884ed09ee09ac0e081a702ee1bec0e7875d045610b43d1858f08861a9409c83ef0cdd07061318627015e0bac0e0866e86170a5c14e866904d6097a16ec3270811088e111865883831e440e042618006001c0cf42238dbe1b74276846b0e021e820c3c79f0fd1046605387030a5a14c429785330a3e13b427b84ff0cd619b43168301086610bc18182cb06160c4416e84510ad615343dd827f051e195438c846b0cca19640fc86690a3a18bc31d86310c72170c2c486a30ba6061c32780390126039417b86bd06a21cb40a881190b1a135c0f48276830f09ac0b68187044602aa0fcc4ff0b0a1fc20c3c4f109da09ac13080c9019a03141cc8009080a0e0407d82db0086061c03181f885b70964163426184d6139427784f104c2098c07a82ad08860fbc1cc83810809029e298852f09da13dc16d80a70c5a10ca053c4a108561b7c1e4854d06ba1c0c14880a6894314bc29882db10110d76297853105b613b423584950f41029e2b584f7077e029c1bf86ee814f14bc29882db09de13b427b83bf06ba0c0405384a109ce1534010828f033d2026298852f09da1e8425083008efb024c3be851c848f1354123843c900f135412386a48fc30e5c3f045c18a3a170431d480582be019a178c2cb05e11dd619d877490070cac34c47ed880601e420047e9878615321adc5f106b60fb41bf477b877e152a3bcc067096a13123a4c2810b7d005e23480168463142c118459184de1642378c50b0ef11afe22e86be835706340d545a384de168a1a0c26f06811a5e13587e88ce3142c3ee46298a1617f222ac4550ef516ae0b4856487e711ac3a4438187e60e021e8c3f307a10f3e1f983ce870b0fcc1c2432d87e60cb21f6c3f307d9101e2038670880b10143384403880619c2200c4010ce11026204867082d705ac338416f82de19c20acc1590ce105760ae867082bf057c33843df87be19c21dbc3b70ce10ed61da867087670ecc338416d82da19c21fbc3f70ce10de61bc867086fb0df433843fd87fa19c21fdc3fb0ce10ffe1ff867086570cac33843f987f219c21fac3f50ce10f961f2867087cf0f9c33843e187c219c21f1c3e30ce10c9e1938670877b0ef433843c5878a19c21e1c3c30ce10f061e0867082cb059433843c7878e19c21bfc37f0ce10efe1df867082cf059c338456f88ca00e417a87ed0a3906562b785ab0329176637882ef0c51029e0038005014d168e0ad81bb0bb2176a1a0c3410d2d0fae2d183ea8453170c3568233049a09cc0d381e7045110de32086a3050e0ebc21b478f84661e3a400c5a300cd1ffe06485bc8e33125438c46bd8d7a14723fec4b30abd177e13485de8ff7056c16347f98a5e106c256847c8fef11a424687c3895a13022dfc3150b7d18ae0ad80f88a3313e429887c2802f06fc28c80170d2e098c014862a8fd31fa43f9c2c30556056a1a0c341007e1ce23f5c739058d0ae615782b88fd309ac164449189ee12423e9c0c904b9153e05c854e8c970bb43254715816603822ebc1a50c22175a133c51904cd16fe14085be8e0b064439945758aea03341358014835f16d42c4872d007206bc07043cb85220f2c38286da87df146c38a80cd06fa0fba225c4690a3206fc22547cf87a6154a33ac4b7056210d221bc7210a79089e21b82268b2310dc2c84341868219d23d6c4370f9d07060e086748f571fac33a47718ee219d237cc6f90ce91e263c48674802f005c33a47a98f5619d211ec23d0ce91c6638c86748f471e8c33a46e98dd219d20dec1bd0ce9198621b8660844710dc11141c3838619d225ac4b50ce911062208674897312e433a44ad895a19d220ec41d0ce906fe0df86748a23144433a45178a2e19d2234c4690ce911b621b846c8a33146433a458b886e162a0e3c437038d072621b81c8889f113c33a4449889219d2225c44b0ce911162228674896712cc33a441b883619d225dc43709750bb621b82ec8d2f1a5c33a446788ce19d23d2c29705851e762f6862e8ec711ac26346fb8f4a01ac0e846bf80721d8a355c4e509b61afa2eec545098509ee137828b0bb9089e11384ba84770a8c11d827a89270a3c24940e982b603a42ed43eb8a261a641f5461785221e7215cc26905721454379815b0fa60ada2efc28b0f59164624a846b098213dc06285db02b60ae416384bb07aa1ce417e821f013617821ecc5130ac106ae20881ab03da16420d7c603035d0dd636286410df500c6232850303660ba438786a5066e10fc1ec84d5082a104c3958251043a02ec0184115873604521a0c469002e1aaa063c341018e0dd2018c57d0d66163c18f857100620bd22eec2c9058605a415245bf8a4e09d437080ff0202185a2dec0150f5104f62de85bf0bba177c38740c184a2093409e80c08e5f136c39747e78a0619ba3e0c561044211f23c7c5250bd9))) (q (ReplayFast.packedGroup 6 0x11d21eec4f704461e8c3fa83dc8337066c3324473865a1f8c031807708e31b640e4443d88be19ca21cc233053a1b82218c4310cc90f7603687aa8797190c33243a38366143435686110d62165c20a871e87431f6c335438f8aee19aa1b8c329098d0d7e1e486c886bb064432c4349851e1992071c4e70ced01c6340868d0796195a01ac6390ba618ec2c4803505ea01c4071434186f20dc219bc45f06b9068e28082e90872086c0d185ad0b620ce402f8365027e1f7210ec3a10695086610e82188633121c240845f05a20d220fcc45b03f10c5614085270f4e0c54080420186660e8c1a5412585a20d442f785eb0b4a1a9c3f7871703260634243820102020492188c4570cb10b6e1e5866c857314bc24842b7853a1702153c08106ed0a8e31f86a084db11cc238426588a617fc35c425987a61bc2007c16900f50036006800f03a1050e282845b02860956282845b0d610766232838e83af129c3e78404837f19d413084048373069c37281be834710e421e821b036d00f622a803d07dd04c609886d68177143c0d286110bae0cdc21e80bb0e4506761dc8531067a008a0ccc04b0092065e11985be82fb05ec40282c682f705bc163415b858e0b0c0b3829482630f4c20340f7804a1eba074c5690ced039e2e483dc817f040c07f86b2814307f40d1403d843616b200ec01d04da075c07386ee803b02fc136803d003a033428d8265056e1b2c0108008803b04c400e835f018a02fc050819d0011028600e826d014203a41a080bf03120ae407b413184da02fc0cc834105720284074801d031203de07b856b0d1503de2b580f681d3007401e826d055a05b415c80c98e0213941f883910e720cac204401d8192007411f826d018a0a9c01e825d01420d141c08254819303a401e826d055a02841a280bf000a05ec0cb819902fa0ae41c084e503820954188873904b6159418c805d0c2e04c427e84050fc20fc200ec0e904da02841a280bf00121fac00e8381065500f613681bb02b60b6c064401d803a00f2064c1bb02b61d3c05f82b701920a8c1578739004209b40dd815b01f207640dc80a1068a096436087e5017e0d0439d8591052909660dd815b017e09b4321820b0aca09642b681c084b31a442b581c0819306ec0ad85a2814309b405086c702b616ac12c80c9001208fc06280f9054e168c342856b06fa09522d1c26d058d032605086c7017e09b406442598b561b1c05f826d0b46032601082b7019209622d5c26d0db10ab615687d28b47168c004425980ce078c12c86f286bf09b41af40a1817e076413680a10c5616ac010801d05721a142b5816d09ca03ec39c81c10ac916ae05f81d904da00240bd81970c4e0ae4342856b0ad205b427286830e721e0419587290b5518ae136823f018a09942ed825d054e056c34280f90ad60952050c0a1057219e2050c6b70b4609b42b5837f0c56028437d80088e0305b427281d50e711bee0b680bf04da065c272873906561d6420446b7817e09b401082b90c5615ac33c463d859e121c31e462b82da0dfc07d45a3818a026c15b435f8bb618aa15bc26d0bb6056c07842558e7202fc2ed815b04da075c0788021062207042b2820b025a1ca20ebc0bf04da075c01f873904b902fe12a86790ad609b412a85a30e9e1bec0dc86b70e0203e407880bf058e1ce41be81c10fca159400d83190ad201741478688817f168c35b826d0e0203c404486fb034e09541a081e50e320adc05f8726856f1c64380826d0b460d0437d86b701e202240d380bf06be168c3a7826d0d6e1c0407880f9056e0b1c39c812d038216aa1afc70104da168c12a86b701e203e415b82c703ca1ce41af81c108d615a42b2868d0036190c394c05d06330c640a547198e0209b42d186b701f20adc1bf866c8d6f1bec0dd80c904b21bcc03342b786be168c13686fb058e06e439c8259007e087c35b80f884ab095415b82af0de51ade1c080a30d6d1c2e1c883ec84ab09b438081dd0b4609541634701807e1ce413685a3058d1bee13681dd0b461bbe01f87ea82bb05ac0ae80668dbb13e43bd462d8706100a0a5c2fb064e10140a583f08b1f0c9c2024363867202ec1b1453f8e22152228fc133003604d2273c66b04f7193c13d865889cb05b4163431184d20c4416144a1897e151a244c2910f99110e28d87390e7a1d5a217c3350d4110b624384810859104622f82d1084616e4214876b09a61044007808f069615e41d183ad05f10d2635186c506960d441998335012e0d24216c18d0d4110ae35186c50edd109e27c83bf0a8d0ffe23684c087df116431482e90911029e1f080a687af0ed41ccc3c306010d760c982d5084d0c6e05d836486231ce40b7874e8203040408186a084c3057c0b78066844701b437541d58656101a0e7c1b300721afc0178603031e08ac116871e83830cac1ff87ea835f0cac261418782ce0edc20241778a260f8c2b1411980da13dc3d540e580c21ffa061c16f02be1de205bc10101160482053c5110ff901b6298852f06021b740c382230232072c1478465014e19b414886550cca14cc335870309fe098427284ed0eb618bc31886390b860b4c2e980b7018619a40fc829d08ce1e8c3b8874905960b9c03640c38a5e14c408c81cb051e0c0427884e50e060624299866b014e19b433282910caa119427f875b0c76) (q (ReplayFast.packedGroup 6 0xd441688672829f09841fe84b0829705b43a14149878e1222037c48d05fa106427b8498806706fc33c84ff0c32089c0e5814b029e0e64111854d06e60a2c14882bd05820c0433986550cd60c0c19382dd00de06442938405098e130c327827107a6129c28e862f0c7618c432385b50d461b142a980330eda0a7c15086b303ae19b41bc846d07e211040a4826683af024c1c4414f8732083a0a5c2270c320c0418183c3064e1fa43dd873106e60a2c32a806f037e19e4327828b04fe0dcc10784ff0cd6149c28e862f0c8e052c14b82bf03ae130a05fc2730f4e07a405f414b837e19e427f851d0c7616240a583d704be130c112817c8297053c016406f8786088c1078731064e0c0c0df867909fe05b416e840506fa0dfc1f8814b02921f1c33786730cd619b4334870505a20cc4119829d09021af428e809700de18ba113c619037e19e4180830307860c9c3f487bb0e62088c107827f05161954339866b0cb2131c2618469044e12ec112840d052a193c009837307ae09a412f43d789fe19a428e829d046618bc2e1843903de0c521b9c4e309e2151a14ac3eb09c906fe14a83d709360dcc24181bf10060f621ebc29508e20a541eb875108ba14b437581bf07ce019c26184c709661574379846c89070a541eb447187ae0cac34c852d08e11176296829508ba0cac34c83d708e31b341ec84db07ce200222ec52d084e0a543a8826107ae06fc20483e30705112e22985010f2d0f662968563086a136c25e86cc852b14b4257848d0896157c26d86cd07b20fec14a43d9895e112c21a83d90d31112e257848d09860f9c246852d07ea0cac366806709be136c3e04295891a130a081c5250b8a191413982750a7a07a408180ff05290c6618c8410814f029c33c443388161034225407f807e01fc3de406382da16f4031817d05920a2c30f434f88120d3c20340918122195220ac3b509510f061e0865487e7059c32a43eb84de19621ecc16f03a90e8e23684c6871f0ef4202436586ca04fc073437387c20c021a3c6310c821b14317850108a6103424284230bda0d1c29e437184d60d243f983ca84fb138c13e43598322121414383748117022c38a401784d2005a1abc409080a0f7c1c1434d88ce1f0a189c3270d5d0c3e17681bc852b15ec241429382de0b22147c1c1098d039607c8300819305b407280c8851b06d40d6865a84f311742f941e388e2078a0f9c41f03e611f212ac5050b65094619a808f0699092e297824a83fb0c4c18b835680bf017c332415b83fa056a125c4930cc909263558664848b07f413c422f86e61992116c3f30cc908ae2fb8664842b1d8433242138f721992107c6230cc908363698664841707f4360404f809e19920f8c1f10cc901760fe805c83e707cc33241f783fa129202ac0550cc9073e1498664833f07f40cf405b83fa016a02cc1fd00b106860fe81f682f305e43324195841e1992029c0530cc9063e0fe81a082ef083433241438426199209dc1fd052903ee247866481f3127c33240b5893a1992058c20b0cc90246146866480df170c18a403380661d92017c5050366116c28e862f0d5a02c431d85b50b1206cc01c86bf039e00bc301818f049608b411585730276161a02fc06d094500c61168620801b017c22d85050b0a19cc006803102da01bc1be80910cf215a43f8867705c619ac388806d0fbd02461f18403080e0c34048829705520e3a048c51302ee1d543cd407f81f201fc07d407185161b42037c1b308b61414337851d0c5e1844174843e80bf10340a1403180e215b4286862f0c22141c171867700de1434317861104aa134c20586ad08b61a540d98597015e141421f85070c72174c31886a3034a0244006828b0cd61c440fc867900da151c1cf80b5031210cc165834b0cda017c018866e816b07e433c82970366116c0e8806d00620bbc337834b07b219b4257849080e315b4286862f0c22141c171806f0cee01b429f406f8a1a18bc308850700de15b4346406f80de143431786110a0e1ab422d8695052e14140d9843f05ce165c05786390ba6069429681cb08da00c4343851307b20d641f584af05b20dc4180406f8a1a18bc30885070ad61a3a02fc37b0a26192a006c45b0a0a14743278071084206cc22d85050c5e18ec35686110162165c12a8695082a06cc2da802f042a02d42da85890366116c35f81cf00be01bc383800d0329017e02f822e81bb09c416340db869a024c32a409188b614142c0407180e218bc28640718c9e092403886110a0e1a340d9845b0d5a165c34a824504aa072c12180dd0a1219fc14582710aed01c622d85050a3a06cc22d81cb0c5e18ec31886ad0c2216d435186950b2e0954283841508261a340178215039e01c423686650cce01a4263828f061e0cb2038c61103661ab42cb80b50a0e1a542c480db074615ec384809100e1092632785690ada050c06ec1b308b6141426a840d0d1e17f431786ad0c221cac128843f052e02bc05c82e70d0e05dc28983e30fb1036e2da80dd01b6003412482150e3d15de35687a50ded143622d86f489f70c7c31e44e78c2a06e2254c3df0805033e1ef833f019e0e74201815f0221126623585e0835f06bc03343a78e8a199204ac4990cc9024604a83a70c7e024435944918aa213ec3e2830088eb0ecc18041458a0205120f5c4a903d6) (ReplayFast.packedGroup 6 0x13fc00b8223017f10f4059c51d0c72174c336875f0ce501961bb8065010101f600083b5067e14c41ef839d00b2005c111835704c205bc059847f0a8e15341b9807d09b606f4160844301021eb2059c0b300020ed400b8059006a19540df867909fe193c11180ac816700041da801700b20d5c2288459018502b6039808b8a3a18c435186c50cda16e4339407d898e130c23684b480e7024c336403580020ed429882910a96138426d81670592016400b820f05f606fc1ab832b006a0b141cd810b020e042439c862d0576034c138830f06ed01660008531076a06fc0b6805906fa1f54175807305220b6c2a6854b059211fc26f84db01de04cc1cd8187097e12f422284590a3a18c436287170e2101ce32a8001076a06fc02c837d0faa036400b820f04460e1c33c86730cda00f4145827b0a9a064423f873280b300041da816d002e083c111838705f606fc33c84150812100c3ea832b073600d432a8059058a0a9401e405980020ed4111820f002e05b420a840305f61024195839b006a19540df87d5070e19e4145803d8ce619b4335866f0a4e0cc4168845f0a3a1af43188097011e1a8c36285a70af2173c208848105f100d614881350a3e016200bc001076a088c00b837f0339005e00b84f900020ed411182fb06f21dd200bc001076a088c29881bf0cf213fc32786dd05161b6c32a842708fe083c1c382eb0ce619ac337874b08be18bc31d86310d5a18442c486c50a9e19a403982cb059e0b542f8808900fa196400b84330b421b9c0b982e90e9618bc30885a1034a117c01e81a3016600d203ec4250072022c2074073884610a4219835c80df0c4433940658a360ddc3da80d10221018e19882d10852183c30685b703f61ad42e7834b012e023c08e8207008707b40f786a080671a8c36283188057064c216401b82ba0df406540018002006c3308001003600ac08c801b000200cc232865e8067117c000402b877e088c129401b80361fdc30c801b0fee000422884c7064e0c0200dc459000300cc237848d0a5e109c0a48655029609fc14583490036193c015800100de109c0df867909fe19b433586730126149c206812500260e7c1d683730a8e0f5c26d8269046219bc221832b02de05ec261840508120a5c25383d306d6154c2738262800306fc33c864f0056052c1a4828b02921234297842709fe147431d86310d46162432a853b0cb219b433581f905a6024c01c87070e5a03840a8803b05c6151c1cf80db0e7e023426b84d30002164c0c581ed035205d201dc1910d3500ae0a58349037e19e427f81490caa1234297842705fa1fdc37c851d0c621a8c36286590cda19cc049819108c5006e019814902960a2c13f81bf0cf213fc246852f02da006c3fc87f7095a00ec195802b06fa145c021817f054201cc0318547053e019c110806480c705b41be80430a2e0a2c13f867909fe150c1fa87890b3a0db40898063057a053403380658cd219ac185852700c901ce1be818506e609041fa859c808715d4374402b80760cac3fb81bf05d6010c1fd802b04d60322015c2eb05fa123429784270df21fe420d84ad0fee052c1a4828b04fe06fc33c8669054213ac01581a1048a13fc3358527053a019611482108057063c01540438fee14bc24683730a8e1ba426d82a08077123425684c2805713fc3358527056d006e0b680330292052c1a4828b04fe12342978427037e19e400d837d0caa0bb401d866d0cd203640a7846f0a761964071806f04660a7433982d100861814307860d0c12170c2db8439033201940158193032e0c54190807c805708cc14e8439033201941688527041200ac0cb831500e601f61d6830880570b4404b8583024a00ac1d680be80cb0b4429381ff090e0c5405f80970056160a021c2d1081a08cc29384ff0fde0cdc38b818d03fe121c21c85c50bd216a4100842e8077146c13580cd018e03d400a80aa803700cc246852f084e19b401981e9003a09ac32c81bf0cf213fc246852f084e14ec33782e9003602bc062844706861394056825b04ae0b8c3008672803700cc246852f084e05240a5834903d2007413586590cde06fc064824302da036417e8679008613941f881c1051e1ce41558405098611b41cf8543094e0f54032807d0076074c00d80f080fb067c3e5406580d20ba419884ff0caa00140b8805d00f600a40328097011e15cc2b885e30b3606c42e581a50f160d8409f807c83630bcc17a82cd0649019617484ff0e7e1dfc2f285eb07b618442e8843f05e60bd40d882cd0b19010e135801d00ca018415681c7000e0014021875283d3036433481bf0cf21234297842702960a2c0f484ff0a76089c32c80e30cde149c119833100de19cc206879d0a39089e246852f084e19b20f4c669029f07e4335414b82921954246852f084e0ae42a68549073e136c0a58267029e07a4327869705d60a841138668854312343fc817f0f51089e006846d0e8d07a60df867909fe147431886a30cda19bc049873e829f12342a6814f05920b140a582b9044e09c40f48738844f1234297854909be15340a782c50f7e0ae40df869706fa089c15d829f89c2136c1f286ec84cf052c32c4227829e0b1415281e98656130c263846d0959052e246852f084e19b4246854d037e19e40a5864f073e0ae427f81490caa024c28e86310d46)))) (q (q (ReplayFast.packedGroup 6 0x18c405582d10cd902ae23f839f085619b204fc4c9099619b4168860a80f7140c19886bb0a39018e000831708fe0ecc031846500f60c04115868d08f611dc0c880870d12140c22b851d021a0704317863b0c6205fc0d381a50b6a1b141e981d1084a10a41778734810f0194083817e80f701ec043809f00020c5c0fb847708f604340bf80650cdd021e03d83c100c611941cf85030ce60d6434e407b87660c5c07d830080c70ecc11583c100020c5c23f839f03ee11ec23b807b0d1a197c143806305da021434386290c62190429e84d10a4a1bc433583d3026e059a03dc001062e07dc23b847b010e01ec04fc2ed010a19ba043c3c100020c5c0fb846f08f611dc043809f00c6196204fc503050e000418b81f7073e116428e840d08de11fc3178631034a1b1432084230a7a1344291850305d20b3c1b286f0810f11fc000866300c60bb42068501010a1a2422a862905d2033c22581730c5e086c2558193034a18742d78573036e0ce418d408580ca041c1a0407b80c6043432e806502fd01e6119825480ef05340a5806680c711a4086817f07ea1312022c0010ced0096081817e8047040c099817a8033042c0848300802b00540e78119021a1c0c0b88133026e0a5c0bf8019072205242a582eb09be11142278451034e1924334851d0c5e1ab41d04019839e0464086870302e205340a5806700320c0400081cf021a1c0c08c8171029a05fc1f681330296019c00c8015004207a43fb848d0f9a0a8426084c3022e0da41b7845100ee01e4164827101e6022404f8099001207cc33686730cb20b440c8857e804313e40e687410a9100560e78119021a1c0c0b8814d0296019c00c8133026e05fc0008349004211a400a83ed004613e419d8301010a06143c44023803207a4180848d0542130c173831d0c9202ca00cc49b0652130a00ac02108d211440e7810d0e0604640b882bf057a063c1a4814d0296019c0f4817f07a604cc14b800105f60e441cd839702920bac00a8003000e017417281c5089e137c2798547097e01ec02280190cde1f9c334851d0c5e1ab40d28693015e021c04487990cd9006604d85f0802b0bec22887030002035c00a80230f8a0e1425f80250be200640784025814603b402e800e802b0e0433787e70cd2147431786ad034a1e1c32780f5002a02aa010c1cf021a1c0c08c8171057a063c1a4827f029a052c03381e9026604dc0bf84c10fa2131423f848d0a8201dc1808387072e052417584490302071410581e50312009401085f10cda19ac339843d00c619ba0c0c41d0301073627c81cc83df13e437183c907721b7c0f6c2d90a9107ae24383ab009a0b3c2ca41e987ba12541a641d3831e00d42a6416184de0584164418b831e062c2a641a1873e0ea40c7854c830b06140d041cf8ad6000209ac04f0269071e25381668383106c0a8817f089e0194175415988061fb40ac806682cb05940cc8404837f03ec26141bd824205c20d8c4a70232103406741af8242019a0d5c4dd09b6137c08e847d02e208840d74117822e0f3a0d4c11707a104ee08b813a8157045c055405d822e017202bc11700ad04d609a86548347073c32a415982b219520b2c1650ca9067e1e2865483330edc32a404f809e1952095c12b0ca904be097865480ab015432a409f813e1952052c0a50ca904b6096865482c7058c32a416182c219520cbc2890ca9063e14886548133026432a409d813a1952028c0510ca9062e1e68654825304a432a41878aa20fc20bfc55f0cf105ee2b1867882e3158433c4167886a19e20aec3e70cf1054625c8678829f0ad433c414d856619e20a5c2b10cf105261f48678826f0aa433c4133855e19e2093c55b0cf104962ab8678824312dc33c411d895e19e208cc4b30cf1044e2ac86788223157433c410f8aaa19e2086c5110cf1042e29b8678821314d433c41078a2619e2081c5150cf103a629c867881c30a0409240db8506040a069c4f906b500c610b803081a3142c2eb40cf8a160fba066c4650ef9032e282870480fb0ea403e40478a52011a064c50b04f1031e20981ea80e314cc03840c586660872061c4cd048d02fe11b81aa815b13e41af40a98a1e0d8a045c3490491021624687f88107035c041808481030f8433c404b8242049c025810080fb024c0aa812680d701ac3d9406587c619e2030c4f10e49016e2c386b30ae607bc11c85e680b304dc32a40478902166201ec00101d100d61dd8654804f09841624017800e035411e4001837e19e402c864f000214c41da8017044613fc01a865500e6009c1c182eb008e00f414582a50a9a152c23f84df09b609f41cd8401097e12f422284590115011e00b8059004e0e0c0df8061065605bc1a7403d804e005c0df867900020ed401a865509fe083c11183870079009e0df867909fe01640008531076a005c11183df067e0e7403e831d00ca11fc0138081008e145c1bb82e7017d011e27f84590a3a18c433982350cd9009e01a800105f60ed4107807d0656016c19f853107be0e74111801705c2016405480ad0516043411d85df00ce07d40c78047004e043a056c07d00ca11fc00083b50a62005c0df867900b2193c01a865509fe088c06781c104d2094c05640b384a602ca032c059006a00041ef833f076a14c41ce854709b61534145806505ce01f418e81bf0cf2) (q (ReplayFast.packedGroup 6 0x18bc308805102ce05ec2538107028a0ba433740518a020f4c03280258cde0ba408b401b8ce6016409b807702de0144044801b090a0a1c0bf807b06561404202839f0cd6149434f401b8112014403b816f00b205340a58133026e0a5c339817f00f60cac0128501081a10140878113023a006c26382ed0132020c02986690a3a18bc356866b04661e3c197824e80a70a4c029807481070ecc1de830080a705bc01f80830aca13f402980b1060207741c981830391026600d8297057a19ac0ed851d0a4a0a140bb862f03ce170c13982330cd10226028807702de0cac012840502ca0474031c19f0601014603b813701120a4c028813b00c5020e0b7837f00fd01d60b7832b0706027a028c07700b20224149814d024a0444093806502de04cc19584c3013e004403a809109fa0e0c2b28051025a07dc10f84790105022602c826f00ca044403b816f029a0cac261809f0706006c03a407f84de01fa02cc67700b2196203dc45108a603c202cc6730112121402c80bd017e01640448099020619cc05e8461090a03640ae806508ae01ec08c80ab09da0bac22781c304c2019c19584c3003607dc00b838305b9026633980bd090a026405fc16708ae046204cc673017a0644230848500ca19ec22b851d021a046431d817105d616d42768098817b121403b816f017a115c1958119004902f609980650cf60444093819108c2121422b851d0c7618c42da86c50ee6102c1758099889e069c0ec408981121962031c08100ee0444195806281130164044809900460424085813302ce0c0408c80f9064e0e8a044c059013219cc099806900ca1f9c230851d0c621a8c3378607036219b409980f3002e04243a680888133036404c80bd02ce048413080dc817b036404080dd04c20fe409084c3015306fc072409980ee05bc1958099004a101408c801b0745026619580810222018e1d3809880b30164031864e80d30fcc04882c480c701a40318668814f09ac0534069826619a202cc6770cb20164034867308c202f409c8167002e006c1fa84c280d301a43398059032211842428505026e01dc0b780fb0ca204e4195802507a60194329851d0c5e18c40d280bf0d8a0d64054876d08520e943d8406980b201a43398461017a0f0409c8016817b19cc24280ca80d30fcc339819108c212142828297026e01dc03480fb0ca208cc141852502720cac01283d300ca194c28e862f0c621ab42e181a50d8a0dd437e824f04ea02a418380bd071a041207dc673090a03bc1bf80cb819619b202cc0590ced01ee086810902a205c202cc05900f619340b6837f01de045407d81670806047423a40fb822a057404083010212053c07d811d0356105c0b84115877a0b72077c16d029a045403b407b8ce6016423080ef068a04e400b8167077a053c04440598cb2016433980ef0cda11841d7813902ce019433782d100f503be03b816f01dd0456195816b00ca027a077c13906560e9c0df802501020c0202cc65901220fcc162809107e6090c09b807702960b2413880590332067c09c832b013306fc1804059809e016409a809901de04540ac412981d204a20b5c16b03a9057e084811d010d053e08e83f5037d0356074814f0379018613480a7026609a400e810302be09840dd85db04be018411f802300ca03520bfc46901e105ce1f98137032e0b120abc13304d20b0a0a3c1b50c3504be03b82c4825304dc0bd405589c2138c10a8177028607c4095812f0252013c02a8067058a051c004413f8102008a04fc09f081104f60888404804b101401284c28273129c006811881e3046426287d1065603c2052c3d3038d02760b18066802f059c04080170fa20c040848138802f059c0ae80650fce19bc04083d3000204e426e84ef01d204241808327098607f424b80f90bf60dfc1fb815b058a04ec04e80a5001204f400b846904e104f6174846d04d2045a09cc16700ca19bc3f383d302e203cc08682e9022e05b414a837f0eb610243978639063a0bc208bc6690c9e02e41b34075852e01dc09b8133065619ac3348405081208cc032811106fe19bc262864f08a2095201bc56b007900c62b582ff05fa06a400a852f023a03cc33481b3001a045c27c848d0ace19ac119845b0a02092c2378031052e0934356862f0eb500c60d9817102ce041c1e9870b0cde04f409c82e90dfa00c43108037064615f40ab804900e903ce09980f281eb04cc08e80f3820605c2078c10d00ee006405540ed80ca02140b382e7094e051408c40e7863e07aa06bc6a1020214ac3d340cf85320a6c3c186a8816701940bd40ab823205c2053c133058d027e00d840709860e440c3811080c709ac27240258ad2004200dc03d0023018c24583170602027c00d8063012a11fc1cf8001070e0e441ca8199014e059c012808700220a1c37f86310c8214f429281370cd50046280867d0d121bfc22c871b066201ec174862f0022023c37882cd034a18443918447019e04fc403826d01cd027e18b80630916022200dc06309160c5c00086770036022623a866c8037046409084a700c6122c04a831708fe0c0422c85010dfe18bc30886310c821a8c1a2839f070e06641288287086e17e429e8089002201cc16684cf0a4a148432780cf087619ac350866f0c6a06b414683eb0035018e339845f00c611fc1cf809f0a3a) (ReplayFast.packedGroup 6 0x1a8c16982510029000e361856b003e012401f80030c9e03cc011811d0722003401f801d0a020c041e4830d0cda0004066865880071b0c025864f005e1b0c01f839f009215ac00d801d0a92007c01080410002130415e830d023a002c180803d000619ba00ac5710b3600343568737001a06cc35681a50c22030438782e907a6071c21f4009812200241388021005a0052027c26f008100c600681a50c2219c426980c8800f012400d8007003a063c01f80ad0a3200c2020c00d0042007401f84c7061a11ca00ac04d00420052016c00d012200ac021804d028600b40bb804f0b1601040f0403d80e619b43128668805f0034334864f005e196200ac02b002900d60cc8062803f012400d818f0069005601e801f0285003600a800c80031d8c000405186260002026c19b0001012e02f8000809301b40004007800e14fa023c22f0001010e1168000807f088c000403d8862000201dc20d000100ce24b8000805b0b7c000402b812a0002010c46b0001007624a8000803713dc0004013821604fa006c00d0ced003e0b9866a801b000423385690ada03c2003c4210003000401e856b0001000e083810b029205ea000c01b000219dc27c80030692073438181ec800319dc3368673000e003400780010b3e193a007c66d00060d2400781570cb1003e0008673002a1924229851d0c621a8c3db864e801b000c1b8800f002619a400a8003001a129c05a83fe8027000c32c800f84de0f2c109816900ed001e0038676801302440074007803a001c0e580030e06024405a818b03a6003c13880f50601001e00186590e06024402880b5041e022c0038009002605e4027812b025d004e0488013001d007600a806b000602d40c581d3060204741ff401380aa04743e4400380021b0c0018014801f0b0c164816300ed000e00086c30a0219cc2298003081a0004381800f0396064432785c700de0994317863b0c6211fc24384810c2216242da86a300260554016801d0cd203cc253811d087606b4010866d015a146418040218752024c12882a2803b06442ec4013831e07bc01d866c801f19cc0008003001e196432781550e061404229851d0c5e18ec30885890026040c099826901e6008c16384a7023a05040dc804704ba0524057830101be02b40394013800214040018673001e193c229851d0c7616940aa8669003a11fc009866b026e0a2c03881ef0a9a03f43368073073e047c101871c8027121c23f850108a6147431886a30c5e0554381840d0f6e19b40568013004206340a3401d8ce60004001800f0a02193c229851d0c621a8c00e866b051607bc3db866c803b19cc00085010006003c32784530a3a18c436286e70326063420684230cd218bc3568767003a19b40f787030ce60004001800f0c9e1404229851d081a18c436284230dce06340c9862f0d5a19a43b3801d0cda02b431b815501ce00842a282d9067a014a010c4f904660a0431d85a50c5e170c28c854706020e7c23780b70202035c0918049019d002e26085190015007614086310d4618ec2d2862f0b8618cc0aa83a900fa024c16b81d700961c8402480c700b5003e327800f031e07bc336850108a6147431886a308fe0684046869b05a20314015400f831e07bc336850108a6147411a863080170474180400981d204dc0cb80d5058a05ec0a0809c800f1c0c0a581bc8007000436186730006072c236807b0cd2115c09c847f0981000e381853b0ce6114c06c840d0002020432c826f01c6007433480210cda07bc05680090cde0ba427d800f000e13a400185bb0de60cb4033812102ce130c06982cb05ca002c07b81a7017611fc3c64003803a000a007c703015a0004051805d05ca003c2dd86f3058e020c196806701d61cbc09085dc801f13e400e870300ee052c15f803f00fe003c0f183550941002638180ad09f207bc176810706f61f5c3ba8083000e0674088854500ee0024180402184660a042808453081a0ea4168803300b2184c2e6804d090e1204070808f012e00ac35080430fde06d40ba860e8013026c051835506a6002403a841f020e1b5427a40078e0602b4137801d0042020c001c14d00ee052c15f803f089a000c00380a103920772041c7030b761bcc0d78170810301ac32c407b8e0603cc090826b02661fea03ac01d02d201fa035c18f02c1016619982010a561362026c2d10752103438b860b0c0a183c306860909a20ccc19a85c30b6e07ec3898097009a010c13b827300b2046c07f8219031a0814035805a809b013418f830880b3081c08d827680a713e400082ed00a6041c0a482a70ba9014e1c28776806300c41804051834600d62a4854b006a0b6200dc56d0003000400d404784be077c12e401b803619da012c1070165006e02c8061003601643398053004a05f4163812102ce0fe40ad84c302ce020405440258ce6016403d817f003609bc012804700a20982023c48500a605fc206850100f60b1413f813b0a3a18bc31886c50c8219ac33484230a4a08cc3c7853d068e0e7c182838b0cda0ec400b84a7008d0096034867304de05fc280807b0a3a18bc31886110d460094076864f00e619b41d7870c804b009403a8166804b05fc280867300f609bc1e9802480eb19cc0d8866e80a701ec0bf805302fa1394028c12100a2059a029c26f01d205fc280807b0a3a))) (q (ReplayFast.packedGroup 4 0x24005866f0c0e0ba4336856f063a04cc00a83d30062129c2618011002d0056081813302ce04a4090813b004d0026006864f000600dc280845b0a3a18bc0d283f3001219bc174856f063a0054336838302610056004866f07e60f0400b8405094e0f4c018400987e601940af8009006a163a007c00d0072140422d851d0c621a8c31d85890c5e0bb41158069001619bc30382e90cda15bc18e84c3094e04740908031060209841e9838e80170214032802500e613bc3674007800600dc002800d0c9e19a42fa81390cde021c00c83270066130a000c077065600042628011027900160068003006e140432c864f08b20084028801900c219a437f862f0c7618e431985890ba6001400580070cde0ba405c8795022e1e2c14b80a4800f0034176808500ca041c012866d00e604a414b83af000e19ac11980da801700340d2865900c219a422c800f001219bc3c982e9017201e4336878b052e0f04253801680130064032802502be01dc180832b02c9001600180050011001e0a98768800b003401580210086011c02684c100a20b2c18e832b05ee00a401d81e104d2162c11281c9032a001402b40038d8615ac001807b001a1b0c01f839f0ad6006c00e85670006013c33080d90a02007c02586690cd6196411980070cda147431786310f0a) (q (ReplayFast.packedGroup 2 0x5b40538003000a00dc0068669000219640d98139000e19bc032837d01de059a003c00d08b2140431482e90c5e0344356861101860934352829709a609640b3400182da072c0108001052900160018045001a00dc00180070026040c0998501000a116c28e86310d4618ec2c4862f0a760bb43278039001e) (ReplayFast.packedGroup 0 0x18037000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h88 h90 h96 h100 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u36 := (R (R (R Z4022 u26 26) u90 90) u100 100)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1095,(R Z2482 u128 128),Z3756⟩,⟨(R u65 Z424 65),Z1508,Z2760,Z4134⟩,⟨Z605,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 (R u57 Z3001 57) 60),Z605⟩,⟨(R u65 Z851 65),(R (R Z2270 u100 100) u124 124),Z3335,(R u65 Z851 65)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1169 71),Z2541,Z3824⟩,⟨Z479,Z1569,Z2796,Z479⟩,⟨Z675,(R u36 Z2024 36),(R u57 Z3110 57),Z675⟩,⟨(R Z912 u90 90),Z2330,Z3439,(R Z912 u90 90)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R Z1282 u90 90),Z2627,Z3874⟩,⟨(R Z515 u3 3),(R u96 Z1644 96),(R (R u120 (R Z2907 u88 88) 120) u128 128),(R Z515 u3 3)⟩,⟨(R u71 Z740 71),(R u121 Z2106 121),Z3202,(R u71 Z740 71)⟩,⟨Z958,Z2368,Z3579,Z958⟩⟩,⟨⟨(R u71 Z320 71),Z1390,(R u60 Z2662 60),Z3994⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1759 u97 97) u100 100),(R u121 Z2933 121),(R (R Z570 u28 28) u44 44)⟩,⟨(R u96 Z796 96),(R Z2191 u44 44),(R Z3259 u128 128),(R u96 Z796 96)⟩,⟨(R Z1019 u88 88),Z2411,Z3689,(R Z1019 u88 88)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1102,(R Z2487 u128 128),Z3778⟩,⟨Z440,(R u96 Z1529 96),Z2773,Z4145⟩,⟨Z632,Z1931,(R u57 Z3012 57),Z632⟩,⟨Z864,(R u37 Z2278 37),Z3339,Z864⟩⟩,⟨⟨Z141,(R Z1177 u88 88),(R Z2567 u58 58),Z3837⟩,⟨(R Z489 u90 90),(R u96 Z1583 96),Z2819,(R Z489 u90 90)⟩,⟨Z687,(R u120 Z2053 120),(R u57 Z3123 57),Z687⟩,⟨Z918,Z2342,Z3486,Z918⟩⟩,⟨⟨Z261,Z1358,Z2643,Z3881⟩,⟨Z525,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R u57 Z2920 57),Z525⟩,⟨(R u71 Z749 71),Z2126,(R Z3206 u128 128),(R u71 Z749 71)⟩,⟨(R Z969 u67 67),Z2372,Z3620,(R Z969 u67 67)⟩⟩,⟨⟨Z334,(R u96 Z1425 96),(R u120 Z2680 120),(R (R Z4017 u26 26) u90 90)⟩,⟨Z579,(R u36 Z1773 36),(R u121 Z2937 121),Z579⟩,⟨(R u96 Z801 96),Z2201,(R u64 (R u60 Z3265 60) 64),(R u96 Z801 96)⟩,⟨Z1025,Z2420,Z3710,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1126 u88 88),(R u57 Z2497 57),Z3784⟩,⟨Z451,(R u96 Z1542 96),Z2784,Z4167⟩,⟨(R Z646 u69 69),(R u101 Z1936 101),(R u121 Z3036 121),(R Z646 u69 69)⟩,⟨Z877,(R u101 Z2304 101),Z3385,Z877⟩⟩,⟨⟨(R u36 Z157 36),Z1235,Z2590,Z3859⟩,⟨Z496,(R u96 Z1588 96),(R u120 Z2836 120),Z496⟩,⟨Z698,(R u57 Z2067 57),(R u121 Z3137 121),Z698⟩,⟨Z924,Z2351,Z3505,Z924⟩⟩,⟨⟨Z288,(R Z1365 u28 28),Z2647,Z3944⟩,⟨Z538,(R u36 Z1726 36),(R u57 Z2924 57),Z538⟩,⟨Z759,(R (R Z2143 u44 44) u58 58),Z3211,Z759⟩,⟨(R Z994 u28 28),Z2379,Z3656,(R Z994 u28 28)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1444 u90 90) u124 124),(R u37 Z2712 37),(R (R Z4027 u26 26) u90 90)⟩,⟨Z593,(R (R u36 Z1839 36) u44 44),(R u121 Z2941 121),Z593⟩,⟨Z811,Z2217,Z3319,Z811⟩,⟨Z1053,(R Z2434 u103 103),Z3716,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1146 7),(R u121 Z2519 121),Z3801⟩,⟨Z467,Z1564,(R u120 Z2792 120),Z467⟩,⟨Z656,(R u101 Z1940 101),(R u121 Z3040 121),Z656⟩,⟨Z894,(R u101 Z2316 101),Z3394,Z894⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1254 57),Z2615,Z3863⟩,⟨Z503,Z1598,Z2843,Z503⟩,⟨Z705,(R u57 Z2080 57),(R u121 Z3144 121),Z705⟩,⟨Z945,Z2361,Z3550,Z945⟩⟩,⟨⟨(R Z296 u69 69),Z1384,(R u60 (R u36 Z2655 36) 60),(R (R Z3981 u26 26) u90 90)⟩,⟨Z546,Z1730,(R (R u57 Z2929 57) u58 58),Z546⟩,⟨Z788,Z2166,Z3255,Z788⟩,⟨Z1000,Z2389,Z3666,Z1000⟩⟩,⟨⟨(R u71 Z369 71),Z1475,(R u101 Z2732 101),(R (R Z4033 u26 26) u90 90)⟩,⟨Z597,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2978 121),Z597⟩,⟨(R u65 Z843 65),Z2250,Z3327,(R u65 Z843 65)⟩,⟨(R Z1073 u69 69),Z2470,Z3724,(R Z1073 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1096,(R Z2484 u128 128),Z3763⟩,⟨(R u65 Z427 65),Z1509,Z2762,Z4138⟩,⟨Z609,Z1905,(R u60 (R u57 Z3002 57) 60),Z609⟩,⟨(R u65 Z853 65),(R (R Z2273 u100 100) u124 124),Z3336,(R u65 Z853 65)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1172 71),(R Z2562 u58 58),Z3830⟩,⟨Z481,(R u96 Z1580 96),Z2797,Z481⟩,⟨Z676,(R u36 Z2029 36),(R u57 Z3111 57),Z676⟩,⟨(R Z915 u90 90),Z2336,Z3446,(R Z915 u90 90)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1341,Z2630,Z3875⟩,⟨(R Z519 u3 3),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z519 u3 3)⟩,⟨(R u71 Z742 71),(R Z2112 u97 97),Z3203,(R u71 Z742 71)⟩,⟨Z961,Z2369,Z3589,Z961⟩⟩,⟨⟨(R u71 Z321 71),Z1391,(R u36 Z2663 36),Z3997⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1760 u97 97) u100 100),(R u121 Z2934 121),(R (R Z571 u28 28) u44 44)⟩,⟨(R u96 Z798 96),(R Z2193 u44 44),(R Z3260 u128 128),(R u96 Z798 96)⟩,⟨(R Z1021 u88 88),Z2414,Z3691,(R Z1021 u88 88)⟩⟩⟩,⟨⟨⟨Z35,Z1119,Z2488,Z3780⟩,⟨Z441,(R u96 Z1530 96),(R u120 Z2780 120),Z4146⟩,⟨Z635,(R u101 Z1932 101),(R u57 Z3013 57),Z635⟩,⟨Z865,(R u37 Z2281 37),Z3341,Z865⟩⟩,⟨⟨(R u36 Z154 36),Z1183,Z2580,Z3840⟩,⟨(R Z491 u90 90),(R u96 Z1584 96),(R (R Z2830 u39 39) u56 56),(R Z491 u90 90)⟩,⟨Z693,(R u120 Z2057 120),(R u57 Z3124 57),Z693⟩,⟨Z919,Z2344,Z3488,Z919⟩⟩,⟨⟨Z264,(R Z1362 u28 28),Z2644,Z3883⟩,⟨Z526,Z1712,(R u57 Z2921 57),Z526⟩,⟨(R u71 Z751 71),(R (R Z2138 u44 44) u58 58),(R Z3207 u128 128),(R u71 Z751 71)⟩,⟨Z970,Z2374,Z3652,Z970⟩⟩,⟨⟨(R u7 Z340 7),(R u96 Z1426 96),(R u120 Z2686 120),(R (R Z4018 u26 26) u90 90)⟩,⟨Z585,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u121 Z2938 121),Z585⟩,⟨Z802,Z2203,(R u64 (R u60 Z3270 60) 64),Z802⟩,⟨Z1027,Z2427,Z3712,Z1027⟩⟩⟩,⟨⟨⟨Z61,(R Z1128 u88 88),(R u57 Z2499 57),Z3786⟩,⟨Z453,Z1546,Z2788,Z453⟩,⟨(R Z650 u69 69),(R u101 Z1937 101),(R u121 Z3037 121),(R Z650 u69 69)⟩,⟨Z883,(R u101 Z2307 101),Z3386,Z883⟩⟩,⟨⟨Z158,(R u57 Z1248 57),Z2592,Z3860⟩,⟨Z497,(R u96 Z1589 96),(R u120 Z2837 120),Z497⟩,⟨Z701,(R u57 Z2070 57),(R u121 Z3138 121),Z701⟩,⟨Z926,Z2356,Z3512,Z926⟩⟩,⟨⟨Z289,(R Z1366 u28 28),(R u60 Z2649 60),Z3952⟩,⟨(R Z540 u67 67),(R u36 Z1727 36),(R u57 Z2926 57),(R Z540 u67 67)⟩,⟨Z769,Z2150,Z3237,Z769⟩,⟨(R Z995 u28 28),Z2382,Z3658,(R Z995 u28 28)⟩⟩,⟨⟨(R u7 Z344 7),Z1469,(R u37 Z2714 37),(R (R Z4028 u26 26) u90 90)⟩,⟨Z594,(R (R u36 Z1842 36) u44 44),(R u121 Z2943 121),Z594⟩,⟨(R u1 Z814 1),Z2219,Z3321,(R u1 Z814 1)⟩,⟨Z1056,Z2435,Z3718,Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u7 Z1148 7),(R u121 Z2525 121),Z3805⟩,⟨Z470,Z1565,(R u120 Z2793 120),Z470⟩,⟨Z657,Z1957,(R u121 Z3041 121),Z657⟩,⟨Z903,(R u101 Z2317 101),Z3424,Z903⟩⟩,⟨⟨Z178,(R u121 Z1274 121),Z2616,Z3864⟩,⟨Z509,Z1605,(R Z2858 u103 103),Z509⟩,⟨(R u7 Z713 7),(R u121 Z2093 121),Z3158,(R u7 Z713 7)⟩,⟨Z948,Z2365,Z3572,Z948⟩⟩,⟨⟨(R Z297 u69 69),Z1386,(R u60 Z2656 60),Z3982⟩,⟨Z547,Z1755,(R u121 Z2930 121),Z547⟩,⟨(R u96 Z790 96),Z2167,Z3256,(R u96 Z790 96)⟩,⟨Z1011,Z2401,Z3670,Z1011⟩⟩,⟨⟨(R Z386 u88 88),Z1495,(R u101 Z2734 101),Z4042⟩,⟨Z598,(R u101 Z1891 101),(R u121 Z2980 121),Z598⟩,⟨(R u65 Z845 65),Z2253,Z3328,(R u65 Z845 65)⟩,⟨(R Z1075 u69 69),Z2472,Z3733,(R Z1075 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1100,(R Z2485 u128 128),Z3775⟩,⟨(R u65 Z428 65),Z1510,Z2771,Z4139⟩,⟨(R Z621 u5 5),(R u37 Z1910 37),(R u60 (R u57 Z3003 57) 60),(R Z621 u5 5)⟩,⟨(R u65 Z854 65),(R (R Z2274 u100 100) u124 124),Z3337,(R u65 Z854 65)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1174 71),(R Z2563 u58 58),Z3833⟩,⟨Z484,(R u96 Z1581 96),Z2804,Z484⟩,⟨Z677,(R (R Z2035 u39 39) u56 56),(R u57 Z3112 57),Z677⟩,⟨(R Z916 u90 90),Z2339,Z3458,(R Z916 u90 90)⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),Z1353,Z2641,Z3876⟩,⟨Z522,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128),Z522⟩,⟨(R u71 Z746 71),Z2117,Z3204,(R u71 Z746 71)⟩,⟨(R Z964 u67 67),Z2370,Z3593,(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z330 71),Z1392,(R u60 (R u36 Z2667 36) 60),(R (R Z3999 u26 26) u90 90)⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1761 u97 97) u100 100),(R u121 Z2935 121),(R (R Z572 u28 28) u44 44)⟩,⟨Z799,(R Z2194 u44 44),(R Z3261 u128 128),Z799⟩,⟨(R Z1022 u88 88),Z2415,Z3707,(R Z1022 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1124 u88 88),(R u57 Z2490 57),Z3782⟩,⟨Z444,(R u96 Z1540 96),(R u120 Z2781 120),Z4156⟩,⟨Z641,(R u101 Z1933 101),(R u57 Z3014 57),Z641⟩,⟨Z871,(R u37 Z2285 37),Z3382,Z871⟩⟩,⟨⟨Z155,Z1194,Z2588,Z3854⟩,⟨(R Z492 u90 90),(R u96 Z1585 96),(R u120 Z2833 120),(R Z492 u90 90)⟩,⟨Z695,(R (R Z2059 u100 100) u103 103),(R u121 Z3132 121),Z695⟩,⟨Z921,Z2347,Z3500,Z921⟩⟩,⟨⟨Z267,(R Z1363 u28 28),Z2645,Z3940⟩,⟨Z529,(R u36 Z1723 36),(R u57 Z2922 57),Z529⟩,⟨Z754,(R (R Z2140 u44 44) u58 58),(R Z3208 u128 128),Z754⟩,⟨Z973,Z2375,Z3653,Z973⟩⟩,⟨⟨(R u7 Z341 7),Z1428,(R (R Z2697 u100 100) u124 124),(R (R Z4025 u26 26) u90 90)⟩,⟨Z587,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u121 Z2939 121),Z587⟩,⟨(R u96 Z803 96),Z2211,(R u64 (R u60 Z3276 60) 64),(R u96 Z803 96)⟩,⟨Z1028,(R Z2430 u103 103),Z3713,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1137 7),(R u57 Z2503 57),Z3787⟩,⟨Z455,(R Z1551 u90 90),(R u120 Z2790 120),Z455⟩,⟨(R Z651 u69 69),(R u101 Z1938 101),(R u121 Z3038 121),(R Z651 u69 69)⟩,⟨(R Z889 u26 26),(R u101 Z2310 101),Z3388,(R Z889 u26 26)⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1251 57),Z2593,Z3861⟩,⟨Z499,Z1594,(R u120 Z2839 120),Z499⟩,⟨Z702,(R u57 Z2074 57),(R u121 Z3142 121),Z702⟩,⟨Z932,Z2358,Z3515,Z932⟩⟩,⟨⟨Z290,Z1378,(R u36 Z2650 36),(R (R Z3962 u26 26) u90 90)⟩,⟨(R Z541 u67 67),(R u36 Z1728 36),(R u57 Z2927 57),(R Z541 u67 67)⟩,⟨Z771,Z2156,Z3252,Z771⟩,⟨(R Z996 u28 28),Z2383,Z3663,(R Z996 u28 28)⟩⟩,⟨⟨Z360,Z1470,Z2722,(R (R Z4029 u26 26) u90 90)⟩,⟨Z595,(R (R u36 Z1843 36) u44 44),(R u121 Z2945 121),Z595⟩,⟨Z833,Z2220,Z3322,Z833⟩,⟨Z1060,Z2463,Z3721,Z1060⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u7 Z1149 7),(R u121 Z2529 121),Z3821⟩,⟨Z473,Z1566,(R u120 Z2794 120),Z473⟩,⟨Z670,Z2011,(R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60),Z670⟩,⟨Z906,Z2325,Z3427,Z906⟩⟩,⟨⟨Z179,(R u121 Z1276 121),Z2618,Z3866⟩,⟨Z512,(R u96 Z1633 96),(R u120 Z2888 120),Z512⟩,⟨(R u7 Z722 7),(R u121 Z2096 121),(R Z3183 u58 58),(R u7 Z722 7)⟩,⟨Z950,Z2366,Z3577,Z950⟩⟩,⟨⟨(R Z298 u69 69),Z1388,(R u36 Z2657 36),Z3991⟩,⟨Z548,Z1757,(R u121 Z2931 121),Z548⟩,⟨Z791,Z2168,Z3257,Z791⟩,⟨(R Z1017 u88 88),(R Z2406 u39 39),Z3674,(R Z1017 u88 88)⟩⟩,⟨⟨(R u1 Z389 1),Z1496,Z2748,Z4048⟩,⟨Z599,(R u101 Z1892 101),(R (R Z2998 u90 90) u124 124),Z599⟩,⟨(R u65 Z847 65),Z2256,Z3330,(R u65 Z847 65)⟩,⟨Z1076,Z2476,Z3746,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1101,(R Z2486 u128 128),Z3776⟩,⟨Z436,Z1520,Z2772,Z4141⟩,⟨Z629,(R u37 Z1913 37),(R u57 Z3011 57),Z629⟩,⟨Z859,Z2276,Z3338,Z859⟩⟩,⟨⟨Z87,(R u71 Z1175 71),(R Z2565 u58 58),Z3835⟩,⟨(R Z487 u90 90),(R u96 Z1582 96),Z2806,(R Z487 u90 90)⟩,⟨Z678,(R u120 Z2051 120),(R u57 Z3118 57),Z678⟩,⟨Z917,Z2340,Z3477,Z917⟩⟩,⟨⟨(R (R Z192 u67 67) u100 100),Z1355,Z2642,Z3880⟩,⟨Z523,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z523⟩,⟨(R u71 Z748 71),Z2122,(R Z3205 u128 128),(R u71 Z748 71)⟩,⟨(R Z966 u67 67),Z2371,Z3596,(R Z966 u67 67)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1393,(R u120 Z2674 120),Z4011⟩,⟨Z577,Z1765,(R u121 Z2936 121),Z577⟩,⟨(R u96 Z800 96),(R Z2195 u44 44),(R Z3262 u128 128),(R u96 Z800 96)⟩,⟨Z1023,Z2418,Z3708,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1125 u88 88),(R u57 Z2493 57),Z3783⟩,⟨Z447,(R u96 Z1541 96),(R u120 Z2783 120),Z4157⟩,⟨Z644,(R u101 Z1934 101),(R u57 Z3015 57),Z644⟩,⟨Z876,Z2299,Z3384,Z876⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1206 u32 32) u56 56),Z2589,Z3858⟩,⟨Z493,(R u96 Z1586 96),(R u120 Z2834 120),Z493⟩,⟨Z696,Z2064,(R u121 Z3136 121),Z696⟩,⟨Z922,Z2348,Z3501,Z922⟩⟩,⟨⟨Z287,(R Z1364 u28 28),Z2646,(R (R Z3942 u26 26) u90 90)⟩,⟨Z535,(R u36 Z1724 36),(R u57 Z2923 57),Z535⟩,⟨Z758,(R (R Z2141 u44 44) u58 58),(R Z3210 u128 128),Z758⟩,⟨(R Z992 u28 28),Z2377,Z3654,(R Z992 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),(R u96 Z1437 96),Z2700,(R (R Z4026 u26 26) u90 90)⟩,⟨Z588,(R u36 Z1822 36),(R u121 Z2940 121),Z588⟩,⟨(R u96 Z804 96),Z2214,Z3317,(R u96 Z804 96)⟩,⟨Z1032,(R Z2432 u103 103),Z3715,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1139 7),(R u121 Z2516 121),Z3789⟩,⟨Z458,Z1553,(R u120 Z2791 120),Z458⟩,⟨Z652,(R u101 Z1939 101),(R u121 Z3039 121),Z652⟩,⟨Z891,(R u101 Z2313 101),Z3390,Z891⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1253 57),Z2594,Z3862⟩,⟨Z500,Z1597,(R u120 Z2841 120),Z500⟩,⟨Z704,(R u57 Z2076 57),(R u121 Z3143 121),Z704⟩,⟨(R Z938 u3 3),Z2359,Z3534,(R Z938 u3 3)⟩⟩,⟨⟨(R Z295 u69 69),Z1379,Z2651,Z3974⟩,⟨(R Z545 u67 67),Z1729,(R u57 Z2928 57),(R Z545 u67 67)⟩,⟨Z773,Z2164,Z3253,Z773⟩,⟨Z999,Z2388,Z3665,Z999⟩⟩,⟨⟨(R u71 Z367 71),Z1472,(R u101 Z2729 101),(R (R Z4032 u26 26) u90 90)⟩,⟨Z596,(R (R u36 Z1844 36) u44 44),(R u121 Z2977 121),Z596⟩,⟨(R u65 Z840 65),Z2222,Z3324,(R u65 Z840 65)⟩,⟨(R Z1070 u69 69),Z2468,Z3722,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1167 71),(R u121 Z2532 121),Z3823⟩,⟨Z477,Z1568,(R u120 Z2795 120),Z477⟩,⟨Z674,(R u36 Z2022 36),Z3105,Z674⟩,⟨(R Z911 u90 90),Z2329,Z3433,(R Z911 u90 90)⟩⟩,⟨⟨Z184,(R u121 Z1277 121),Z2619,Z3868⟩,⟨(R Z514 u3 3),(R u96 Z1635 96),(R u120 Z2897 120),(R Z514 u3 3)⟩,⟨(R u7 Z723 7),(R u121 Z2102 121),Z3194,(R u7 Z723 7)⟩,⟨Z952,Z2367,Z3578,Z952⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1389,(R u60 (R u36 Z2661 36) 60),Z3993⟩,⟨(R (R Z569 u28 28) u44 44),Z1758,(R u121 Z2932 121),(R (R Z569 u28 28) u44 44)⟩,⟨(R u96 Z794 96),Z2170,(R Z3258 u128 128),(R u96 Z794 96)⟩,⟨(R Z1018 u88 88),Z2409,Z3675,(R Z1018 u88 88)⟩⟩,⟨⟨(R u65 Z415 65),Z1500,Z2753,Z4059⟩,⟨Z602,(R u101 Z1901 101),(R u60 (R u57 Z3000 57) 60),Z602⟩,⟨(R u65 Z849 65),Z2262,Z3331,(R u65 Z849 65)⟩,⟨Z1083,Z2479,Z3752,Z1083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
