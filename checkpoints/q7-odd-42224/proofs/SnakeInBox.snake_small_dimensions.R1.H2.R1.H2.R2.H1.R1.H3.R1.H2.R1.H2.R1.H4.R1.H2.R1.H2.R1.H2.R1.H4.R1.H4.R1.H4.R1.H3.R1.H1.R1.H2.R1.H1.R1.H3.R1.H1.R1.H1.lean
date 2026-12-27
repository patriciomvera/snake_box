import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2456502 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1466419) (lf 9371954918371161129118) (lf 10469900316)) (node (lf 10134659219) (lf 68723839311931) (lf 15906726115) (lf 14362214486)) (node (lf 7969714099905612644488) (lf 1630279) (lf 1040449) (lf 7969714099905612644488)) (node (lf 55528357404677) (lf 12544200349672429617172) (lf 3359063) (lf 55528357404677))) (node (node (lf 13221568645) (lf 11363464596172608782372) (lf 15369789603) (lf 139650057355316)) (node (lf 29138736029701) (lf 139100905971885) (lf 62129856929895) (lf 29138736029701)) (node (lf 981886983952629915) (lf 8560226109437932765320) (lf 3522821) (lf 981886983952629915)) (node (lf 10847144907794593103878) (lf 999917328870719638) (lf 3408231) (lf 10847144907794593103878))) (node (node (lf 9731907717) (lf 105015642841255) (lf 1062977070777794724) (lf 13422362688)) (node (lf 99516339626117) (lf 140200551833775) (lf 811059) (lf 99516339626117)) (node (lf 14966595743) (lf 14027432077) (lf 3211559) (lf 14966595743)) (node (lf 1400875) (lf 119311441764553) (lf 3219847) (lf 1400875))) (node (node (lf 1433745) (lf 4362543129) (lf 57731273498697) (lf 16913031292)) (node (lf 118209782161559) (lf 1613893) (lf 974905) (lf 118209782161559)) (node (lf 123705863905425) (lf 1728595) (lf 3440961) (lf 123705863905425)) (node (lf 130304812884133) (lf 51133398294557) (lf 1106032) (lf 130304812884133)))) (node (node (node (lf 1597573) (lf 3959873587) (lf 123709958062288) (lf 102266124582956)) (node (lf 12013723795) (lf 35738221977645) (lf 1071986469458690218) (lf 126458870415456)) (node (lf 972865490711117960) (lf 7896134315035445444742) (lf 925793) (lf 972865490711117960)) (node (lf 15369281699) (lf 972894631594852500) (lf 3490135) (lf 15369281699))) (node (node (lf 13221798021) (lf 11363464596172608667668) (lf 13134568226422340206660) (lf 123157516910646)) (node (lf 86321931657363) (lf 1135011022429847708) (lf 140203773452463) (lf 86321931657363)) (node (lf 85837127663781805736280084) (lf 876635) (lf 3162383) (lf 85837127663781805736280084)) (node (lf 12282355879) (lf 48934106603545) (lf 3482023) (lf 12282355879))) (node (node (lf 10268844169) (lf 100617260679318) (lf 108203214782563847118798886) (lf 14362001472)) (node (lf 6641530511650192507012) (lf 4362592317) (lf 1859763) (lf 6641530511650192507012)) (node (lf 12819095703) (lf 778319) (lf 3391797) (lf 12819095703)) (node (lf 58827831894059) (lf 119311441666201) (lf 11543830572) (lf 58827831894059))) (node (node (lf 3288473609) (lf 94905178115550791936065562) (lf 7584161893) (lf 125357748158536)) (node (lf 7895918115861830975622) (lf 55531042021381) (lf 8255135803) (lf 7895918115861830975622)) (node (lf 11476967587) (lf 5839151123) (lf 3293511) (lf 11476967587)) (node (lf 11879702699) (lf 51132995575837) (lf 10201071640) (lf 11879702699)))) (node (node (node (lf 1597603) (lf 12148170899) (lf 123709555343520) (lf 11543642156)) (node (lf 1220629) (lf 68723839311917) (lf 68726792429613) (lf 126459138850916)) (node (lf 87421711769747) (lf 44535120453701) (lf 3227907) (lf 87421711769747)) (node (lf 15369347237) (lf 103367511432038939215151174) (lf 3318163) (lf 15369347237))) (node (node (lf 581639) (lf 103366241173652) (lf 130307497681093) (lf 12482773050)) (node (lf 117108525670547) (lf 34638576148527) (lf 7584211025) (lf 117108525670547)) (node (lf 103914654638229) (lf 1925325) (lf 3522835) (lf 103914654638229)) (node (lf 127005875364007) (lf 6510288981) (lf 3375481) (lf 127005875364007))) (node (node (lf 7379382255801213173892) (lf 31339772813337) (lf 1071984270166999238) (lf 917568)) (node (lf 47832447000599) (lf 565315) (lf 974951) (lf 47832447000599)) (node (lf 18143888220177) (lf 1958095) (lf 3522869) (lf 18143888220177)) (node (lf 102816082649251) (lf 123709622395033) (lf 524295) (lf 102816082649251))) (node (node (lf 10805715081) (lf 855787295844221098) (lf 128108608659657) (lf 917583)) (node (lf 13745439023113) (lf 125908377215173) (lf 2072764) (lf 13745439023113)) (node (lf 12013854883) (lf 14698602707) (lf 3195211) (lf 12013854883)) (node (lf 12819226795) (lf 123710025195735) (lf 10201464856) (lf 12819226795)))) (node (node (node (lf 4630814725) (lf 12550824099) (lf 6778806307) (lf 12080119860)) (node (lf 46732801122323) (lf 103916399599773) (lf 139104127590573) (lf 139653412798566)) (node (lf 120407060603027) (lf 114912455614661) (lf 3350935) (lf 120407060603027)) (node (lf 125906229436549) (lf 999917878962176198) (lf 3457381) (lf 125906229436549))) (node (node (lf 1630343) (lf 31339772698647) (lf 1062977070778040516) (lf 12483166266)) (node (lf 117108525703317) (lf 105015911309471) (lf 974899) (lf 117108525703317)) (node (lf 4228112411) (lf 1679437) (lf 3490073) (lf 4228112411)) (node (lf 1044931881714614408) (lf 6510288969) (lf 3473785) (lf 1044931881714614408))) (node (node (lf 95118293082253) (lf 3825655833) (lf 1071983720075411622) (lf 14362894422)) (node (lf 100615582834835) (lf 1614019) (lf 7986798679) (lf 100615582834835)) (node (lf 123705863954585) (lf 123709085556937) (lf 3506487) (lf 123705863954585)) (node (lf 1417261) (lf 14967070875) (lf 14228185172) (lf 1417261))) (node (node (lf 14027071633) (lf 1548349) (lf 1925227) (lf 14227996756)) (node (lf 88520954929301) (lf 125908377182341) (lf 17114579134) (lf 88520954929301)) (node (lf 55528357404707) (lf 1744981) (lf 3375445) (lf 55528357404707)) (node (lf 62125695672337) (lf 123710025162911) (lf 10469507100) (lf 62125695672337))))) (node (node (node (node (lf 1106053) (lf 3691421747) (lf 1843297) (lf 138548935098396)) (node (lf 10403094675) (lf 33539064504365) (lf 15906726059) (lf 138552827412566)) (node (lf 972865490711134356) (lf 56630687899719) (lf 8523751521) (lf 972865490711134356)) (node (lf 55528894275589) (lf 119311307530437) (lf 3408215) (lf 55528894275589))) (node (node (lf 13221601413) (lf 11363464596172608782356) (lf 15772475619) (lf 12214337590)) (node (lf 46732801155093) (lf 139100905971869) (lf 61030076833839) (lf 46732801155093)) (node (lf 981886983952621714) (lf 8560262138234951729288) (lf 3547567) (lf 981886983952621714)) (node (lf 11745419427) (lf 1777753) (lf 3457383) (lf 11745419427))) (node (node (lf 10268778629) (lf 105015642841239) (lf 1892455) (lf 647232)) (node (lf 117108525670533) (lf 140200551833759) (lf 679987) (lf 117108525670533)) (node (lf 10671579287) (lf 15906480325) (lf 3309863) (lf 10671579287)) (node (lf 58827026571307) (lf 119311441764505) (lf 3416479) (lf 58827026571307))) (node (node (lf 1433759) (lf 1531963) (lf 7584161895) (lf 17047249022)) (node (lf 100615985488019) (lf 55531042054213) (lf 860249) (lf 100615985488019)) (node (lf 725166411895472272) (lf 5839167571) (lf 3522881) (lf 725166411895472272)) (node (lf 8707709976289488437388) (lf 53332555767885) (lf 16912539772) (lf 8707709976289488437388)))) (node (node (node (lf 1335431) (lf 12282405043) (lf 1013431976446263456) (lf 11543248940)) (node (lf 14161207443) (lf 35738221977629) (lf 1941613) (lf 15033303136)) (node (lf 32437539397651) (lf 8486430125394151096454) (lf 925761) (lf 32437539397651)) (node (lf 99517413499043) (lf 117112082825364) (lf 3539287) (lf 99517413499043))) (node (node (lf 73735) (lf 103915996995733) (lf 13134568226422340206628) (lf 126456051843126)) (node (lf 99516071190675) (lf 1135011022027194524) (lf 1076488969238724782) (lf 99516071190675)) (node (lf 85837127663781805736230924) (lf 12175328519692063703106) (lf 3211535) (lf 85837127663781805736230924)) (node (lf 15503581351) (lf 5973401673) (lf 3359091) (lf 15503581351))) (node (node (lf 110511187435657) (lf 104465886920854) (lf 108203214755541699262988326) (lf 15033172032)) (node (lf 1237015) (lf 4362592313) (lf 1728691) (lf 1237015)) (node (lf 14966841503) (lf 1712335) (lf 3424565) (lf 14966841503)) (node (lf 102816082665643) (lf 123709622493385) (lf 12080701492) (lf 102816082665643))) (node (node (lf 82209907429036952849055752) (lf 105016045559987) (lf 62129454227529) (lf 13422690376)) (node (lf 7896026205551489900678) (lf 97926681115943859833552900) (lf 2072701) (lf 7896026205551489900678)) (node (lf 12013838499) (lf 14430150867) (lf 3408201) (lf 12013838499)) (node (lf 12819243183) (lf 105181121531399715726917660) (lf 109961363914776) (lf 12819243183)))) (node (node (node (lf 873787397950718084) (lf 12550856883) (lf 1859683) (lf 138550008840236)) (node (lf 29138736029715) (lf 68723839311901) (lf 139104127639781) (lf 15301738596)) (node (lf 102815008792731) (lf 40136939708425) (lf 3252619) (lf 102815008792731)) (node (lf 12148056197) (lf 103367511432038939215151126) (lf 3514795) (lf 12148056197))) (node (node (lf 1122439) (lf 99517749035156) (lf 125909316706469) (lf 13087752250)) (node (lf 117110136283283) (lf 34638576148511) (lf 1007735) (lf 117110136283283)) (node (lf 720662262378037388) (lf 1794243) (lf 3227927) (lf 720662262378037388)) (node (lf 15637733541) (lf 5973385289) (lf 3408249) (lf 15637733541))) (node (node (lf 24740957921293) (lf 3825655861) (lf 1071984270166999206) (lf 16912449600)) (node (lf 47832446984211) (lf 581699) (lf 974935) (lf 47832446984211)) (node (lf 35736342732825) (lf 1712209) (lf 3359031) (lf 35736342732825)) (node (lf 837765199746654370) (lf 1794139) (lf 1105984) (lf 837765199746654370))) (node (node (lf 11879456905) (lf 855787295844221082) (lf 15638257893) (lf 1695856)) (node (lf 84628054252200188107210772) (lf 117111478853765) (lf 16980476092) (lf 84628054252200188107210772)) (node (lf 8338730055520019054755) (lf 14430134419) (lf 3244363) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 140202833862875) (lf 94568469331996) (lf 12819226791)))) (node (node (node (lf 78582687194285503361908741) (lf 12550824083) (lf 7181492323) (lf 13087703092)) (node (lf 15944596496389) (lf 139100906021037) (lf 139104127393965) (lf 16912449648)) (node (lf 120409073885339) (lf 119311039013061) (lf 3416479) (lf 120409073885339)) (node (lf 8412526040113556504708) (lf 999917878962176150) (lf 3506533) (lf 8412526040113556504708))) (node (node (lf 1122313) (lf 93696104730989123407855654) (lf 1062977070778040484) (lf 138550948364346)) (node (lf 99516071190661) (lf 140200551866551) (lf 1007699) (lf 99516071190661)) (node (lf 10805829787) (lf 6241755205) (lf 3522841) (lf 10805829787)) (node (lf 127554490237064) (lf 6510288921) (lf 3506553) (lf 127554490237064))) (node (node (lf 918828891648401540) (lf 35737953542169) (lf 1908841) (lf 15033983072)) (node (lf 118207768879251) (lf 1630403) (lf 7986798647) (lf 118207768879251)) (node (lf 88521223381137) (lf 123709085556881) (lf 3522871) (lf 88521223381137)) (node (lf 59926672416805) (lf 14698569883) (lf 14362402902) (lf 59926672416805))) (node (node (lf 14027202705) (lf 35738222026805) (lf 7181459499) (lf 139652204838996)) (node (lf 84122774184073) (lf 7822338331541218279556) (lf 140203706269886) (lf 84122774184073)) (node (lf 55528894275619) (lf 12544200349672429731908) (lf 3391829) (lf 55528894275619)) (node (lf 11879702701) (lf 140202833862815) (lf 13087506460) (lf 11879702701))))) (node (node (node (node (lf 1204357) (lf 3959857203) (lf 123710025179345) (lf 139648446742556)) (node (lf 14161191059) (lf 33539064504349) (lf 16040943843) (lf 139652339056726)) (node (lf 972861642219094152) (lf 98531217785703672605851654) (lf 1024113) (lf 972861642219094152)) (node (lf 11611185315) (lf 118761551708356) (lf 3424599) (lf 11611185315))) (node (node (lf 11074183301) (lf 11363446580124630417428) (lf 15504007331) (lf 13087719478)) (node (lf 46731190509573) (lf 139100905906333) (lf 140203773485287) (lf 46731190509573)) (node (lf 1286173) (lf 8560262142083443769480) (lf 3178761) (lf 1286173)) (node (lf 12282290339) (lf 48934106603593) (lf 3539303) (lf 12282290339))) (node (node (lf 110511187370117) (lf 104465887019174) (lf 57731273252903) (lf 1695808)) (node (lf 117110136348821) (lf 860289795624386718) (lf 13651140118577370775602) (lf 117110136348821)) (node (lf 12819095707) (lf 13758931085) (lf 3522861) (lf 12819095707)) (node (lf 32438613270563) (lf 123709622509769) (lf 3383707) (lf 32438613270563))) (node (node (lf 927837191354318982) (lf 94905178124558541550665770) (lf 62129454243913) (lf 116561655005256)) (node (lf 118209782145171) (lf 55530236715013) (lf 1693418338057388088) (lf 118209782145171)) (node (lf 1335331) (lf 6107603027) (lf 3547567) (lf 1335331)) (node (lf 1433647) (lf 53332555767837) (lf 17046757502) (lf 1433647)))) (node (node (node (lf 1335443) (lf 12550840499) (lf 123709958062240) (lf 13087637548)) (node (lf 14161240211) (lf 68723839311925) (lf 62129722712109) (lf 138553498501216)) (node (lf 50031738724379) (lf 8486466157489704943750) (lf 794689) (lf 50031738724379)) (node (lf 12148121765) (lf 118761551593620) (lf 3277149) (lf 12148121765))) (node (node (lf 188423) (lf 103915996881045) (lf 13134550210374361710628) (lf 12214730806)) (node (lf 117108257235091) (lf 1564735) (lf 1144045712696787118) (lf 117108257235091)) (node (lf 103914654638235) (lf 1679555) (lf 3244303) (lf 103914654638235)) (node (lf 15503646887) (lf 48934106505241) (lf 3391859) (lf 15503646887))) (node (node (lf 13490069641) (lf 855784546461073558) (lf 131407277777123) (lf 15301640256)) (node (lf 30238650343447) (lf 4362592289) (lf 15168323762) (lf 30238650343447)) (node (lf 1318945) (lf 1695943) (lf 3473717) (lf 1318945)) (node (lf 102815948431523) (lf 123709622493337) (lf 12214919222) (lf 102815948431523))) (node (node (lf 9731940489) (lf 105016045559979) (lf 7047258185) (lf 139651399532616)) (node (lf 7896026205551422750854) (lf 117111747322053) (lf 2072812) (lf 7896026205551422750854)) (node (lf 15235063971) (lf 14698586323) (lf 3457353) (lf 15235063971)) (node (lf 16040468655) (lf 1826911) (lf 123155503644696) (lf 16040468655)))) (node (node (node (lf 2483200005) (lf 12282388643) (lf 6913040483) (lf 100067638165556)) (node (lf 46730922074131) (lf 33538661785629) (lf 139104127639725) (lf 139653278580836)) (node (lf 120407194837147) (lf 99135754527527676485877828) (lf 3285391) (lf 120407194837147)) (node (lf 15369412773) (lf 103367511405016791359471638) (lf 3375461) (lf 15369412773))) (node (node (lf 1237127) (lf 103366241058964) (lf 130307766132933) (lf 117660227125306)) (node (lf 86321931657349) (lf 69823216705591) (lf 974947) (lf 86321931657349)) (node (lf 846764701413179532) (lf 1925339) (lf 3375385) (lf 846764701413179532)) (node (lf 96768164659336) (lf 48933972287513) (lf 3424633) (lf 96768164659336))) (node (node (lf 24740957888517) (lf 35737953558553) (lf 1044962122311188646) (lf 17046683712)) (node (lf 47832447049751) (lf 680003) (lf 974903) (lf 47832447049751)) (node (lf 88521357631641) (lf 62127843418185) (lf 3408183) (lf 88521357631641)) (node (lf 1053937981860438178) (lf 6376104027) (lf 1597575) (lf 1053937981860438178))) (node (node (lf 14026940553) (lf 846779546229620890) (lf 15638257865) (lf 17047347326)) (node (lf 84628054252196339615170568) (lf 125907571875973) (lf 17114710238) (lf 84628054252196339615170568)) (node (lf 1351717) (lf 14698569875) (lf 3260747) (lf 1351717)) (node (lf 16040583343) (lf 123710025195679) (lf 98966515908636) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 6863008549520194945170) (lf 15504023779) (lf 12080513076)) (node (lf 29139004497941) (lf 139100906021021) (lf 1067481769849749676) (lf 17046683760)) (node (lf 837756402579759250) (lf 8560262142083443769540) (lf 3449251) (lf 837756402579759250)) (node (lf 1368103) (lf 972895731106496662) (lf 3539301) (lf 1368103))) (node (node (lf 40133852209157) (lf 93696104730989123407855638) (lf 1044961022799544484) (lf 548928)) (node (lf 117108257235077) (lf 140200551866543) (lf 1007667) (lf 117108257235077)) (node (lf 10805829783) (lf 14027432133) (lf 3244315) (lf 10805829783)) (node (lf 127555161342088) (lf 5973286937) (lf 3539321) (lf 127555161342088))) (node (node (lf 9961593105864873607174) (lf 4362543157) (lf 62129454243941) (lf 917571)) (node (lf 100615985504407) (lf 1728707) (lf 7986667575) (lf 100615985504407)) (node (lf 123705863938201) (lf 123709085524113) (lf 3359035) (lf 123705863938201)) (node (lf 90673421238057828838834188) (lf 122060489244826) (lf 15033491552) (lf 90673421238057828838834188))) (node (node (lf 1812127763) (lf 35738222026797) (lf 109412288176133265261609002) (lf 123159664394326)) (node (lf 119307280507029) (lf 8412634141899923931268) (lf 1040497) (lf 119307280507029)) (node (lf 29140078338053) (lf 12544200349672429731860) (lf 3473749) (lf 29140078338053)) (node (lf 11879686289) (lf 140202699612375) (lf 117658213859356) (lf 11879686289))))) (node (node (node (node (lf 1335429) (lf 3557187603) (lf 123710025113761) (lf 98967589650476)) (node (lf 10403111059) (lf 68723570860085) (lf 16040943787) (lf 125359358771296)) (node (lf 972865490711134344) (lf 127008023060679) (lf 1024065) (lf 972865490711134344)) (node (lf 12148056227) (lf 118761551708308) (lf 3473751) (lf 12148056227))) (node (node (lf 13221666949) (lf 11363464594523139899412) (lf 8634112179769926238370) (lf 117659958689846)) (node (lf 46732801187861) (lf 851282596235411612) (lf 140203773485231) (lf 46732801187861)) (node (lf 51129237020685) (lf 8560262142083443753096) (lf 3244301) (lf 51129237020685)) (node (lf 15503515811) (lf 5973401685) (lf 3441003) (lf 15503515811))) (node (node (lf 13490004101) (lf 104465887019158) (lf 108203214782563847118798918) (lf 14227767360)) (node (lf 117110136283269) (lf 1144019321196232862) (lf 1859795) (lf 117110136283269)) (node (lf 14966579355) (lf 647239) (lf 3375413) (lf 14966579355)) (node (lf 58827831877675) (lf 123709622509721) (lf 10470088732) (lf 58827831877675))) (node (node (lf 1187857) (lf 94905178124558541550665754) (lf 7047274569) (lf 123158724870216)) (node (lf 6715326495144419672198) (lf 55531042086981) (lf 8255266875) (lf 6715326495144419672198)) (node (lf 11208532131) (lf 6107619411) (lf 3342661) (lf 11208532131)) (node (lf 4228243495) (lf 68725718556749) (lf 100065759117336) (lf 4228243495)))) (node (node (node (lf 1597587) (lf 12148170915) (lf 123709957996704) (lf 123156845821996)) (node (lf 7748434236364146507923) (lf 35738221912093) (lf 62129722662957) (lf 139653010145376)) (node (lf 10404368998033204142098) (lf 1646665) (lf 3195139) (lf 10404368998033204142098)) (node (lf 11611185285) (lf 1761367) (lf 3211615) (lf 11611185285))) (node (node (lf 319495) (lf 103366241173668) (lf 13134568226422339960868) (lf 138550679928886)) (node (lf 99516339626131) (lf 35738356244535) (lf 62129856946257) (lf 99516339626131)) (node (lf 103914386186389) (lf 1794253) (lf 3440913) (lf 103914386186389)) (node (lf 127005875298467) (lf 5973401625) (lf 3252619) (lf 127005875298467))) (node (node (lf 13490135177) (lf 35737953558581) (lf 131407143526599) (lf 15435874368)) (node (lf 47830836387863) (lf 96716463925156082222497824) (lf 1040503) (lf 47830836387863)) (node (lf 18144022470681) (lf 1827023) (lf 3506485) (lf 18144022470681)) (node (lf 129205167038635) (lf 119311307448473) (lf 12483354682) (lf 129205167038635))) (node (node (lf 14026940557) (lf 105016045559963) (lf 7584161865) (lf 14228774996)) (node (lf 1253401) (lf 125907840344261) (lf 16980476092) (lf 1253401)) (node (lf 11476983971) (lf 14295916691) (lf 3490121) (lf 11476983971)) (node (lf 11745452199) (lf 105785658228184424664121374) (lf 126454038577176) (lf 11745452199)))) (node (node (node (lf 4630683653) (lf 12282388627) (lf 7181475939) (lf 102266661453876)) (node (lf 46731190509587) (lf 139100906021045) (lf 139104127590605) (lf 15435956326)) (node (lf 102814874558611) (lf 99135754527523827993837576) (lf 3326211) (lf 102814874558611)) (node (lf 15369281669) (lf 103367511432038939215052822) (lf 3391845) (lf 15369281669))) (node (node (lf 1368199) (lf 1499191) (lf 130307497435301) (lf 123157785346106)) (node (lf 99516339658901) (lf 105015911309487) (lf 974931) (lf 99516339658901)) (node (lf 2080595991) (lf 1053962173398220994) (lf 3408153) (lf 2080595991)) (node (lf 127555161342116) (lf 5973385241) (lf 3449251) (lf 127555161342116))) (node (node (lf 9887797121270329483268) (lf 4362543159) (lf 1071984270166769830) (lf 14228676692)) (node (lf 84023517546408279781031942) (lf 811075) (lf 8523800631) (lf 84023517546408279781031942)) (node (lf 123705863954589) (lf 62128917192777) (lf 3473719) (lf 123705863954589)) (node (lf 1053944579064430763) (lf 6241869851) (lf 1695879) (lf 1053944579064430763))) (node (node (lf 11879587985) (lf 855786745484361882) (lf 15638241481) (lf 123159530176596)) (node (lf 84628054252200188107194376) (lf 125908377247941) (lf 17114710206) (lf 84628054252200188107194376)) (node (lf 29140078338083) (lf 8043744303020015894674) (lf 3342667) (lf 29140078338083)) (node (lf 35737416622125) (lf 140202833862871) (lf 102265050841116) (lf 35737416622125)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 15772459235) (lf 138550545711156)) (node (lf 46731190542357) (lf 103915996946589) (lf 1957999) (lf 139654889193596)) (node (lf 981871590655615122) (lf 7969930299079227113608) (lf 3514795) (lf 981871590655615122)) (node (lf 10846928735012479320070) (lf 999917878962077846) (lf 3359079) (lf 10846928735012479320070))) (node (node (lf 9740205138888510980100) (lf 93696104703966975552176150) (lf 1062975421309026468) (lf 1597504)) (node (lf 117110136316053) (lf 140200551866527) (lf 811091) (lf 117110136316053)) (node (lf 12819112095) (lf 15906513101) (lf 3522845) (lf 12819112095)) (node (lf 127555161325704) (lf 123709622509781) (lf 3187075) (lf 127555161325704))) (node (node (lf 1302673) (lf 3825639449) (lf 7047274597) (lf 1597552)) (node (lf 118208171548823) (lf 1859779) (lf 974953) (lf 118208171548823)) (node (lf 123705863938193) (lf 941365585509941392) (lf 3522875) (lf 123705863938193)) (node (lf 130304812916909) (lf 68725718605909) (lf 917511) (lf 130304812916909))) (node (node (lf 82814444134824463330082835) (lf 35738222026781) (lf 16040960235) (lf 126458199326806)) (node (lf 720660063086346376) (lf 8412670172895966150788) (lf 1040481) (lf 720660063086346376)) (node (lf 55528894341157) (lf 12544182333624451366932) (lf 3490133) (lf 55528894341157)) (node (lf 97318457409680) (lf 140202699612319) (lf 123155772080156) (lf 97318457409680))))))
set_option maxRecDepth 524288 in
private def p2456502 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x164a2b8c5cb0b2115be2ec86568adb176c2c4434d8b8e15c21a4c5e50add0d1e2e4856c866f0d341a4430d8bae0cda16dc03905b50c2e1a6830c86130d3418442d3869a0c2a018c34705a600c219bc5d5066d004600883368013002419b400f801e0cda009c65f002516a632d80128b4f198400945a38c4a004a2c9c63f0025164630d80128b13196400945718bf6004a2b7c663002515b6306801286670ccc00942db85b6004a16ec2dd00250cb6196801285b30b6400942df85be004a2b4c5910ad114ce2d785328acb17042b840018b82000203fc56500fd006e2b2801a8a8b15942a244c58b861312298c5930b1114be2c9856e8a5b16a42d145218b5215b2262c5ad098911f62d3847c80ff14c403f406b8a5e01aa02ec52d00b9006e290801a8d8b002439e41cb8426072a2bdc3a70af500fe015803e8a1f0ea428743ef86da0f721afc45f0e450d2616d8720856b082415a419f809e1b12017c02f033d068601781a0860b0d241f742eb85a20baa018c0310609035e01680d68317083c0c542fb85b20bea028c03300a10d2e1a5835e81d300d407440ed806a03b2073c03501cd03ae01a80ea89570d442554401869e10021bbc2dd06ed0bf616c82fc895b0d44256442785be109a186c2db06190c2616d830886170b6c185479d882a112236dc3f70819171618384508a1f0d8c06883928003143c0004041808206d22dcc5b90d6210ba2afc5650abd15762e2855c80ef01dc36d479b884205ca29ec4c108551446072824683c717140f1410f821e0004288853c8f33010c0834797806a00dc126479581c20e7a0e7c213039e09c23c9c04301fd1e4623684e48f1f129427b478d833a08ea3c5c307073d189e26984d50c4d0bfe16c82fe8f13036c1cd46fb848e091406e86fa8f0f036407f4699899e1a623c2c04f02111e0e16082c300c91e0607081068eff16042d8477d8a0a19423bdc36307291de601081b48e5f06ac2548452808f011c39745bf897212dc2df47778c460aec27c41cd839a05ca3bac2530c451dce06583948b7f088c2df837c8ee30a3432a4577813a1dba195c57706551dbe07b854904451db6102827b04451dae101823e8ed3027414282228db3092412381f30db11d9e0ba81b48ecb0d8c1d282e306fe1664214476389760df23b0c19d04911d6617187588ebf034426e823c8ebb0c0c225453b834a1b02291c5230a751d6e20a84468eab1acc11347338e6613920a3c57f0445048e0a381228d9316c427241e983d2075a2bdc4d306c61394364837c8a3715ec28d85b309ca12d425b842d0b320dfa2cbc175046515ce2b9832a8af715ec2cb87548a6f14dc2bd4759882a10a23abc0e1073911ae171846b085d1d5621684bf06fd1d4e17186ce8ea3032c123469989a21a623a7c47308751d3607282488e97028c1bf474989a20ecc3a3c46709c91d1607082468e87142c34e47418d3a1cfe28586548aeb06941224515865614542ba45398b2614e217ac2f508791cf63958197037610ec21e834300420bea292c1590a491cee07082488e731074183847108a91cde23981b68e6b133413b836d0286047a399c6a704411cc605182288b0317142c0472f832e06ea396c36d07151cae0cb82f908791ca61f8837107311c9e300850b0bf11c9607086e68e4710542154721861a11d4184471f860e1b9c26384548e370d8c1c9470f885a135e3598220856b135c15a823c8397072c38780648397072c38d45718ae20caa38ec30708a91c6e15b8270857b0af415f80648e33195438bc4fd0ca11c561fb84f88e2702e41b583868e23084c387c113057209ca386c5010c091c2e14e84f08e130aec1234707879e02e40804705898e0e1a381c0af04611c06144827b0c111bfe28586008dfb06f40b381be8df706a403246f9883a10e237bc4990875062e0c586ee8deb122c27646f3868613b2378c1ad03751bbe150822e8ddb1a6c24c84ec8dd7142c2f046e98a1619aa373c30707391b96286850b0d15149e293844a8dbb193c36e864c8dc7069410a82488dc3142432542258aa2089236fc20304a6089236ec41508be10b22ccc5990b5215f236dc1eb0db304fc032453f8a4614fa354c6a90b2d1b5e2e185968dab061c11746d386da0e1a368c3a70d9f0d8c1bf4633816618ca366c211015608c2365c37f0d931aac2d946c78a16187232bc657002518ce1b7808e8b9f18cc2e780128d8b11dc0ca81ba8d87051c08f45538aa6171429a452b80ba0cac29585c10ae11b061228249029203a21c1c4c7070610f235fc36b073916de10880b30461156e291855a8b6b16dc2da46bd883a11cc22945858b6e161235dc14507b9154629185508d730dac1cc45498a9214de2e185368b7f147c2a745ab815a14a61b783868a4b058403241e38b56131201fc05d007e14a42df852480b301640f146b782fe08822bfc55109ca148c2de451f8a3e15fa35ac1950465167e09485b08a4f1654095c5c50b3d04a62e2855280af04ac09480570216149c289c0010a23144c28846b38a9a1ac62d485988d5f080c11145638a46158a356c2bb054d1aae2e1857a8a97017c03082c48a3b000419585110b5e15ca28cc51d0a95145e00085190a2d1aa62e185b28d4f16cc352c5c30a91055e0af815700c91a8e17883848d231a8434884630d251a86234845f0d2d) (q (ReplayFast.packedGroup 6 0x11c028407580ea01ec0de457782a615da404c387004e1e92403c2130e89201612c875e8fff064c3ff40a18126028428b480381961e4a128c0d104a10e46181839090030dbc16e47ff817608d233ac0d9049113ce14e84f28c8b063411a45b987660b8c2dc84e48a4f105418185270eb10d3e3228501069e19d23e8c7d10a99135e1a8817f09ad1fee101824f04411fd60d782448a93152407944ad83da12b23f7c28d0c4507360d381cc8fb713c42768499054d1f46358835e8f6f0b8c1d987d0844b08942de4591841e16423c4c3730f11154e285862c858f1fb4122817303e20b1a10cc5530479073610c8425030a0732128c2510f6d0d9e00583668b4f097c2d3463f84b618fa3e9c36b0fb51d5601c87f4888f1194223458d8b1a1d523dec24f0ff51ec626c87bc8db3131c3f74367801a1ec216ac2d506cd12be23284ae8a5719c429546c58fc61b62023c0470d891c961e487248adb11cc2b643a180160e823b4c2530fa5169e10287688437086c2d3404183fa01023acc4610eb110e620e84388cb70e9c32d456f8cc61842062c0c50add198e24a86628cc3124c33044518846114219bc039066d0c2e01c830a85a700e416947f78cea00243fb47fd8176064c119413d827a03b23fdc27b055e15521abc35708ca0c523fcc05f009203b408344db89b6067402847f78cea00440078348867b0cf41a547f585a60d7420447bd8b0204ac3de83948fe706b42be437f81460b8c1bf4041831e0102023c477008d15f6239857c8d831f8c36047f188aa0c2601c830880a301cc02881ba856f084c0d482b704891fbe1c28387004e020416f435182fe123c1a845db84be096430a453b88c2176a1d0c00d0a7503961b980e50741178e23084150bc51d7623084150eb91fb6124814904891fae15d84f68fd312840e3847c8eab09e430c85f9044e05fc152860a8ad714c42cd44b1891e05fc3aa8350888f0b8c20a87590b2a15ac09584b1088d1f9e1b787e5099608ca3f2c18703260b723f1c035006e09220dbc1b700e607fa3f0c1a90582091200fc1b7003e06f229dc2150a7515d610a8574828706b41244087810e050a3efc197037d1b5610786d48fbb0d0c17f4573842a085c2c4403f85d200fa22ec387070a02cc16c4351882a1174215417182e208442c4429f853e08d21a7c351069e13d20a1c14301d1072605c83cf071901762b981c900b91f6e1df83868fb30fcc27c47d7842a06bc124453d8a7a089a3eac21505b501ce0db807303751d3610b874c8adb10740cb818905b6115222bc475060e115a073c30d001e004416e82db0ada0fdc1d08399078e039a10ec0110439020e1ba808307b91f4e10184d50e6508760078009061a087428a47d186fe12fc21447cd897213043e684e48f9f1f2c318458f89aa094c10182950b1d1c6e07e8248882f105c38d46bf81c20f0c35f47cd8d5210aa0dcc1ad037104f6084813d02091f2e28586388f9306b412247c78492132c1cd458f82fe1cca2abc2e30da1045608a83dc860b163c182452d85c20e1226dc4db01a20eb4181852d072a130c25f823f0aae112a296c4db0b16161c2ad852d047e130422547c587ee0e641cf837301ce052427c47c389860e523b2c0b9071915ae214856b06291d861f68764803b007401281ba8ddf0634377420184021d823e0c36307211efe1b58384846302dc11847bd897e111a3ddc42309991ee605e8389004204123dbc0a30aa91ed6214859906f51ece0bf82288a6f14dc0794535872614d407947b1841e14ea3d7c47f09d91e860c981870b9d1d963d084f48afb107422a41ef89960e1a0eac28d0502185a0b7c1ef02dd045e10d811704e505be0b781d4895f0b8c20a83b509b20c0c3b286cf0af215f40958521088e12bc18a47ad81720e1a2abc52d0aad1eae1c387a9804e0bf2044c08901d91e9e105824886cf0d9c1b4851c8f4b085410b82d88f470bc421e84c707111e8624f84468f3f10a425f837a8e7b03941b986e68d9f0ea436742b3841608ca158c2b305620172391c375042213322b7c0c1015e15ba390c41708511c6e2b984190a2519ce1fb86728bbf10940d78452850f0a04143861886cb0d941bd452b8bbe1974295459184221642381c41d08e210ea339c3c5081919be1b884cc8b5319bc2d446638936197a330c4970cbf19cc0088009001e004a32dc4d30e35196626a86148caf0cec1f5458d854617e228ac2dd05be133219dc37d06760dfa1f5c5150b1a0faa168c2d505a20dfa1eac36507aa0df231fc0a30ed910e6177847108711896209842a8bb307d425645a9801216a207ac2a309e100b632285d8805700b401580f48ad71b5c2b5442d8b3a10b230dc47f0955183612282490292020407445358b0214d22fdc08b0999178e171842c8bbb13d40fa84f88bb7105422545d98022003c00485888baf028c111446b891e11aa2eac2110e05173626383988b5300442d442fb887a10ec1a182fa88a3129422842998286021c076405985320162244c4a5084612222aac2030b5e088c35285548b97107c26645c984260aec13b45c78436086419945c386860e2a2e0c10901fe0f0c07645af840608f22d6c203047516a6007856e8b4f132c10c82d90715072e14c81ca8a1f137428740138bc2004a2d1c5dd0b51164e2f185a68b2317342d145898ba6) (ReplayFast.packedGroup 6 0x91400e81eb0095080609584150a7608040f144df8152137a025c3d10a4a040c08480dd0095179621287fd0a290b9e1f482e706f50a7e0c6829e86fb0d8c1d28390869b064c1a6434786c60e9c1be4187831a061c0c98346818303043014593841a1792060c0c10b25195e32b87628cef064c0c380128cdb082c3774667893600b21c0c2e707010a7e05b829e8c6f069c16d4529842202ac119443d883e205a01ac473087900ce05f80330a5200d2317c033006918ae3d587be8c53013c080461f8daa1b343ff85888bdf02b42f7460f8c260a0430446058176004a299c0a70d5d008e01182fc871312642994033808600cc05f8233030e20041c34035817e041411987fd006a061c3f282d9071117f605580d9020917be05e85888bdb06b4239856d0de107060e0817287b70f6c1bb45e5852e08ba2ecc0e1020a040c03886c48b47132c3ea87568afb06140da81fb03fa01920c7c27f04f617d20aac003008605540fd818f035206d22b0c187032616220aac043016a05520adc04902b603fa0aac0ff02aa158201bc0371032092a025c033009515a614585f28a8702ac05d858889c3138432a84ff0c95138628685010d1d137e05a857083ab15a42a141cf8e02185c13e8606835f07540e7861e80b310940d740398166031c28a402b8056134426a80590cfe1a642f7862b09be00e434444df80b21344412405989aa016431684d500b2133e285862280b3016426781ad0bca0fdc26f80e1078e1f1a26fc02b0be200ac25ac50b0bd1016626a8059104218a202cc02b096a137c27084d30b4603840d685cd04921d34265821507e21c942be881d00b1168e324850d0cf912d62f6850d0bd101660d684cf09aa016433b86670b461a1c00182e30f0612d4020817f0c1d15f607083c30d7e1ee416d43f1899206b41f885fc899f133c2ec869c896706b4259857c8bb3133c39f457d8afa1f5412445cd835a092a1fec3fd09e916fe0c886f68aef0f0c389456182b60192299c29b09dd039e00480e68a3312a403e403981c20f1c1fb8039073d06be0d7845489731f8c3c186fa896f0ab424f83ed09f512d625a84b90e1d012e02580648967010c0d6824b0492007c00e807701fd0fc6239804686ff010c3cc810500ee00940da402b84be00ac26883378c9e142c34b4137892613b2015c02b09aa154c3114119878a1f12015c02b01af0174043c5070a161a6a03ec459066e114a02ec77d0ca500ae0d680870e5612dc25c811907e217642f283f70b9a17fc1db85d70a9e147c3a582e1005619041bf805d0c9900ae25b83b70972175c2a7851f0e960b8439583f709ea129416082bb055a08dc10f84ed09e200ac356805d0dd60a1a02ec1ad08e6107421e81970ada17f440a402b81460edc25c85d70a9e147c16884b7067614e401585190ac2151c2ae85bf09a612cc152872702a615dc1f087cb01e60b3c034850b04ca099c09b807d01ae19c4299805c8bff191c28586788b9b0f1423a83070b9a11522f2c4d305191766269872b01de087c3e9828c88af142c34043f189a61cac38a828d8d02142c3244287854a055c24e833f081d046626784d30d0a06b4043872b096e12e408c82870cf60edc2eb854f0a3e1d2c17084ed08ae19b41bf869508e6107424985d908a50a1e26784d30d0a179439583bf06d620243df880b0d06109416c873d0f51046626784d30d0a19542f281ad010e1cac10f84b709720a34143867b076e175c2a7851f0e960b8427684570cda0dfc34a8473083a125c249843d0fee15b41f8837107ba04643ed4457878a11d41838457063a1ca423f83590fed0a1e40484c9050e0932146c4cf09a61a142f281ad0e5612e4109824d01960a1c33d80a3076e175c2a7853901e6054c3858604850f0efc1b584cd084a1b62043c087039a135431740878e56133c07781cd0ee2021c0e782bb0e29073e10f81cf050e0a3431841cf9046194a043c4d30c920a3404341cd84f213c20e5c81f02370a2c13d85f6822f1b9432540598c52192c13c828b051a0a2413d85ff0d1a183c31b82bb0426045c0e68273039e1e5c2d1811b0396063c02c8008904b1434327482384f618ea410c50d0c45207e31882850bf12076286881b8a121942043c4d3010e192202cc1fd0936016240bc493087d19fe26884d30cfd007e26481ad08aa007c3ea472b8dca1b8632886e50dc11a0e239841d0e5617f4266408789a61344313867f0d0606b404346358c6a1a4c236866a8cd30aec109824c8c6b11bc23486688bfb06b43ea857c810f0a2c13d85fd0c6a0aec1098087102d20660d48064902f0a741394087810e093240ac37309991f5610b87d48f8b0c1c3e2480986d60efc26688090f7d204e17c82f710230c34007801105b1203e24b84ec901b1084266470984261c223e9c3f706d60efc3e9839b101613c42068081026203223f7c2f307191d5610984cc806f00d401b824a86ff0ed41bf403980720fdc38a87550f0515de25c8576869f0a9427840e7869e039a10ec34f043900261a78008801f0d3c0074011869e004203bc34f00ed1e0e1a78782857b0d3c15e46fb869e1bea362c34f0d8914961a7852483970d3c0e54065869e01920abc34f02ad18be3f7862e8ee31dc434f47378ada1cda028c47300a1202e1c28027070d1ea61c283870de61ea2028c41d0ada))) (q (ReplayFast.packedGroup 6 0xf2c351419180ba094430c8091050e09e40ba82290d4a16cc2a686b1015a17a404280810056064414d864d0c62081410c8641057e192c1dd829e857f19341e5838505c21b743738649075e0a7e27284690ca10a1e328850509e2194a133c32f066a127212ac3bf0f7d09460598560849b0eac27241bd8b32155a00ec1ad09c2013c07080d9037a12b400e421988da097c1de857c80170694005413d827a0412106c1ab0a31080621984cc83ef058427041df84120abc40241b9853613c20d9c2ef0461055e10b851082330efc36d411582fe1fea088c1290f1903de1ff811481eb19b430440e98cda17ca073c0e70ad2181a073c28f051217d200fc087039a007a057c4e50b3e201200fc501003e1d0a01fc46d09ca16cc35586d70595007e130801e807708cc12481b30641007e372850b01ce105c01f80f702220aec31c80f50d02134c1b1801f076e027c0a9812509e213b408c84f508fe02bc15081e103be187431f82050ede1a9401d85b309ca116c0dc40af8cbe0b0c00f812501de1274356841d041613341ba80e9015d046626983ed07e614d433180cb015d04463ec878f0cbd03de0738417007e03d434084d306c617841db801f013e054c09284f1101e083434984ed067e06b405780cb0a6a04441f6866b09f2103c23a8783019f01dc03881bc815f02bc12a86ac815f06b4126866904160a9a01fc0f50d02007c01f84ed015e13e427a82c10c3502be26983630bc20edc04f8153015e0fb41f985350cbe198c1d480cf08f211fc30886a109ee15ec272878307c20fa42de80670a56158c07b403f8d2e134c33883b7003e027c0a980af101e08343498691007e184207ac01f013e04941fb871509ea0b0c15d80f5094a046432f837107ba047410b80e5089e19ba08cc7150bc21e0c1fb83b7101e0d6c3498409081e0f1403b80710cd618d4171851b035a1d9a07ac71505820fdc07a84f481ef07dc16740e78a16007c05783b701ce189c043862d04a21a0430e80d10432082422b403f89ca16f42d985630a461aac36b82cf053e03dc36781f7019e00fa073c3b701de105c073844909d903d63d784aa81cf18b438a83f709ea07d41c782bf0f5e12ac08c80f501ce13c40ab8297040618720abc4f1101e083414b86930c6a184430e817f0af903d61b883dd04de13c200fc2610a16007c286868a803f1c9c28580870e160f8c07a80af090e151c2a786a50a3e16cc2ae870b0806028c01584eb003e197433886390d0208141db834706c60cec0ab81e304ca099c23d83d707d5055e27384e90401007e27684f10e2a0fdc16084f508fe007c2f08286803f13b41fb84f508fe1c5416086610bc212ac3c18157076e139420e840f08b619bc03d801e890f18fc31c43e38a16121a1c0c3e30701121e07a8087015e1c9c372870b09da1124128c62d04a21a02224c71507ee112409f848589ea07d416244498e2a0fdc339854b0892103a223c303088d03d607a86c688930cfc1a543a98cc21a4a1a6c4dd09190c8e09f82c4859b05d437a837e81eb021c07a86fe859711b437a87b685930aec122425b88da139435487b6815f02bc2808742841b126c27641db8de6125c37c40af859a0b241a683a906c60b2c051825b00560ab4057850b0c5a13e427b83ed0a6a032c37281db0c7218fc10285470a9e1a943b785810a3e16cc01d87c10d9e1394180831305c2116c191866a83b70e3c1bc820d0cd206a40ed84aa880b05fc1efc7cd0af90c8e190840506450b2e165834d010e1b1c22480f5055a134c1d4836309f20fb41ef82cd0a6a027c39344578b5a18e2224c0f5055a13e41f685ad0aa60ea415780d10a1e17dc2c58523053d08c61868230882f141c34d43df84160ab43a8434d88ae0ab41a64231801e08c21a6c7150dc90836109824c83b7121c24285c9011a1d52057c0a3015e0ea406885488327064c159416f87b21b0a034c48702dd00fe03481db007d00be0178448831b1b3436a818d041a02dc20b418d8bee0d342c9418b831a0a840c586cd0c0a08d21b2c3df06c9076e3ac81db0bc516e604e86ae8b5f202c1c282ed1021165e30685968b5b0a5c2784275890609d2036c06d0265123606881290b021232293c09d0aa912363e1875e88bb202c22e422f818e02cc00940c5846a08bc10780c488c302f43f7402980520b621edc023026509561058142849b06b4126421984aa086414f408d811a0f6a118c009002214520c3c231016e08440c38234882f1e8411a420d853a083411842ff814e0a2c357409b88e60bfa00dc09b00350dfe23685b8835f0a440d742e589b21182163c48d0b59006e172801a8527085416341af852606ba16bc2d7082d000e001837e896711cc259446188c2149a2d6c4e70fd1155601585548afb00ac399400b801615f2128c4dd04a1164601587bc8097085c0254035883a00d21bec4d906f914ee26c875c8a6f08543fa44df805616ba216c02b0b590d1605b84de80470d1401144278416164217fc41d0b7d0b7e02481b481330264103c20704450a7e0a9809f01e506be14081af0c1e0a7c2fb42018976195a088c3b502a6027c29b875281c7120421340c1860616043b98200815f080c2eb40558c0602bc060403d8de60bfa00dc055030200f400d842c8097038c088808e803b013c0d68475037a01f42ef84c905be) (q (ReplayFast.packedGroup 6 0x114c27583eb089a0fc43f6836f03da07ec22481b6801b001400680b308ba0e2c1e582fc81b30c3407081f70d8900561d9846d05c610a43db842f0e4212fc20c8015012e0dec28b83e107d20caa025c6ab0dae1e7a00cc0d90152056c0258064802f006400b8228869302d40548348884b114406c8472821b05fc3b44025892613bc01284248217042c086851c8a9310ac2098548808f0c940ca83eb033e011c17d455b87ee13e2200c3d90801154e1b686a28a93082c26643c186d60f0209ec2df0b5604f2293c0d90f4d1476293851c85af149c16b42d58a4e0b52158c527056114de29385648657149c195422581460894213453587661392296c475035a1d3418444eb835a1162230c35d063d032627280c90b790e661e2839888170654294440386d618aa1e0c30707810ffe206807908110eb61ff81a70911095610f825482cf0eb40b3439189b20e420e0c48f03810bfe1e585ae849f093c17f4115851204520d7c4eb035d0f3e1e784608803100c20041178816045a207c40f022d103620681168813102408b44118822045a0b0c161022d05660ac8116877f0efc08b43c7878e045a1e2c3c5022d0f461e8811686b70d6c08b4407880e045a1aec35d022d0fe61fc811687f70fec08b43f587ea045a1f9c3f3022d0fde1fb811686b30d6408b415d82ba045a0afc15f022d0f361e6811687970f2c08b4433892e10ca244c30706a10e461c8877f091114ae14a86b68a4f19c4285864287230eac1c841fd84be09742f441fb83fa07ec0324525842e19d228dc4eb010d14660d381ba8a2b11dc17a45118416050a164c213059113861c7830908e90e0e17887a307060e2a26ec3250999134636584e489870f7c21783a30a5900a60148778889b06b4229836f089912de14a87b2850b06b40dd40dd81ba0192113c285044d12ce18184d90ef615ac3ac44ad8d9a004a0f8c36b099900a60f88028819f07c4067445d83e21172243c1f1090d12ae0f887e688a307c4228403983e200e2254c1f10fc912960f887a4893707c42e3421b83e2086a16cc1f105b10cce0f8833285bb07c416e432d83e20cb203bc1f100ed12360f88782857b07c415e406583e20192244c3ab0e8d109e1db84e484330a0c10c43c187820e6219bc1f1084e1452106c20d066d0a1e1438336837706ec19b4025804a0cda221c4430c35076e0ed833681c7110c07144878bca0cda0a1c143066d11ee3e4833688eb1fcc19b409b81360cda01ac035066d11ce2f6833688e31eec19b446b888619fa22cc6bd066d0fc61f8833688af173419b44558f1e0cda229c683066d1146259833680fb01f419b444f8f160cda226c737066d01460288336889315b419b44398b8a0cda219c439066d1096381833688471c7c19b441d8e720cda0d8c1b1066d06ae0d58336834f069c19b4307860e0cda20bc4a9066d1016252833687ff109419b41ad835a0cda1f5c473066d0f8e23a833687af11c419b43c3888612aa1ddc459066d0e76229833686a3115419b434d88861a421a3c44d066d0d062118336864b107419b430b88860c2a169c44305a50c8610182530d6e05fc3e841d586820d2a018c03103aa0682175c2eb002e0064113430d87921e0210cc20502fe0862177c0430fbd0b7e1b583c3070d09a61028268859f02fc2d58387099618ba0a7c2110c650336066814f01e506f60de846a859702ec01e831e857f02ac3c342ab89160b84217429f842a069416f84b8840f036410b815b0971059e12c84d108ce0c0c0b341c985da0722049c093040d06ee027847503750a1e20e874e82470f6409140db86e6036c1ce42558bb60344293425184a2097412b861484a31dd430c424988b61a44228863708a508c624984970309088614487b283e31bac2e941d386a21acc060416982d2182a0e0c469080906460688590830b0c340088009001e0b6416e838482df1b4c118416d84f208841148205013a18c414e85f882d7132c1b08773049105a624a866682cf03442c0834d0f6212dc1cb4119841e1622064c2090abe156c11d8265033a0702060c20502fe0a0c110405984161ad2012c4890f1e05a413681f103a50076143827904a21864012809102ea0644006818902ce06140b4816d02d6007437080590bd20324098845b0056097c11486a50b66139438b83af0caa046432440598c3219340068279012202e41e682ab054e1c6422d805909da188c24586df0ed21534358835f085e193c17084750f7e19041d58648803b206c00e40598cd20aec39a401d84a218640c881890c9a05ac0b68169030a059c1438279005602440ba85d30c9601642ca859d0aa21b7c11482270c46097c25e84c30bd202e41e682ab10121924276801d0c9e0c2c0b78641075603020b7c16b009e0c941ae84b90e310166325825501720aac0b782a6803b177c3eb853700b211fc356801d061105be1e680b90c9a13b4245835f0c9e05bc3d4836b0fe105be00685d302de1494397871882df174c208840d0ca20d740b7827709fa0af432a42558c32193413c802b012217a412f82290d4a16cc0cd8641053e0ebc324825505c21c7436e419b877a1e420c8c2510c3200942c480ad0bd2097c048828704f2094430c817504521a942d980250b1202b42f48085005606440cd82bf0c820ef4272846f0ca10afe32885090c96) (ReplayFast.packedGroup 6 0x73c0b281550ae1015602a818701d1015630980550c89039e07080e7023614043a0870901ea06bc31d411b81c21b8c0ad8617039e046c0b281550b9d056e070870902b60a2c280862082b7038440382b9056e0194024870903ee03fc38680e10dc614041a440e784f2038437181d905120a3c148818d039e039c15b8711068a056c032418d81c2082c0c682470a0218ec15d869e82d7042415b804900c9059610b873b06e606a400c41638dd21902096c2050259057e10282268263041c27f83c6825f013c1e88106825b0a0c258411f814e06f208ac477070503de0b0815900c902760db81a5060605aa041c3c70ab613d41ff812f0819017e0ec82a6806300c427880868063017c34985010d3a021c286825d04f200c40488083013a0a9414e86110c7205fc10280c10a8e15342c086b101ee19e400f85f102ba10341f683f70d020e9c32d857d019618a431a40f78d261b4c276838d0e0a0e1c24582e10de60dbc217835f0cbe18d420282f3049102760418031012209e402f86930a021a74043850d04ba087c30080a7013a19e42f886d305be13b41c686810ade198c379817f054e197c23f87eb09ee18b415682bd04060584096857d08220d7431a4083806214340418601014e027433c83cd0be1020e13c805f0d26021c152829d0c2218e40bf8205022900c602f8693010e143412e802b043e00c408f81650d4a16cc272863501ee017c10f8031023e00ac12e80870d26059435285b309ca18d422d850d0a021a7404183ed07f60fdc1f986810cbe057c33c84ed0de60cfc193838d0822013c026813102c505963b682210c720a6c308415f8056151c2a786a50b02147c2d987c10aae1b4427283010cd60b8422d83590639020e286808700621024041815f0cbd04ee27a84f9025f123415e81f50645020e28680870062103402f80830cf2007c2f8850d0a0213aa041c32f0105047e28680870a021a741d1812f023e1034204815f0cbe059433c808389da1b4c1f7849d010604c409d829b02390596280869d0a1a007c1d385f10d0205642ad83fd03ea01920afc33f09d9047e09783a307f60fdc1f980650d02197c1d383af075619e42f8866b0b560f3c27681c905fe0cb4331811f09960a9c15e81d104ed04be1d183ff07ee0fcc340865f075e0d6c2f88161082100c604383350062198c276406182c20d7408b403184f2017c34985010d3a021c286825d0056087c308817f0442151c2a6812902561ac40188601054e018415686ad057a18b4101855504760454065819d025e15f422d834d068210141ce412f8056138c096868107ee13d41cf849f080a0c043ad412d8c5a09541d585f10cd605841ae841080c31a4c22a86f506bd00c602f869304ba184411086a50b66153435885470b0204a40bf82790a021a74043850d00560a7431c8205022a00c42ad84550d020d3403084e4822b017c286825d074615f431a80f787a20f2c2164031840a1434198805f0a021a7412e802b01ee1a0408a840d08220fb41fd803106ba19ac31a824c80630ab4102825d005612341a580650c5a0c3c0f281910aaa08ec2f880cb009e040438380a9016a19e400983a70f8205942be844500610456156815f02ba12342f888050c5903de1fb840d07fe13d409f84a700c901861d383af0cf217c43b282ab09d9017e043805f0cc213b202fc0870a021a74283850d043e0fcc37684f109da017c153811500c2057c07b840f0a9613d422183eb035a01d208ac3f3065e045433c801f0be20574207840d07a20d2a08ac3f307de04bc096872d081e0bc419e405f810e140428684f10d3a0fcc02f867902230fbc13784f880bf1404286869d07e6017c15e848880bf007c2f880870a021434278829d0c021a741f9825d00560ffc1e883c70cd60c2407b82ad057609bc31683dd0406017c12784c708b6119c2a3811106a103de280869d0a1a0fcc244405f810e140428684f10d3a0fcc00f85f104ae135402f8639053a180412786a50b6613941d183a707fe1a0415e855a80bf021c280850d09e21a741f9834f03b2087c12b84d504c60a9c0ae840d074613942de855104c608dc280850d0d3a03dc33c801f049e17c4300815d09da045424b83f3081e10341e8834b00be121207bc5010d3a14341a781d9043e08dc407813709e2197c15383f306da03dc24241b388b61984226843b0882119c264841f036619aa1a7c3a90c22095c2868087089e17c42778679049e0d3a242c5010d3a121424444ef879a06e431c84ed0eda045404886d2889f113c1a7c34f0c01122628084f90d39113e14585b8885b17c400f867888471224227819d01960bf21d4c3a90d021a942d985470252184412b84d50a021434283869d07ee156c27a82ad03ea137c21680cb033a1a741fb86ed084613941d183ff081a04fc032442388b60d3431a83c508450ea635285b30a8e04a4308825709aa14342808507010e1a741d48679074e007c27285f10dda18d41e8801f0be213ac2b784ec89d71a741f9840d07fe05642ee8064875318441a781b909da18e42b781df07e60fbc2f883cd08a610340ac811c822b0ea408a856e88e70f342064453879a16aa228c3d10f09065e0cb8514889b0c9421d4419852e18c21f8c69b05461872195c0b3018e0cb2108c21110290bf6015876a83f7028c36f41b7835a)))) (q (q (ReplayFast.packedGroup 6 0xfb409d40ab841a0256264848680c718e404386790ca2140434e811b003e17c4041862d04120abc1d384d3071e00c430e818b009e0f4403180f702b2025408280bb015608b400981a3037606d40cf830b03da07ac01e831f080e13ea04ac6390c5a0abc104825709a6032c11e85590a62196c1f6848480c70f4402786510c5a095c018861d08a204bc04080bb019603b43fc8013047a018c0ff86fd0252116c364408381061a02043c6510062187407785f1012a0a8404340ef8ca200c430e80db879a0b3a04ac651022618e415480db0c5a140434e80ef0d26048c34083bf06d602543d4412389aa044c300815304c200c430e83af03be03442ac81290a7216c4079819b012219ac25583cb070d03be276866107e60fbc24481450909036e08982a901de1944018861d041613b401c84cd0902036c24e85c3068608bc05483a081b700e402c80db045d046e34d81198a0e1942089c6510226045628384f10d35044e018851b07e1043e0188650820f1b5425640f58cee08d2074c20b0fc10396001862281c31b4c0b44081820e020408440d9876e0ef41d186490caa190404a8646818b0a8407340c388de14d2060c4b50be101ce0d683e300e502ce0cc83d705e9020e1fb80828023128c0e1847c801f0044004800f05b502c620d82c6812b1efc1fb86b901270c6420440518a5a06b4028408f89b20c0c2c0812b0ec20df203cc09507ce0b5a036c5a70f9d00a61df86b8804f13b424984970ca200b4013850901d1009e2498497005a0db432882790c8211bc01380290c32094c10180d88053124c24b802d06da00a403680b3018e08ac4068588804f124c24b802d06da00a40368499004e10c403c822b099901e61b68379000e0a9c24d84cc80db124c24b802d06da0de424c80070ca20e2c17c8435086201b404782a700f207c4108811880f30c2403c408f8436133203cc4cd02e20d42036c6d30c8211bc28483bf079a19242f4825909b500a600e8437071500862a886d70a79001e07380070c8e13c4320881b079613b4010864d01d208c2010c81b09da122c1e582a30c320a74318806d071a194417080210b3a1544014815d08a101b6151861902fe13b4245829d0c62081413c8125012202e42c685e903fa153432886b1038211a41d784c306d61922014c5e903fa03040b681150c990086234811a800f191c0038619054617542b080c4800f024c328800703fa03943b24007800e07f4058845304a6188c28182070ca9001e07380070b1207f405c821f0042094c31184a500520bdc210818900f205741e6806d02d605bc14e84f3022609d203cc1890a0601e432a406d80da0a4a014c30f0a121c2c0474021834a1dd2003c2e105f2193405085950256001c0ce81fd0aee192429d81ad0ee9001e01080c3000e07f4072813d03de042403b8244800f001c014408f8172023c0ae83cd08a6048c1ed87648127039c278829d054618c430c881b012619442f483cd01720e3436985770c920384060864d026e204a070c02b0d4a16cc1d5846f09c90286236848f0235024e07384f110360a8c30c802b053a18c4102863d0ba209e41878125077a0864326865108de13942be85b10b7a16ec0ba817702fa04a42ae85810aa214bc11180930122028400085670a8203d43248309027e043c098830308ea188c06880e1056a1952087c2050652071c273826904ca04e4087413f8c9a0b84175843d0e5a0ce40164131862a0c5c1aa80f105aa0e5208dc17f085d039e073860a822b05d408a40f586d60efc1c340e98796154a073c50b0c21039628483cc81c304a4129820301a21d7c0b382fd03ce068206dc21510190366015838b070a02441d18146815b06743ce81ac81530efc3df406d88a60f3427882a701721eb4047815d0996048c084806d097100e61b5836f041612a411980bf074200e204ec3e30759023e0ae847280f3000c1c784b900920ee416481b5084a10843cd846b060607a42e58483013a10fc2c382e10a420d5a033c4970926003a02ac3f3081d006619d83d50a6e0c12001c01900aa0a3407083c70006168c39d81a9035a015c3628065025e052c169879480af01240b0810680070a341e3805501c21e64001816104821b1202ac28d01c21d142658019078e168c1cd879907f2058401b40198a1a0a34072828d01c21b8c00c858900aa010c083805701c21d1422b84cb05a61d5a02ac043061a0f2407080570e8a092c26581a90736050402a4057800604fc0d4805580ca1944284816080330a3400c8091011e1864015863d0ba2015407082170e9a0dcc0ab80a9015a06740d685f90c8e039c027830d079203640a686c500ee036c384806702c201e4180863107ca0ec4074864d08be105422585a50b42154429f86ab02be0e040bf818302f6015a074c477037e080419340e7851a1d340d6837305a603943ab401981c21b8c0738589042e1d340ab85d9035206b41e482d30031039e0708043020a039640d83c6811f0384371820b02861e9c1238543035217641e482d300321ff42c440198bb20f1c07083730032023c072814507b21004384812080ab09e402a861f00aa038430c80e70c62201c38482b705721954032804903ee04c2073c05501c21b8c13182830396182c0b281550b11015613c80e10dc6039c131827b04fe0a0413e8055031e) (q (ReplayFast.packedGroup 6 0xe9c1f181290d621924312818a802b030c2d986ab0dae0052018c01302ee002e3be8653018a186401880bd03fa002c2ff84ed00f60f34070400b8efa194c0628619006202f40fe813501f6002c320804102be01840a5812480831df403686528017031430c80ab014e023c0d6852500da05840af814702960194024804100161622036c12302d213b2018c77d0ca6031430c802b01f6004c2348031015613b4074816902460fbc03685e901b203f2036c3cd08a60472018c77d0ca6031430c802b01f6004c23485ff006217a41db84e50b7a154405580e900d900c63be8653018a186401580fb002611a405580a70346188c0728363074e1344171864109e213b40188169019205c414241a38efa194c05581a30c92007e1e3801e83471df432980c50c3200ac07d801308d20e9c27285bd0aa207342994025804a07bc0bec1a902f9068626984d501c902de05780b708a1067e1ac80ba833305840af8061028e052c032419382a6118403240c5818a13c200fc11301f2103400f815e83231f341124177831e1864057817701f6070414181110c6102ae05584f0831f058c278418d8632045a011c3cd0132008a08ec40d02b204720c5c3c50226108a031c02b00c5061e1838028830b096426a83af01a213942cf823e83070ab40af417d82a6091209ac13503f904de27e801282370dcc0cb82dc8047008c0844119877e03ba088c16509e1008e011811081f7046c32640f982260582014c113005102f608c877480af04dc2f482570bcd00de02b803680f71c5c2f781a5017a15cc00e82450dc61c6c3f6815301f203ec03281b500f61944284841082f70dac1df8113073500062728469000219320bbc3a3074e1034089864882e3048c043410981320e32077c36b01de100a05ac4cd011a09ca022c045016a04220b7c34102aa05841dd8113061105b61f6815e82cf05140af408782c2021c0af40f1891e1d642cd852f05c611941da8303095e059c078831682d70fb4089837d0c91059e2478140824b054c032405f824a017a090c12502410476092811c826704cc39340ab81561c9a05ac0b50e4d059614e872682c70a8c39340b7816e1c9a0b0c4f50e81057e27c874082bb13dc3a0415b89f61d020abc3fb0e810556202874082a70b043a0414b85861d020a3c4170e81051615d874080330b4400c403f876600fa06cc3af01b1050e1d9825a80230ebc0084051824e0142006c36f001905061d284b2826b046409a40b3864a02ca030c3d100c1031e0638192827f082c23d413784c204da09dc3bd02c504e603781d4826f096431141358c32094c07241318656170a076c469091e030428580078c32001c324408981da02242fd412789c2000a091c3f30e81046e28586928233097436341158a16004a089c3f70e81044609a8726821f06c41ce410d88120d640c285a880c7018c39840d587ea1aea00dc1e30856006c1b480d4820f06b436040a586c60b8c1d9842f0b3a166c2a2851f0da20b9c1bd80a5012e049c0ee81c5038e1472081c1a702e503f62bf806c800f05fc26983af04be0f7c3e68225000d005e00b864081eb00ac32c40dd881e0cfc05d40d582f2144a047c41508be1d042ab808f0af102e605384b6815f0574393409981721c9a003c289000d011e236810c805f0a542994007852a001c393402581ee0424081804901b9007e0fa80f6802f17ac00f86648023135412c80ae800313f428586550a121414329813709da125c01683f309e20a742fc80110c92005c0888647014e00041298776802f142c282865309fa1954278802504d613e2008c3f306e2156c13783dc8003142c2fc802b0a0a194c09b84ed092e00b41e98047091613c413c863d0ba20d8c2bd83a709a20fa427282e10b6216f42da812b0aa20264114801704461abc0ba81770002147425e84c1006a150400884a1005d009628585050ca6035427e86550a12116c237846303b6190419284dd004a065c01683f306ea0ccc27884f9034e0624136879a81df0d0c1c240e783b2099a003c1d9000d00960ec80248017002c07340e98372039a034c1d900d103561c480e68137026c07340418082039a064c49501cd02ee0ec849c81570a94073405b83b2016a02ac1d903ad011e24c80e6806307840734013806217c400981190d36043c30e8297008d00c608d8651002600c400f861d0cf20a5c02a408783ea0f0a041c02b04be169c031c6a7084d004e328850d0ca2004c08a40558daa16dc11780f4808f1ffc08340138ca200c430e80870cf2007c28085f10d3a004c10580e9097203dc02482bf01d203dc10584b90ffa08dc33b833705660a7c37180fd00f61042009c0870cf2194400f85f10c72140434e811b01060e9c26980310c3a18b412b8209055e018c33580ab017619dc07780130e9213941f5832503b606cc17d805505de01ec1a540138062187433b82af0412095c33c8363074e134c00f85f10226180413f85010cba16c42d981290d5608f411d80cb01aa0674023839108ce048c3fe823300260244210801909ce0322091c20f04561e4c00940ef817619dc33586930c6a00fc27280910b6208cc094820f047a200c00940bb817619aa055c6510c5a095c00f85f101060d8c26980310c3a03dc0b080ab0177102c29482cd0d2502ae3288257071e00c430e80ab0722) (ReplayFast.packedGroup 6 0xa010c41d0005007e01a8002803b0164001401b8892000a00cc493000500560c480028023125c001400d832a000a005c34b081d000e00984fd0005001e1a081550739000e0098509000500160aa815c800704540088003001600141bc805d09da039c0038113077e03e400f80ee800f03ec0098469091617a400380c700720d9c098800d0b11001600a8011000617a400580fb0bfe1df4329801308d2001408980f902be07d40a2814b0c620194041861909da11fc22180bb035a0cfc3a6840f0ac201c403b81b4800b03ec0058003002200542ff877d0ca6004c234848f0bd2027c0038649041605f427680e700321904002815f02c2052c221806507c606b41ae80cf081d0016105817d06ce03ec1f6815700ca01341ae801b0616038c2668377000a021404587dd0075006e1058511020e01cc065808b02ea196c2b585488033082c07881bd035a165a00ac015000617a400580fb00ba13b4088818f0026122c318861908d207f410c81d3000e061c3204015800617a400580fb0bfe0edc02e8013031e123c2348619005605fc0fe81908023006400a8003001603ec02e84ed01ce006c1e58011022600a404980a880230f2c009846909da122c27883790c46135402b85e9000e19242d68419075e08242728011030a16c4156819d0b0200740ad801f88fe043200ec5e90c46192406883af079613541f68157072603ac0908361029e0bfc22e8561090612041078172803703ec02e801308d20054276848b09e2006431184d50006015c2f4800b0c7a1744320813b0232066c00386490b6216cc2da84190dae082400882ad02da08242c080d107260e5c25d84bf003610a415883130622014c0fc815100d5006600a800300ae002c07d805d09da04440c780130c62186407681d302260efc1e080ee802b188c26a800300ae17a400580fb0bfe01740098469084e16f42a880190c32005400e401982fe07ea00ac0fb000617a404f846900ae188c26a84270b661aac00583b70b7a148c06685b10b020054320801f0c9203441b1850f01e60fb400c814d08f213b40cf840e803f044c1e280f902be07d42d68323081900760c7805c802b1744171819b0b661b5c00a8653003a004c0508618803b00fc04f818e802b066c2d986d70d560b8c23683b709220d941bf8143009610a40c080788007000c1e6801500f6009200ac003001603ec00a801f071e008402783cd003a186405f813c803b0a5431182530406013c1e6845300260f3c09e858909ae007428c4021809e0f34057809902120f3c08082ed053204cc02d806f0821007e00a86230006002c07d8649022600a400f83cd015e063408440158c46000c00580fb0c8211b400a83ab0046163c0108618804719041e680fb015e026401181ef04f200cc0238618802b03ec31180030016192400a801f803e008606d8002803f19240bd80cb0226186409a82030a56151c094818309bd0056001817b01be0f340898789015e026408481170b82012419e40038efa194c00f83d1009e0054001838f0042186410585fd0ffa15842c4803d050a06942ba830b0fda064a010c5ff002a000c1d38363003e03ec00984690016123c0d0817f00620a540538021006e06640af812d028a1f3a01bc00307a20fb40ab8393019604bc01b815301ed00862c580210b0500c600a8003071e007c02783d10efa194c009800b01f602bc088804508a2103420880810c6215cc048812306b20ddc09684710059005600f83d101f61df43298013001600542ff81a10c7a174431182530c3202dc30f82970832018432483a7006213b4073804100da10241ac808f0059010620a83a706c60824234848f0b16160c2c286ab0dae131405882e708520d7c27482e902f21474085809701a601fa018c01f07a200c40b0814701ee1032018c5ff0efa194c00f80150c46094c30c861f052e018432483a701f6004c234800b091e06840ab806d00fa160c20980950dae10ac0ba8528803f03ec3be8653002611a4005848f0bfe068431e85d10c82007c001803100861864105861f0ffa09e414b841900ea04fc0d6816f0082054c29380550ac205cc2c440758766111a021c17f023d00c6001838f0bfe19041d982e3002611a40d080af031e18640bf80a1037a16542cd80910b0204ac297803102c2057c207849f0296054c1a98139015a019418a8133009201d4181808d01fe0d1c12184cc8063000c1b183b303420fb40b58393035a032c29286e301fe010c2c4401f8c8203ec3be8653002611a4005848f002a17fc31e85d10c46094c30c861f04f2058c14b8419003e1924018804100fa05640ab816102aa0374276407d8c3e022403e814702aa03dc0328055009203fc2a1822d0456040a03ec15d00fa07cc162404186c60ecc1718413012a1ed429483e102ea0292018c14104720b9200ac5ff0342002c07d863d0ba2010400183a70efa194c0188013091e11a400a84e50c8216c42de85810aa202e430c806d033205843d780868083188c2ff81a1001603ec31e85d10efa194c009848f08d200c400a864107a2010430c861f052e018432483a709ca16c42c0806d09da102419f80bb011f11fc0b0406d86c6013c1e883ed0f820e4c18080cb025e041420382ca80c3044c07c815f03ea0c8c1628149025d010614a817f0172163c19085470a9a))) (q (ReplayFast.packedGroup 4 0xb84074829500c605d400f400581ae0454001800107c600cc020881b035a04dc00384f1005a017c09181668007000401f80d70002008c1f18033015604dc001800d035a00a401a8007000a003c02a803906ea0b7400d8172801b0f8c0138023042605140b280b504e210e403480208017082c0d6803f003a00843064009808a013c01b4005806a1f52001c023028e043a000c81d01ae00040118041001a009400f8011003204dc01885ad00aa000c00282d9007a0024091815f0a960c8c00540058e4600ea001c00d0046083c0814001903a035c09b82510086008c0188001000a0b142a5832302ae05840aa821d01aa103c2068375069600d418d8333002a007a000c1110082009c00985ff01ea000402380030b7a154401784ce8007004c2ff80c30a161902000c01301ea133c00181110082009c00985ff008e00bc35285b3051a0e9c2858000808f142c30c4043802213b2002c15f000a048c10e4003813a008c089830700060e62018c147006100960068024806306ac01840278086035c2788115004e188a001c11b000501160938002808706dc00140418136000a01fc051000500f605980028077019c001403989ba000a013c027000500de2128002806b065c00140338866000a018c459000500a623a8002804b0a1c0014023864a) (q (ReplayFast.packedGroup 1 0xcd40b840018002000c004800a80070004004802701ae000408a80c10bfe18641db80a3005607f40018005002e004c23780830c62084c01c836109a2) (ReplayFast.packedGroup 0 0x22a194409b881b0a0a194c0218001005a006427640018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456502 : (runProg 6 (evenMask 217) (s2456502,get4 s2456502 0) p2456502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h96 h110 h120 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456502 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1235,Z2432,(R Z3976 u120 120)⟩,⟨(R u65 Z415 65),Z1504,(R u101 Z2732 101),(R Z4143 u120 120)⟩,⟨Z594,Z1765,(R u64 (R u60 Z3271 60) 64),Z594⟩,⟨Z883,(R Z2143 u58 58),Z3716,Z883⟩⟩,⟨⟨(R u65 Z65 65),(R Z1310 u58 58),(R u121 Z2523 121),Z4033⟩,⟨Z454,Z1544,Z2807,Z454⟩,⟨(R Z649 u69 69),Z1867,Z3338,(R Z649 u69 69)⟩,⟨(R Z940 u20 20),(R Z2222 u123 123),Z3786,(R Z940 u20 20)⟩⟩,⟨⟨(R u84 Z179 84),Z1378,(R Z2593 u122 122),(R Z4067 u96 96)⟩,⟨Z483,Z1597,(R u57 Z2927 57),Z483⟩,⟨(R u71 Z740 71),(R u101 Z1935 101),Z3500,(R u71 Z740 71)⟩,⟨Z1023,Z2251,Z3868,Z1023⟩⟩,⟨⟨(R u71 Z321 71),(R u60 Z1413 60),Z2650,Z4100⟩,⟨Z529,Z1712,(R u64 (R u60 Z3059 60) 64),Z529⟩,⟨Z802,Z2064,Z3616,Z802⟩,⟨Z1120,Z2336,(R Z3932 u120 120),Z1120⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1248 57),(R (R Z2482 u110 110) u128 128),Z4001⟩,⟨(R u65 Z427 65),Z1511,(R Z2748 u125 125),Z4148⟩,⟨(R Z598 u92 92),Z1813,(R u64 (R u60 Z3281 60) 64),(R Z598 u92 92)⟩,⟨(R u84 Z894 84),(R Z2167 u122 122),Z3722,(R u84 Z894 84)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1314 u58 58),(R Z2562 u58 58),Z4043⟩,⟨Z467,(R Z1550 u96 96),Z2850,Z467⟩,⟨Z675,(R u37 Z1885 37),Z3382,Z675⟩,⟨(R u84 Z948 84),Z2227,Z3830,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1391 u92 92) u123 123),Z2616,(R Z4071 u96 96)⟩,⟨Z487,(R u64 Z1610 64),(R u121 Z2943 121),Z487⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1973 7) 37),Z3564,(R u71 Z748 71)⟩,⟨Z1038,Z2258,Z3902,Z1038⟩⟩,⟨⟨(R u7 Z340 7),Z1472,(R u60 Z2658 60),Z4108⟩,⟨Z541,Z1732,(R u57 Z3124 57),Z541⟩,⟨(R u65 Z843 65),(R u57 Z2080 57),Z3649,(R u65 Z843 65)⟩,⟨(R u71 Z1158 71),Z2347,(R Z3945 u96 96),(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1271 121),(R (R Z2487 u110 110) u128 128),(R Z4013 u120 120)⟩,⟨Z440,Z1515,Z2771,Z4153⟩,⟨Z626,Z1819,Z3321,Z626⟩,⟨(R u84 Z903 84),Z2191,Z3756,(R u84 Z903 84)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1337 u92 92) u122 122),Z2573,(R Z4050 u96 96)⟩,⟨Z473,Z1564,(R u64 Z2867 64),Z473⟩,⟨Z690,(R u101 Z1892 101),Z3410,Z690⟩,⟨Z961,(R u60 Z2235 60),Z3858,Z961⟩⟩,⟨⟨Z189,Z1397,(R Z2641 u123 123),(R (R Z4075 u96 96) u120 120)⟩,⟨Z503,(R u37 (R u1 Z1666 1) 37),(R u60 (R u57 Z3001 57) 60),Z503⟩,⟨Z769,(R u101 (R u71 Z2000 71) 101),Z3570,Z769⟩,⟨Z1060,Z2267,(R Z3909 u96 96),Z1060⟩⟩,⟨⟨(R u71 Z365 71),(R Z1495 u125 125),Z2676,(R Z4124 u120 120)⟩,⟨Z548,Z1752,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),Z548⟩,⟨(R u65 Z851 65),(R u121 Z2102 121),Z3663,(R u65 Z851 65)⟩,⟨(R u71 Z1169 71),Z2409,(R Z3956 u120 120),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1279 121),(R u57 Z2497 57),(R Z4019 u96 96)⟩,⟨Z450,Z1534,Z2797,Z4161⟩,⟨Z632,Z1845,Z3328,Z632⟩,⟨Z910,(R Z2217 u123 123),Z3780,Z910⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1349,(R Z2588 u122 122),(R Z4061 u120 120)⟩,⟨Z479,Z1591,(R u57 Z2922 57),Z479⟩,⟨(R u7 Z719 7),Z1905,Z3437,(R u7 Z719 7)⟩,⟨(R u84 Z1019 84),(R u60 Z2240 60),Z3862,(R u84 Z1019 84)⟩⟩,⟨⟨Z287,(R u60 Z1404 60),(R Z2646 u123 123),Z4088⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),(R u57 Z3013 57),Z522⟩,⟨Z791,Z2048,Z3578,Z791⟩,⟨Z1076,(R u101 Z2317 101),Z3922,Z1076⟩⟩,⟨⟨(R u71 Z369 71),Z1500,Z2700,(R Z4136 u120 120)⟩,⟨Z573,Z1758,(R (R (R Z3260 u123 123) u125 125) u128 128),Z573⟩,⟨Z871,Z2117,Z3707,Z871⟩,⟨Z1198,Z2415,(R Z3965 u96 96),Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1239 57),Z2435,Z3978⟩,⟨(R u65 Z418 65),Z1505,(R u101 Z2736 101),Z4145⟩,⟨(R Z595 u92 92),Z1773,(R u64 Z3272 64),(R Z595 u92 92)⟩,⟨Z884,Z2145,Z3718,Z884⟩⟩,⟨⟨(R u65 Z68 65),(R Z1311 u58 58),(R u121 Z2525 121),(R Z4035 u96 96)⟩,⟨Z456,Z1545,Z2819,Z456⟩,⟨(R Z651 u69 69),Z1868,Z3339,(R Z651 u69 69)⟩,⟨(R u84 Z944 84),Z2223,Z3789,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z181 84),Z1379,Z2594,(R Z4068 u96 96)⟩,⟨Z484,Z1598,(R u57 Z2928 57),Z484⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),Z3505,(R u71 Z742 71)⟩,⟨Z1027,Z2253,Z3875,Z1027⟩⟩,⟨⟨(R u71 Z330 71),Z1447,(R u60 Z2652 60),Z4102⟩,⟨Z531,Z1726,(R u64 (R u60 Z3069 60) 64),Z531⟩,⟨(R Z805 u96 96),(R u57 Z2067 57),Z3619,(R Z805 u96 96)⟩,⟨Z1128,Z2340,Z3936,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1265 121),(R Z2483 u110 110),(R Z4002 u96 96)⟩,⟨(R u65 Z428 65),Z1512,Z2753,(R Z4149 u120 120)⟩,⟨Z605,Z1814,(R u64 (R u60 Z3282 60) 64),Z605⟩,⟨Z895,(R (R Z2168 u110 110) u122 122),Z3724,Z895⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1320,(R Z2563 u58 58),Z4045⟩,⟨Z469,(R Z1552 u96 96),(R Z2855 u120 120),Z469⟩,⟨Z678,(R u37 (R Z1888 u5 5) 37),Z3384,Z678⟩,⟨(R u84 Z950 84),(R u60 Z2231 60),Z3833,(R u84 Z950 84)⟩⟩,⟨⟨Z185,(R (R Z1392 u92 92) u123 123),Z2618,(R Z4072 u96 96)⟩,⟨Z493,(R u64 Z1613 64),(R u121 Z2944 121),Z493⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1988 71) 101),Z3566,(R u71 Z751 71)⟩,⟨Z1051,Z2260,Z3904,Z1051⟩⟩,⟨⟨Z360,Z1474,Z2659,(R Z4110 u120 120)⟩,⟨Z544,Z1737,Z3158,Z544⟩,⟨(R u65 Z845 65),(R u121 Z2093 121),Z3653,(R u65 Z845 65)⟩,⟨(R u71 Z1163 71),Z2353,Z3948,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1274 121),Z2488,Z4015⟩,⟨Z443,Z1516,Z2784,(R Z4154 u120 120)⟩,⟨Z628,Z1822,Z3322,Z628⟩,⟨(R u84 Z904 84),Z2193,Z3763,(R u84 Z904 84)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1338 u92 92) u122 122),Z2577,Z4052⟩,⟨Z476,Z1565,(R u57 Z2919 57),Z476⟩,⟨(R Z700 u110 110),(R u101 Z1898 101),Z3425,(R Z700 u110 110)⟩,⟨(R u84 Z1000 84),(R u60 Z2237 60),Z3859,(R u84 Z1000 84)⟩⟩,⟨⟨Z261,(R u60 Z1398 60),(R Z2642 u123 123),(R Z4077 u96 96)⟩,⟨Z509,(R u37 (R u1 Z1672 1) 37),(R u60 (R u57 Z3002 57) 60),Z509⟩,⟨Z770,Z2011,Z3572,Z770⟩,⟨(R Z1070 u69 69),Z2276,(R Z3910 u96 96),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1496 u125 125),(R u84 Z2677 84),(R Z4125 u120 120)⟩,⟨Z569,Z1753,(R (R (R Z3210 u110 110) u122 122) u128 128),Z569⟩,⟨Z859,(R u121 Z2106 121),Z3665,Z859⟩,⟨(R u71 Z1172 71),Z2411,Z3961,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z61,(R u121 Z1280 121),(R u57 Z2499 57),Z4021⟩,⟨Z451,Z1535,Z2799,(R Z4163 u120 120)⟩,⟨Z635,Z1855,Z3331,Z635⟩,⟨Z915,(R Z2219 u123 123),Z3782,Z915⟩⟩,⟨⟨Z141,Z1363,(R Z2589 u122 122),Z4063⟩,⟨Z480,Z1592,(R u57 Z2924 57),Z480⟩,⟨(R u71 Z733 71),(R u37 Z1910 37),Z3439,(R u71 Z733 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u60 Z2242 60),Z3863,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R Z296 u69 69),Z1406,Z2647,Z4090⟩,⟨Z523,(R u101 (R u65 Z1698 65) 101),(R u57 Z3014 57),Z523⟩,⟨Z795,Z2052,Z3579,Z795⟩,⟨Z1089,(R u101 Z2320 101),Z3924,Z1089⟩⟩,⟨⟨(R u71 Z370 71),Z1501,(R u37 Z2719 37),Z4139⟩,⟨Z574,Z1760,(R (R Z3261 u125 125) u128 128),Z574⟩,⟨Z873,(R Z2138 u58 58),Z3708,Z873⟩,⟨(R u84 Z1209 84),Z2418,Z3967,(R u84 Z1209 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),Z2466,Z3979⟩,⟨(R u65 Z422 65),Z1506,(R u101 Z2738 101),Z4146⟩,⟨(R Z596 u92 92),Z1788,(R u64 (R u60 Z3275 60) 64),(R Z596 u92 92)⟩,⟨(R u84 Z891 84),(R (R Z2164 u110 110) u122 122),Z3719,(R u84 Z891 84)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1312 u58 58),(R u121 Z2529 121),Z4037⟩,⟨Z458,Z1546,Z2843,Z458⟩,⟨Z652,Z1869,Z3351,Z652⟩,⟨(R u84 Z945 84),Z2225,Z3792,(R u84 Z945 84)⟩⟩,⟨⟨Z182,(R (R Z1389 u92 92) u123 123),Z2604,(R Z4069 u96 96)⟩,⟨Z485,(R Z1600 u96 96),(R (R u57 Z2929 57) u58 58),Z485⟩,⟨(R u71 Z745 71),(R u101 Z1938 101),Z3534,(R u71 Z745 71)⟩,⟨Z1028,Z2254,Z3881,Z1028⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1469,Z2653,Z4105⟩,⟨Z535,Z1728,(R u60 (R Z3076 u58 58) 60),Z535⟩,⟨Z811,(R u57 Z2070 57),Z3620,Z811⟩,⟨Z1129,Z2342,Z3938,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1268 121),(R (R Z2484 u110 110) u128 128),Z4004⟩,⟨(R u65 Z431 65),Z1513,Z2757,Z4151⟩,⟨Z609,Z1817,(R u64 (R u60 Z3283 60) 64),Z609⟩,⟨(R u84 Z901 84),(R (R Z2169 u110 110) u122 122),Z3746,(R u84 Z901 84)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1331,(R Z2565 u58 58),(R Z4046 u120 120)⟩,⟨Z470,Z1553,(R Z2856 u120 120),Z470⟩,⟨Z681,(R u101 Z1890 101),Z3385,Z681⟩,⟨(R u84 Z952 84),Z2232,Z3835,(R u84 Z952 84)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1393 u123 123),Z2621,(R Z4073 u96 96)⟩,⟨Z499,(R u64 Z1616 64),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z499⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),Z3568,Z758⟩,⟨Z1054,Z2262,Z3906,Z1054⟩⟩,⟨⟨(R u71 Z361 71),Z1475,(R u60 Z2661 60),Z4113⟩,⟨Z545,Z1749,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),Z545⟩,⟨(R u65 Z847 65),(R u121 Z2096 121),Z3656,(R u65 Z847 65)⟩,⟨(R u71 Z1165 71),Z2382,Z3953,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1276 121),(R u57 Z2490 57),Z4017⟩,⟨Z444,Z1517,Z2788,Z4157⟩,⟨Z629,Z1839,Z3324,Z629⟩,⟨(R u84 Z905 84),Z2194,Z3775,(R u84 Z905 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1340 u92 92) u122 122),Z2579,Z4057⟩,⟨Z477,Z1566,(R u57 Z2920 57),Z477⟩,⟨(R Z704 u110 110),(R u101 Z1901 101),Z3432,(R Z704 u110 110)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2238,Z3860,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z264,Z1400,(R Z2644 u123 123),(R Z4078 u96 96)⟩,⟨Z512,(R u37 (R u1 Z1677 1) 37),(R u60 (R u57 Z3003 57) 60),Z512⟩,⟨Z785,Z2023,Z3574,Z785⟩,⟨(R Z1072 u69 69),(R u37 Z2278 37),Z3914,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1498 u125 125),(R u84 Z2683 84),Z4131⟩,⟨Z570,Z1754,(R (R (R Z3258 u123 123) u125 125) u128 128),Z570⟩,⟨Z864,(R u121 Z2109 121),Z3666,Z864⟩,⟨(R u71 Z1175 71),Z2412,Z3962,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1282,(R u121 Z2516 121),(R Z4030 u120 120)⟩,⟨Z452,Z1536,(R Z2802 u120 120),(R Z4164 u120 120)⟩,⟨(R Z646 u69 69),Z1865,Z3333,(R Z646 u69 69)⟩,⟨Z917,(R Z2220 u123 123),Z3783,Z917⟩⟩,⟨⟨Z156,Z1364,(R Z2591 u122 122),(R Z4065 u96 96)⟩,⟨Z481,Z1594,(R u57 Z2925 57),Z481⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),Z3445,(R u71 Z736 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u60 Z2243 60),Z3864,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u60 Z1407 60),Z2648,(R Z4095 u120 120)⟩,⟨Z525,(R u101 (R u65 Z1703 65) 101),(R u57 Z3015 57),Z525⟩,⟨Z797,Z2055,Z3589,Z797⟩,⟨Z1101,(R (R Z2325 u110 110) u125 125),Z3926,Z1101⟩⟩,⟨⟨(R u1 Z398 1),Z1502,Z2722,Z4140⟩,⟨Z576,Z1761,(R u64 (R u60 Z3269 60) 64),Z576⟩,⟨Z881,(R Z2140 u58 58),Z3712,Z881⟩,⟨(R u84 Z1220 84),Z2420,Z3972,(R u84 Z1220 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1245 57),Z2470,Z3999⟩,⟨(R u65 Z424 65),Z1507,(R u101 Z2742 101),Z4147⟩,⟨(R Z597 u92 92),Z1799,(R u64 (R u60 Z3277 60) 64),(R Z597 u92 92)⟩,⟨(R u84 Z892 84),(R (R Z2166 u110 110) u122 122),Z3721,(R u84 Z892 84)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1313 u58 58),Z2537,Z4042⟩,⟨Z459,(R Z1547 u96 96),Z2847,Z459⟩,⟨Z670,Z1870,Z3375,Z670⟩,⟨(R u84 Z947 84),(R u60 Z2226 60),Z3805,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1390 u92 92) u123 123),Z2615,(R Z4070 u96 96)⟩,⟨Z486,(R Z1603 u96 96),(R u121 Z2942 121),Z486⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1971 7) 37),Z3563,(R u71 Z746 71)⟩,⟨Z1032,Z2256,Z3898,Z1032⟩⟩,⟨⟨Z334,Z1470,(R u60 Z2655 60),Z4107⟩,⟨Z540,Z1729,(R u57 Z3123 57),Z540⟩,⟨(R u65 Z840 65),(R u57 Z2076 57),Z3641,(R u65 Z840 65)⟩,⟨(R u7 Z1146 7),Z2346,Z3943,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1270 121),(R (R Z2485 u110 110) u128 128),Z4010⟩,⟨Z436,Z1514,Z2766,Z4152⟩,⟨(R Z621 u5 5),Z1818,Z3319,(R Z621 u5 5)⟩,⟨(R u84 Z902 84),Z2170,Z3752,(R u84 Z902 84)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1336 u92 92) u122 122),(R Z2567 u58 58),Z4048⟩,⟨Z472,Z1554,Z2862,Z472⟩,⟨Z684,(R u101 Z1891 101),Z3394,Z684⟩,⟨Z958,(R u60 Z2233 60),Z3854,Z958⟩⟩,⟨⟨(R u84 Z187 84),Z1395,Z2632,(R Z4074 u96 96)⟩,⟨Z500,Z1627,(R u60 (R u57 Z3000 57) 60),Z500⟩,⟨Z759,(R u101 (R u71 Z1999 71) 101),Z3569,Z759⟩,⟨Z1058,Z2264,Z3908,Z1058⟩⟩,⟨⟨(R u71 Z364 71),Z1476,(R u60 Z2664 60),Z4115⟩,⟨Z546,Z1750,(R (R (R Z3206 u122 122) u125 125) u128 128),Z546⟩,⟨(R u65 Z849 65),(R u121 Z2100 121),Z3658,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),Z2406,Z3955,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1277 121),(R u57 Z2493 57),Z4018⟩,⟨Z447,Z1533,Z2796,(R Z4158 u120 120)⟩,⟨Z631,Z1842,Z3327,Z631⟩,⟨(R u84 Z906 84),Z2195,Z3776,(R u84 Z906 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1341,Z2586,Z4058⟩,⟨Z478,Z1590,(R u57 Z2921 57),Z478⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),Z3433,(R u7 Z716 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u60 Z2239 60),Z3861,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R Z270 u5 5),(R u60 Z1401 60),(R Z2645 u123 123),Z4086⟩,⟨Z519,(R u37 (R u1 Z1678 1) 37),(R u57 Z3012 57),Z519⟩,⟨Z788,Z2028,Z3577,Z788⟩,⟨(R Z1073 u69 69),(R u37 Z2285 37),Z3920,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1499 u125 125),(R u84 Z2689 84),Z4133⟩,⟨Z572,Z1755,(R (R (R Z3259 u123 123) u125 125) u128 128),Z572⟩,⟨Z869,Z2112,Z3670,Z869⟩,⟨Z1184,Z2414,Z3964,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,(R u121 Z2519 121),Z4032⟩,⟨Z453,Z1543,Z2806,Z4167⟩,⟨(R Z647 u69 69),Z1866,Z3337,(R Z647 u69 69)⟩,⟨(R Z938 u20 20),(R Z2221 u123 123),Z3784,(R Z938 u20 20)⟩⟩,⟨⟨(R Z164 u20 20),Z1365,(R Z2592 u122 122),(R Z4066 u96 96)⟩,⟨Z482,Z1595,(R u57 Z2926 57),Z482⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),Z3458,(R u71 Z739 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2250,Z3866,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u60 Z1410 60),(R u60 Z2649 60),(R Z4096 u120 120)⟩,⟨Z526,(R u101 (R u65 Z1704 65) 101),(R u64 (R u60 Z3057 60) 64),Z526⟩,⟨Z799,(R Z2060 u120 120),Z3596,Z799⟩,⟨Z1117,Z2335,(R Z3931 u120 120),Z1117⟩⟩,⟨⟨Z410,Z1503,(R u101 Z2729 101),Z4142⟩,⟨(R Z593 u92 92),Z1763,(R u64 (R u60 Z3270 60) 64),(R Z593 u92 92)⟩,⟨Z882,(R Z2141 u58 58),Z3713,Z882⟩,⟨(R (R Z1232 u96 96) u120 120),Z2424,Z3973,(R (R Z1232 u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456502 ok2456502)
