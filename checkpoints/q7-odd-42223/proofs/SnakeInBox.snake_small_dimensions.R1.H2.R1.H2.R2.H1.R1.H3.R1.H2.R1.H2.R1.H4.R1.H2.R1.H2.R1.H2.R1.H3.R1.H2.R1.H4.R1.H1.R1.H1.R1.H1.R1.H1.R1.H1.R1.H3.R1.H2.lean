import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 1925325) (lf 8121147479) (lf 126457259802696)) (node (lf 1261025489527685140) (lf 119311441748167) (lf 3162371) (lf 1261025489527685140)) (node (lf 1333091880732491784) (lf 140202833862875) (lf 3178833) (lf 1333091880732491784)) (node (lf 69823216705583) (lf 7315742763) (lf 16107044871) (lf 69823216705583))) (node (node (lf 13423018121) (lf 13758931085) (lf 2056315) (lf 139652204838996)) (node (lf 4228128799) (lf 123709622493385) (lf 3244303) (lf 4228128799)) (node (lf 35737416622121) (lf 9445746397715736690848) (lf 3277151) (lf 35737416622121)) (node (lf 581699) (lf 139104396091627) (lf 1277992) (lf 581699))) (node (node (lf 10805715081) (lf 101553310987325458780586000) (lf 14093884496544902529118) (lf 139653278580836)) (node (lf 123705863938201) (lf 16846135515) (lf 3424553) (lf 123705863938201)) (node (lf 12819308711) (lf 1603340847750348836) (lf 3506535) (lf 12819308711)) (node (lf 1630279) (lf 140203907735787) (lf 12482723880) (lf 1630279))) (node (node (lf 14295441557) (lf 46734814781461) (lf 141304359002353) (lf 14295441557)) (node (lf 55528088969221) (lf 123709890863261) (lf 3178821) (lf 55528088969221)) (node (lf 34638576050203) (lf 1044962122311188646) (lf 3473785) (lf 34638576050203)) (node (lf 119310502125705) (lf 9445818464106941382832) (lf 125357211287616) (lf 119310502125705)))) (node (node (node (lf 4630814725) (lf 128657491869900) (lf 2039929) (lf 14362001487)) (node (lf 119307817394327) (lf 972895731106496662) (lf 3252619) (lf 119307817394327)) (node (lf 10994736881380318601250) (lf 9371954918371161129118) (lf 3473749) (lf 10994736881380318601250)) (node (lf 17114325151) (lf 16846266603) (lf 102264782405656) (lf 17114325151))) (node (node (lf 647185) (lf 778319) (lf 8255135803) (lf 131955757547606)) (node (lf 12819112095) (lf 136903762026649) (lf 3178773) (lf 12819112095)) (node (lf 7583834161) (lf 7181475939) (lf 3440993) (lf 7583834161)) (node (lf 55530505183301) (lf 139104396091597) (lf 13423050824) (lf 55530505183301))) (node (node (lf 1269911) (lf 132506252353681) (lf 14093884494345342271550) (lf 139653412798566)) (node (lf 8265006124671624773776) (lf 1810525) (lf 3195179) (lf 8265006124671624773776)) (node (lf 12752191638) (lf 128108474179749) (lf 3342703) (lf 12752191638)) (node (lf 127008023060679) (lf 8855513644349823500462) (lf 15033172008) (lf 127008023060679))) (node (node (lf 1252047977422446598) (lf 1531270608053633044) (lf 141304358969569) (lf 1252047977422446598)) (node (lf 25841275035683) (lf 139103053717661) (lf 3227975) (lf 25841275035683)) (node (lf 1532061) (lf 136904835916005) (lf 3219847) (lf 1532061)) (node (lf 7969930299079227113608) (lf 974931) (lf 16913006656) (lf 7969930299079227113608)))) (node (node (node (lf 581639) (lf 7315529805) (lf 25233924214) (lf 17047347326)) (node (lf 7969822190145161576584) (lf 136903762043093) (lf 3482023) (lf 7969822190145161576584)) (node (lf 1351139265060569100) (lf 1585320401457348640) (lf 3408215) (lf 1351139265060569100)) (node (lf 1441187619047604256) (lf 62129722712165) (lf 10201194520) (lf 1441187619047604256))) (node (node (lf 1302673) (lf 1827023) (lf 17114816747) (lf 125359358771296)) (node (lf 14966841503) (lf 136903761928345) (lf 3473689) (lf 14966841503)) (node (lf 62126769446929) (lf 15772459235) (lf 3391845) (lf 62126769446929)) (node (lf 97926681079912863791333380) (lf 62129856929895) (lf 14362574934) (lf 97926681079912863791333380))) (node (node (lf 46730922074117) (lf 6107619411) (lf 141304358756543) (lf 139654620758136)) (node (lf 2886000675) (lf 123709890978005) (lf 3350935) (lf 2886000675)) (node (lf 1515673) (lf 1892455) (lf 3457393) (lf 1515673)) (node (lf 1646665) (lf 1657386792661942320) (lf 17046683688) (lf 1646665))) (node (node (lf 1302679) (lf 990910679573217428) (lf 141304224751857) (lf 1302679)) (node (lf 15503581351) (lf 69825498701915) (lf 3457353) (lf 15503581351)) (node (lf 2072733) (lf 136904835915977) (lf 3441023) (lf 2072733)) (node (lf 745549) (lf 811091) (lf 16107044931) (lf 745549)))) (node (node (node (lf 40134926016521) (lf 14027432133) (lf 140754200363192) (lf 126458065109076)) (node (lf 14698127515) (lf 123709622509721) (lf 3195149) (lf 14698127515)) (node (lf 12819226791) (lf 123710025179297) (lf 3539287) (lf 12819226791)) (node (lf 1441187619047604256) (lf 7584194637) (lf 131951596797976) (lf 1441187619047604256))) (node (node (lf 1140957193) (lf 62128917192777) (lf 17249050861) (lf 139653010145376)) (node (lf 53330676293657) (lf 6376104027) (lf 3227943) (lf 53330676293657)) (node (lf 3959840803) (lf 59930162274341) (lf 3539301) (lf 3959840803)) (node (lf 125908377215173) (lf 69826572574767) (lf 16107405424) (lf 125908377215173))) (node (node (lf 1286293) (lf 14698602707) (lf 1153061709118423230) (lf 1286293)) (node (lf 55528088969251) (lf 121510733455517) (lf 3473729) (lf 55528088969251)) (node (lf 16711688377) (lf 13208400242012120989734) (lf 3375481) (lf 16711688377)) (node (lf 1477224663142154248) (lf 9445818464107210014928) (lf 109964048269376) (lf 1477224663142154248))) (node (node (lf 18143619768341) (lf 1761367) (lf 141303956250849) (lf 18143619768341)) (node (lf 10920688686960707141640) (lf 69825364451415) (lf 3195211) (lf 10920688686960707141640)) (node (lf 35738356244511) (lf 136905372803273) (lf 10200743943) (lf 35738356244511)) (node (lf 876635) (lf 1859795) (lf 116561655005256) (lf 876635))))) (node (node (node (node (lf 872488965) (lf 1794255) (lf 8523800679) (lf 131954818023496)) (node (lf 1261021641035644936) (lf 122610110881943) (lf 3187075) (lf 1261021641035644936)) (node (lf 3959808043) (lf 140202833862871) (lf 3244369) (lf 3959808043)) (node (lf 17114341567) (lf 7449960491) (lf 2064391) (lf 17114341567))) (node (node (lf 1155085) (lf 15906611405) (lf 8523833451) (lf 123159664394326)) (node (lf 4228112407) (lf 136904298930389) (lf 3260687) (lf 4228112407)) (node (lf 4362477609) (lf 9445746396616225063072) (lf 3318163) (lf 4362477609)) (node (lf 680003) (lf 139104127639781) (lf 12483526714) (lf 680003))) (node (node (lf 11879456905) (lf 101553901350691461298487312) (lf 14093884496544902529086) (lf 131956831289446)) (node (lf 123705863938193) (lf 14698569883) (lf 3457321) (lf 123705863938193)) (node (lf 12819308695) (lf 130307497681093) (lf 3195245) (lf 12819308695)) (node (lf 56630687899719) (lf 140203907735783) (lf 12885426216) (lf 56630687899719))) (node (node (lf 14295474325) (lf 51132995510293) (lf 141304359002337) (lf 14295474325)) (node (lf 6778298373) (lf 139103322218653) (lf 3195205) (lf 6778298373)) (node (lf 11585104751532957909034) (lf 1071984270166769830) (lf 3506553) (lf 11585104751532957909034)) (node (lf 128106595147913) (lf 9445818463007429755056) (lf 126456722931776) (lf 128106595147913)))) (node (node (node (lf 73735) (lf 1679437) (lf 25233924214) (lf 16644694136)) (node (lf 6789122479188201341064) (lf 999917878962077846) (lf 3285391) (lf 6789122479188201341064)) (node (lf 1351106279309082636) (lf 1843297) (lf 3490133) (lf 1351106279309082636)) (node (lf 9371810785588751483038) (lf 16040943843) (lf 105563317338136) (lf 9371810785588751483038))) (node (node (lf 647199) (lf 909391) (lf 17114833147) (lf 136353804124246)) (node (lf 12819095707) (lf 136904298930377) (lf 3277079) (lf 12819095707)) (node (lf 35737416572945) (lf 6778806307) (lf 3490145) (lf 35737416572945)) (node (lf 55531042054213) (lf 139104127590605) (lf 1278031) (lf 55531042054213))) (node (node (lf 1728663) (lf 1728595) (lf 141304358985967) (lf 16913399920)) (node (lf 8265006124671490523280) (lf 53332555817045) (lf 3391789) (lf 8265006124671490523280)) (node (lf 12349390998) (lf 1062977070778040516) (lf 3375473) (lf 12349390998)) (node (lf 117661570236615) (lf 9372026984762365821102) (lf 15435874344) (lf 117661570236615))) (node (node (lf 1253527) (lf 1531274456545656852) (lf 141304358969537) (lf 1253527)) (node (lf 56627600613411) (lf 8265136760400524181660) (lf 3375433) (lf 56627600613411)) (node (lf 2072763) (lf 128108608659657) (lf 3416479) (lf 2072763)) (node (lf 8560262142083443769480) (lf 974899) (lf 139650862661696) (lf 8560262142083443769480)))) (node (node (node (lf 1122313) (lf 6241755205) (lf 3080313) (lf 117661971955796)) (node (lf 50031738740763) (lf 119311441764505) (lf 3514795) (lf 50031738740763)) (node (lf 7449485359) (lf 1585320401457250336) (lf 3424599) (lf 7449485359)) (node (lf 175926223028272) (lf 7584194667) (lf 117657945423896) (lf 175926223028272))) (node (node (lf 1433745) (lf 1958095) (lf 17114816731) (lf 126458870415456)) (node (lf 1318945) (lf 8265118743802991411352) (lf 3490073) (lf 1318945)) (node (lf 132504104607919) (lf 15772475619) (lf 3424613) (lf 132504104607919)) (node (lf 97926681115943859833552900) (lf 69826572574827) (lf 15033663584) (lf 97926681115943859833552900))) (node (node (lf 151738241949700) (lf 14430150867) (lf 140204578824415) (lf 17047715966)) (node (lf 6644129827) (lf 139103322218715) (lf 3375425) (lf 6644129827)) (node (lf 2039993) (lf 13208400242012121219142) (lf 3482023) (lf 2039993)) (node (lf 44535120437257) (lf 1657386792527724592) (lf 105565599039546) (lf 44535120437257))) (node (node (lf 1761431) (lf 972894631594852500) (lf 141304224751841) (lf 1761431)) (node (lf 15436464295) (lf 69825498701911) (lf 3490121) (lf 15436464295)) (node (lf 138551351525532) (lf 136905372803301) (lf 3473791) (lf 138551351525532)) (node (lf 876621) (lf 679987) (lf 2064451) (lf 876621)))) (node (node (node (lf 40134926082057) (lf 15906513101) (lf 140754200232120) (lf 131955623329876)) (node (lf 10805813403) (lf 136903762043081) (lf 3244301) (lf 10805813403)) (node (lf 16040452263) (lf 9445746397716005191888) (lf 3539291) (lf 16040452263)) (node (lf 175926222913568) (lf 7315693645) (lf 136349643374616) (lf 175926222913568))) (node (node (lf 3288473609) (lf 53331750363153) (lf 17249050845) (lf 126459138850916)) (node (lf 123705863954589) (lf 6376087579) (lf 3326247) (lf 123705863954589)) (node (lf 1515685) (lf 1603340847750594628) (lf 3359079) (lf 1515685)) (node (lf 125908377247941) (lf 110620845065368920025317422) (lf 16644276344) (lf 125908377247941))) (node (node (lf 1745045) (lf 1761491) (lf 1153061708313116862) (lf 1745045)) (node (lf 6778298403) (lf 139103322218709) (lf 3506497) (lf 6778298403)) (node (lf 16711622809) (lf 131407277777063) (lf 3408249) (lf 16711622809)) (node (lf 1477224663142137864) (lf 9445818464107210014896) (lf 13893107776) (lf 1477224663142137864))) (node (node (lf 13745439023113) (lf 12618104422856248672326) (lf 141303956250817) (lf 13745439023113)) (node (lf 1333091880732508196) (lf 69825364418591) (lf 3244363) (lf 1333091880732508196)) (node (lf 69823350956091) (lf 1080992019110461640) (lf 1277959) (lf 69823350956091)) (node (lf 12175328519692063703106) (lf 16779067602) (lf 117661166649416) (lf 12175328519692063703106))))) (node (node (node (node (lf 4630585349) (lf 1925327) (lf 8523800663) (lf 16913072200)) (node (lf 1261025489527685128) (lf 119311441649815) (lf 3195139) (lf 1261025489527685128)) (node (lf 3959775267) (lf 140202833862815) (lf 3342673) (lf 3959775267)) (node (lf 17114325179) (lf 16040960235) (lf 10470227992) (lf 17114325179))) (node (node (lf 1207006482650996740) (lf 663631) (lf 8523833435) (lf 125358687682646)) (node (lf 6375858207) (lf 123709622493337) (lf 3293455) (lf 6375858207)) (node (lf 3288670225) (lf 1859683) (lf 3342687) (lf 3288670225)) (node (lf 1613893) (lf 139104396091621) (lf 12886179904) (lf 1613893))) (node (node (lf 7674638256168252833928) (lf 132506252353741) (lf 14093884496544902398014) (lf 136354877866086)) (node (lf 123708011454609) (lf 16846119067) (lf 3506473) (lf 123708011454609)) (node (lf 12416508055) (lf 125909316706469) (lf 3285391) (lf 12416508055)) (node (lf 98530627489893313900199942) (lf 140203907735727) (lf 14227767336) (lf 98530627489893313900199942))) (node (node (lf 1237015) (lf 1531274456545771588) (lf 141304359002305) (lf 1237015)) (node (lf 1867941) (lf 139103053717709) (lf 3227973) (lf 1867941)) (node (lf 11585104751532957909018) (lf 1071983720075411622) (lf 3539321) (lf 11585104751532957909018)) (node (lf 119310502109321) (lf 1007735) (lf 131954281152576) (lf 119310502109321)))) (node (node (node (lf 188423) (lf 5436448837) (lf 25233924214) (lf 2064463)) (node (lf 7969822190145161576596) (lf 123709622509781) (lf 3326211) (lf 7969822190145161576596)) (node (lf 1351139265060618276) (lf 53332690051153) (lf 3539285) (lf 1351139265060618276)) (node (lf 1581121) (lf 16846282987) (lf 10201096216) (lf 1581121))) (node (node (lf 647215) (lf 1712335) (lf 16980599019) (lf 16913186902)) (node (lf 12819095703) (lf 123709622395033) (lf 3408153) (lf 12819095703)) (node (lf 62126769446953) (lf 7181492323) (lf 3514795) (lf 62126769446953)) (node (lf 55531042021381) (lf 1135039063399416012) (lf 1695900) (lf 55531042021381))) (node (node (lf 115459056910484) (lf 5839167571) (lf 141304358985919) (lf 139654083887216)) (node (lf 2617548835) (lf 53332555767885) (lf 3522861) (lf 2617548835)) (node (lf 12752044182) (lf 1062977070778040484) (lf 3408241) (lf 12752044182)) (node (lf 126457663258823) (lf 1974385) (lf 16107044904) (lf 126457663258823))) (node (node (lf 10671562903) (lf 121510599237829) (lf 141304358904033) (lf 10671562903)) (node (lf 56628003282983) (lf 1826911) (lf 3408201) (lf 56628003282983)) (node (lf 1581213) (lf 136905372803303) (lf 3359103) (lf 1581213)) (node (lf 8560262142083443753096) (lf 1007715) (lf 13422362691) (lf 8560262142083443753096)))) (node (node (node (lf 22541666164741) (lf 5167947789) (lf 141303956185305) (lf 123159530176596)) (node (lf 155037179559963) (lf 123709622509769) (lf 3547567) (lf 155037179559963)) (node (lf 7449468967) (lf 1585320401323032608) (lf 3473751) (lf 7449468967)) (node (lf 175926223028256) (lf 7315742821) (lf 125354526933016) (lf 175926223028256))) (node (node (lf 1433759) (lf 1712209) (lf 17114816699) (lf 131956428636256)) (node (lf 35736342749209) (lf 9150562459341049888920) (lf 3522841) (lf 35736342749209)) (node (lf 132504104607889) (lf 128658297356515) (lf 3457381) (lf 132504104607889)) (node (lf 117111747322053) (lf 69826572574823) (lf 15302099044) (lf 117111747322053))) (node (node (lf 1253525) (lf 14698586323) (lf 1153061709118554334) (lf 1253525)) (node (lf 1351717) (lf 123709890977949) (lf 3408193) (lf 1351717)) (node (lf 16711688377) (lf 13208400242012121219110) (lf 3391859) (lf 16711688377)) (node (lf 1477224663142154308) (lf 132507192074417) (lf 126456320278586) (lf 1477224663142154308))) (node (node (lf 14429708439) (lf 990909030104334484) (lf 141304224751809) (lf 14429708439)) (node (lf 26940786663461) (lf 53332690001951) (lf 3539273) (lf 26940786663461)) (node (lf 1564735) (lf 132506789388489) (lf 3506559) (lf 1564735)) (node (lf 745551) (lf 13651140118577370775602) (lf 13422420040) (lf 745551)))) (node (node (node (lf 10201727113) (lf 14832738501) (lf 136904768684216) (lf 136353669906516)) (node (lf 14832345243) (lf 119311441666201) (lf 3162383) (lf 14832345243)) (node (lf 16040583343) (lf 9445746397716005191840) (lf 3178845) (lf 16040583343)) (node (lf 9445602264933327044768) (lf 13429734148749317144652) (lf 16912678936) (lf 9445602264933327044768))) (node (node (lf 5435957257) (lf 62127843385361) (lf 1153060609606910172) (lf 131956697071716)) (node (lf 123708011454623) (lf 104576584825608357357961242) (lf 3375401) (lf 123708011454623)) (node (lf 1515669) (lf 1603340847750594596) (lf 3424615) (lf 1515669)) (node (lf 116561924391109) (lf 110621361574202983892762670) (lf 2064540) (lf 116561924391109))) (node (node (lf 10537345173) (lf 1794259) (lf 1148555359906676926) (lf 10537345173)) (node (lf 2751766533) (lf 123709890928797) (lf 3522881) (lf 2751766533)) (node (lf 136902151184537) (lf 1071984270166999238) (lf 3424633) (lf 136902151184537)) (node (lf 119310502125765) (lf 8892402629997261095088) (lf 116561118134336) (lf 119310502125765))) (node (node (lf 18143619768329) (lf 12618104422856248672278) (lf 141303419248833) (lf 18143619768329)) (node (lf 1333088032240467976) (lf 105784551419033653416149022) (lf 3260747) (lf 1333088032240467976)) (node (lf 69823350956079) (lf 1117020816129425608) (lf 13422362631) (lf 69823350956079)) (node (lf 1695949) (lf 8523817079) (lf 123158724870216) (lf 1695949))))) (node (node (node (node (lf 4630618117) (lf 1925339) (lf 7986798679) (lf 139651399532616)) (node (lf 1261025489527668744) (lf 999917878962176198) (lf 3227907) (lf 1261025489527668744)) (node (lf 7181131819) (lf 8265145767599913156766) (lf 3391829) (lf 7181131819)) (node (lf 17114325167) (lf 15906726115) (lf 10200875032) (lf 17114325167))) (node (node (lf 112710479126669) (lf 647239) (lf 8523833403) (lf 126458199326806)) (node (lf 10805829783) (lf 136903762026697) (lf 3326223) (lf 10805829783)) (node (lf 7583703081) (lf 6913040483) (lf 3375457) (lf 7583703081)) (node (lf 46734412161093) (lf 132507057823949) (lf 1278019) (lf 46734412161093))) (node (node (lf 1237141) (lf 132506252353737) (lf 14093884496544365527102) (lf 16913317990)) (node (lf 8265006124671624773784) (lf 9224371956933029675162) (lf 3522857) (lf 8265006124671624773784)) (node (lf 12752191654) (lf 130307766132901) (lf 3309935) (lf 12752191654)) (node (lf 98531217785703672605851654) (lf 140203773485287) (lf 14362001448) (lf 98531217785703672605851654))) (node (node (lf 47830836387863) (lf 1531274456545771540) (lf 141304358969585) (lf 47830836387863)) (node (lf 1368103) (lf 121510330736797) (lf 3211591) (lf 1368103)) (node (lf 11585104749883086422042) (lf 132506789404901) (lf 3187075) (lf 11585104749883086422042)) (node (lf 128107668906121) (lf 974947) (lf 136352327729216) (lf 128107668906121)))) (node (node (node (lf 319495) (lf 6241787981) (lf 25233924214) (lf 2064591)) (node (lf 7969822186296669536392) (lf 119311441764553) (lf 3350935) (lf 7969822186296669536392)) (node (lf 1351139265060618252) (lf 1585320401457348688) (lf 3359063) (lf 1351139265060618252)) (node (lf 35738356162593) (lf 1941613) (lf 109961363914776) (lf 35738356162593))) (node (node (lf 9961593105864873607174) (lf 1695943) (lf 16980599003) (lf 139652339056726)) (node (lf 14966579351) (lf 136904298930329) (lf 3424537) (lf 14966579351)) (node (lf 62125695639569) (lf 15504023779) (lf 3375461) (lf 62125695639569)) (node (lf 97926090784102505085681668) (lf 1957999) (lf 14228357204) (lf 97926090784102505085681668))) (node (node (lf 1220629) (lf 6107603027) (lf 141304358887615) (lf 16913465464)) (node (lf 2885984291) (lf 1567305453124927564) (lf 3359035) (lf 2885984291)) (node (lf 1581241) (lf 1044961022799544484) (lf 3441009) (lf 1581241)) (node (lf 126458200178887) (lf 1657386792662171696) (lf 2064424) (lf 126458200178887))) (node (node (lf 14429659287) (lf 990910679573217476) (lf 141304358904001) (lf 14429659287)) (node (lf 10847144907794593103878) (lf 53332690034775) (lf 3424585) (lf 10847144907794593103878)) (node (lf 2072769) (lf 132506789404873) (lf 3383707) (lf 2072769)) (node (lf 647245) (lf 1007699) (lf 14227767363) (lf 647245)))) (node (node (node (lf 22541666230281) (lf 7315496973) (lf 140754200363224) (lf 125358553464916)) (node (lf 10671595675) (lf 136904298930391) (lf 3178765) (lf 10671595675)) (node (lf 11879702695) (lf 123710025212121) (lf 3490135) (lf 11879702695)) (node (lf 1441187619047604256) (lf 7584194661) (lf 126454038577176) (lf 1441187619047604256))) (node (node (lf 113261375897744) (lf 62128917192781) (lf 17249050875) (lf 16913268832)) (node (lf 35736342700049) (lf 9150593986187843141784) (lf 3195163) (lf 35736342700049)) (node (lf 131954281685166) (lf 1876069) (lf 3506533) (lf 131954281685166)) (node (lf 125907840344261) (lf 62129856897071) (lf 15436316774) (lf 125907840344261))) (node (node (lf 14295441557) (lf 1745107) (lf 1153061709118554302) (lf 14295441557)) (node (lf 2751766563) (lf 139103053766869) (lf 3440961) (lf 2751766563)) (node (lf 16711622809) (lf 13208400238163494748198) (lf 3252619) (lf 16711622809)) (node (lf 1477220814650114056) (lf 141303419314353) (lf 16912957498) (lf 1477220814650114056))) (node (node (lf 1253401) (lf 990910679573102740) (lf 141304224686305) (lf 1253401)) (node (lf 22542605918217) (lf 69825498701855) (lf 3162443) (lf 22542605918217)) (node (lf 35738356244527) (lf 136904835899593) (lf 3539327) (lf 35738356244527)) (node (lf 876623) (lf 2056419) (lf 13893173320) (lf 876623)))) (node (node (node (lf 13422952585) (lf 15906480325) (lf 1153058409375531192) (lf 16913170516)) (node (lf 8117288054694580748428) (lf 136903762043033) (lf 3211535) (lf 8117288054694580748428)) (node (lf 1450033) (lf 9445746397716005126304) (lf 3277149) (lf 1450033)) (node (lf 565315) (lf 132507057873125) (lf 139648178307096) (lf 565315))) (node (node (lf 3288604689) (lf 62128917192721) (lf 2089087) (lf 16913301604)) (node (lf 88521223381137) (lf 14967087323) (lf 3408169) (lf 88521223381137)) (node (lf 12349374612) (lf 1603336999258325028) (lf 3457383) (lf 12349374612)) (node (lf 125358017413317) (lf 132507192090855) (lf 17046929534) (lf 125358017413317))) (node (node (lf 117108525703317) (lf 1744981) (lf 141304359002361) (lf 117108525703317)) (node (lf 6778331173) (lf 139103322218701) (lf 3547567) (lf 6778331173)) (node (lf 1531963) (lf 1071984270166999206) (lf 3449251) (lf 1531963)) (node (lf 128106595147973) (lf 9445818464107209818288) (lf 117660629778496) (lf 128106595147973))) (node (node (lf 18143619751945) (lf 12618104419007622332438) (lf 9482770506746634698944) (lf 18143619751945)) (node (lf 1333091880732508168) (lf 105785658228184424664121374) (lf 3342667) (lf 1333091880732508168)) (node (lf 69823350956063) (lf 7449976939) (lf 14227767303) (lf 69823350956063)) (node (lf 1794253) (lf 8121147495) (lf 125357748158536) (lf 1794253))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee06180bb006d 0x13ea061c56b0ab5 0x40fd84870aae 0x141e2b5850689f7) (w 0x106232ac49509b9 0x1224243465782a6 0x15a424f44878002 0x1226000802f090a)) (q (w 0x157432cc55f09ad 0x197620881950cb7 0x52a32fc0e5027d 0x198e0798661808e) (w 0x52a332c56f0a75 0xc7a333c15100d6 0xaa420d42498492 0x15ac26a466982ae))) (q (q (w 0x124e249850a8cd7 0x129a285c4950ac9 0x1062247c02f091e 0x95c13844a782b6) (w 0xa1a02bc0570cdb 0x15bc269428784a6 0x15c42af85128cdf 0x1072338c27d0a27)) (q (w 0x95c1fd467382a6 0x15762af855c8ceb 0x52233bc56f0ad9 0x19ee0ba867980d6) (w 0x15b229ec55f0a79 0xd141fd456d8cde 0x19f612982888cdf 0x19fe0ad82a90839)))) (q (q (q (w 0xd2620a834904e5 0x136c20ac52d0a55 0x1a061b484188a57 0x105a341c3730831) (w 0xb74138468586e6 0x127c2b484f88d0f 0xec4344c02f03f6 0x15bc2a543b1876e)) (q (w 0x1a2e148841a876f 0x3ca346c055027d 0x1a460a4868f8232 0x15b40cb46938296) (w 0x1a561b48416832f 0x18aa34bc1530835 0x14ca34cc2b1053a 0x95c02645338abe))) (q (q (w 0x1a76283855a8d37 0x1072264c5690991 0x19ac298469f86ee 0x132e2b584ca8cd7) (w 0x103225bc569096d 0x66226ec4dd0a16 0x934134450b8cb6 0x1a8e158841c8d43)) (q (w 0x14c2352c25504e1 0x15362a686a78ad6 0x14c2354c3d30682 0x2a401b40c38186) (w 0x14d42a985088a63 0x1aae0c184568a13 0x66a356c327067d 0x95c13946af89ba))))) (q (q (q (q (w 0x196e32d819a8d63 0x1582359c1c90511 0x1ade20686b58922 0xf0c22b45358a6a) (w 0x1aee215843c8d73 0xd2a35ec1890291 0xedc29d46bf865e 0x14d629a86ac876f)) (q (w 0x42229dc401081d 0xe0608581110702 0x1112360c325067d 0x94c13846c385e6) (w 0xc0c22c46c585d2 0x7ea364c4630d8f 0x15341e944f989f2 0x1b2e0dc834a8a9b))) (q (q (w 0x111e22483e5088d 0x32a224c24d04f9 0xf4a063c0c70062 0xcf2065c131047e) (w 0xbcc22346cd864e 0x13dc0fd46cf876a 0xff420644838906 0x4d4099803689ef)) (q (w 0x4d621586b88267 0xd74368c3f708ad 0xcc41a546d38306 0x2cc0ca46d5873e) (w 0xf041d083d88daf 0x143e2b7850e8db3 0xcbc0e4836b06c1 0x1b6e11c81d88393)))) (q (q (q (w 0x64436ec659095d 0x1940ba86df8102 0x12ca370c14b028e 0x20c2b184b38a5a) (w 0x13f2371c01b0826 0x402245c1fb0916 0xffc20844fd81ba 0x1b9e08d83ca8dcb)) (q (w 0x1ba60ab82af0835 0x106a375c01b010d 0x1bc0a446ed853e 0x1bc6096819a8ddf) (w 0x1bce19f83f104d1 0x1bd619383970679 0x3ea37bc0b90101 0x6ac1a046f981ce))) (q (q (w 0xd8423886e68df7 0x10ac1fb841906ba 0xc9c19d46e7885a 0x1bfe0b885be8dfb) (w 0x1a9c25f47018856 0x1cc0a547038682 0x1c1e28482688e0b 0x13ba384c01b0201)) (q (w 0x76c0cc870b8cb2 0x1062386c2390172 0x19642604437886e 0x404387c1990cb3) (w 0x1c4e23986388e23 0x1c560cd852b0629 0x48c32dc65b0825 0x13062af84c08e2f)))))) (q (q (q (q (q (w 0x130a38cc6590201 0x104a35bc0fb0d6e 0x1c6e26184910ac2 0x52238ec1590831) (w 0x11c331814b0232 0x102c06186cc8cc7 0x5d407381468e3f 0x130a390c19301f6)) (q (w 0x1ad426144918922 0x1ad61b884168987 0xba391c1530291 0x125425a449f893e) (w 0x12be2af84ae892b 0x106a25ac0eb06ad 0x6ac37e4725852e 0x1c9e1f782668dfb))) (q (q (w 0x107e1bc82ab083d 0x52c0a481190a61 0xb7415082768a63 0x94c14782708e53) (w 0x21436e819a8e57 0x1cb6073814c8dbb 0x107420d837908fd 0x7ee27f81fa8e5f)) (q (w 0xa2414582590611 0xa2628784ea84b3 0x992184c3c306b9 0x61422b44ff8d3a) (w 0x13962ab84e48d3b 0x12062b384810001 0xd2a398c32f0611 0x8e41e9473386ea)))) (q (q (q (w 0x1cde126827e8e6b 0x8b6119822d07c1 0xda39cc50f0ab1 0x8220c4c1870312) (w 0xf841f18223070a 0x1cee126826687c7 0x9861f88261067d 0x13fe12684ff081d)) (q (w 0xc261e186d10611 0x115a251c5450945 0x1d40a443c7878e 0x1b4633b85588a8b) (w 0xc0c12382950635 0x133e2b784ce852b 0xba242c4850001 0xc9c1aa44a38946))) (q (q (w 0x8c6118830686ab 0xf22183c2330795 0x11e420f42338466 0x1a600680688793) (w 0x902121c2250485 0x440e24241844a 0x4600881c6838b 0x6ca0d7c19f035d)) (q (w 0x8a417f41b3833e 0xbf611482fc838f 0xeea17fc22b0779 0x67c0d843bb8456) (w 0x3e00780ee8363 0xf8a077c4610db1 0x1234000422d845a 0xef6250802e8003))))) (q (q (q (q (w 0xba1e5c49d005d 0x146c15e402f894a 0xf8e2aa83f4857b 0x14fa1fac55309e1) (w 0x154c2a8441f8aa6 0x127629684f2891b 0xf8a250c52d0a2d 0x157c27743e38ad6)) (q (w 0x133626f84cc894b 0xf2a263c4df098d 0x15a424c43cb8ace 0x137e2b484e28933) (w 0x1212271c5690a85 0x15a427c44858ad2 0x13a62ab84e889df 0xba25cc5570971))) (q (q (w 0x134425d402f8a46 0x626880008977 0x420e2c1a10389 0x89c0e240118342) (w 0x4611380108343 0x72a0e2c22f0399 0x8bc0e741cb845e 0x88c10f8274839b)) (q (w 0x87e19883fa839f 0x402117c34701c9 0xdb420b434781be 0x37c37a44d188e2) (w 0xf4c260854e89e3 0x13e606f86cc89e7 0x16a228bc01b0db5 0x48c0c9451b8536)))) (q (q (q (w 0x76c13183148a47 0x2e400d82390dd6 0x14b61b6841884c7 0x4b4386453f88e2) (w 0xa6c20b45438036 0x154e1cb86fa8aa3 0x8222aac2bb0129 0x117c2f545578bb6)) (q (w 0x5b42de455f88ea 0x15a60d586f28acf 0x422b5c4a50a9d 0x110a2b7c3bd09d2) (w 0x10722edc403076a 0x1b6614d85eb86e2 0x752361c4050d85 0xd2c1ae81a50382))) (q (q (w 0xf4c1e8838f075e 0x96c1fd46db865e 0xda419781530dce 0xa0421b83fa8dcf) (w 0x1612140c41d0dce 0xd44079443782e2 0xbb411a831e8dcf 0x64c2b685da8deb)) (q (w 0x1aa2386c42702f6 0x1aa609383970472 0x144e220851304f5 0xd741b0811b060d) (w 0x1cfe0bd85228e7b 0x153c36d82390c72 0x1244260849d09b2 0x11cc00d8101098a))))))) (q (q (q (q (q (q (w 0x1b6e1b4812d08be 0xcbc2fb81530501 0x96c359428186d2 0x1b6414d81c9028a) (w 0x35421c834c828b 0xda40a282810db6 0x4741b14145865e 0x51c03a82850316)) (q (w 0x130407d80e70296 0x5ec20e819909ae 0x17f430381530172 0x54c36c4075825a) (w 0x5ec13186388393 0x127420a84d90a46 0x40426284910966 0x4b422f84730036))) (q (q (w 0x1d60e480748503 0xdc4142c1710b51 0x11cc23a828100ea 0x37c2ff407588be) (w 0x129425782628503 0x98e26d841509ae 0xa022fbc0df0c61 0x2e40cd82630392)) (q (w 0x11cc0a280750bee 0x15b42914075825a 0xed4213817b0886 0x180430381458806) (w 0xa6c20e41c988be 0x109c2ed428186ee 0x19dc31c86330bfb 0x11cc29184d304c6)))) (q (q (q (w 0x5ec2df46b388be 0x117c0b886b30db7 0x1d060b885b68d67 0x19dc3a085fd0dfd) (w 0x1d0e22f852309a6 0x3ec24884d90335 0x51c31c80e70172 0x1d0c3a2c17502f6)) (q (w 0x54c096845f08e6 0x1bdc03286908e87 0x66c37084d7095e 0x17dc09f80b9009e) (w 0x724140874301aa 0x11cc03a81530d66 0xacc3394075825a 0x1a4620285b08393))) (q (q (w 0x7741ae83af0886 0xcbc21c81710696 0x19dc0b885bf084e 0xda420e852309a6) (w 0xfea359c15308be 0x5ec39187010096 0xda40e486b302ea 0x197a0e4c473065e)) (q (w 0x39c0a586b3808e 0x148c26b84c101f6 0x7243a2812d02a6 0x1d40a9845f08e6) (w 0xda41a641c9825a 0x37c312434d865e 0x1d1621386c28c4b 0x18943a280df0c81))))) (q (q (q (q (w 0x1bdc032814902ea 0x134c26b8677095e 0xd342fb80b90336 0x35409f8439009e) (w 0x54c22f84730392 0x52a03ac12d00ea 0x198c09f41c98d1e 0x54c03a874301aa)) (q (w 0x5c42d24075886e 0x1c8a21cc475069b 0x10e22fbc17500e6 0x5c42d1407580ea) (w 0x16e203ac0750873 0x11c403a862582e2 0x2e4131819880eb 0x2e42d94663825a))) (q (q (w 0x16cc13185a88e87 0xa5c14d87430336 0x4b40a981710836 0x1d261c282328e8f) (w 0x10f422b835b0236 0x5ec0a387010b7e 0x18ca3a5c19302ea 0xacc1b886270d86)) (q (w 0x13c03280828e9b 0x354073813f0296 0x16a23a7c10101fe 0x1c343a687518556) (w 0x106c096842702f6 0x37c19e474d8832 0x16dc27c85b48ea7 0xacc1b883770eab)))) (q (q (q (w 0x1c0421e838f0ea2 0x13043a7801b0e9a 0x135c33b86a7095e 0x10643a584d309aa) (w 0xf340a981710836 0x1b0a3a3c747025a 0x10da3a5c42702f6 0x1d3a3a3c4390e8e)) (q (w 0x7623a6c4c7092a 0x1bea37ac27b0dea 0x5bc1a646fb8e0e 0x1d1e03a87470e0f) (w 0x13043a7801b0b51 0x54c0cd84d7095e 0xa6c0b887430246 0x1d460a9841b052e))) (q (q (w 0x1d5e15983790b71 0x37c3a68539067d 0x16dc00d81ab064e 0xdcc0a985a90b6a) (w 0xaac09185b906da 0x10643a881710eae 0x1c1c21b81530836 0x600085048ea3)) (q (w 0x1d603a87470ea1 0x1416006800b0105 0x53224dc4e50935 0x125a3a3c0e700ca) (w 0x43401281070906 0x6c3a744838222 0x1d5e0b885ae8ea3 0x5c42dd407580ea)))))) (q (q (q (q (q (w 0xc94073835e8eb3 0x18aa192c33d01f6 0x6dc399475b880a 0x93c1658266836f) (w 0xe44194833c8e67 0x1d603a87588723 0x17aa02cc0590b79 0x1d4430245eb8556)) (q (w 0x12bc26085eb0ea3 0x64c38684d70c8e 0x159c2f4847f02f6 0x10fc0a983cd0b3a) (w 0x37c07d475d824e 0x54c37080e70ebf 0x2e40cd84d70982 0x4dc0224761825a))) (q (q (w 0x61c0c482350046 0xe5c0a383d30222 0x4fc06a80fb01ce 0x1d3c0098761009e) (w 0x132c0a983cd0c1e 0x135c26084af09aa 0x2e40cd84d9091a 0x3ea011c5e9025a)) (q (w 0x1d862f48137825a 0x1d8406a8059027d 0x2e409686e101ce 0x11a431b846b0bd2) (w 0xcc410446e182a6 0x27c1fd82c7004e 0x11440c480490096 0x1be40a3814b089a)))) (q (q (q (w 0x13c09f85bd01aa 0x1304011863f0dc2 0x4b405c819b09ae 0x11ac23485e90c6e) (w 0x1674307875d0ca6 0x13043a8402782a6 0x191c26b8371095e 0x54c0bd870d0326)) (q (w 0x8c31f4049825a 0x194c15583770c6e 0x154a04fc5e90092 0x9a4027813f01aa) (w 0x18dc14b862d049a 0x8e0a980230356 0x4b405c82630335 0x70c20386f484c7))) (q (q (w 0x18dc14b862d049a 0x18fc340864704c6 0x143428c85390046 0x181400d874d09ea) (w 0x4b40248653013e 0x106420d85670bd2 0x167430f8153004e 0x15b40ca40238bae)) (q (w 0x18b40bd80278e96 0x119c14d80b90ca6 0xf2420c841d0c6e 0x48c07c404986f2) (w 0x4fc0a580d501ce 0x1bac042804f00ca 0x65426b84af0982 0x194c31b817b0172))))) (q (q (q (q (w 0x181400d846708f2 0x122204fc1530092 0x38411d812102f2 0x76c0cd819501b2) (w 0x1a9c1fa84db0ad2 0x12b425884b30a0e 0x2e40d5801b010e 0x14e4091874c8477)) (q (w 0x13c09f80d5067e 0x18342f985830476 0xcfa11dc1ab0036 0x1d34353835701ea) (w 0x13ac27a84ed0cca 0x18b420381c303ae 0xc9c11d8637052e 0xdb431f86470356))) (q (q (w 0x27c20c841b06e6 0x17a402486050036 0x8c32581530ace 0x187c2ce85d70c9e) (w 0x5ec2fe402380ea 0x1d60b885a08093 0x8e01180f58b9e 0x109c0c083b90885)) (q (w 0x128c25580688303 0x93c15c82668477 0x4840bb81928573 0x2d40bc8194889b) (w 0x68c0cf826888a3 0x99c10982ce8347 0x148417e824d0d42 0xae41e584a30a3a)))) (q (q (q (w 0x122c28f82ce85fb 0x99c10982688917 0x5400481008427 0x99e12680688013) (w 0x104a256c12d0cb5 0x1466294850d8aba 0x142e096850b0825 0xb3c28f844d0945)) (q (w 0x9041cb83d2859f 0x147628084e10362 0x1c2407f80cd0909 0xf2c24f851d0036) (w 0x64c096800902ee 0x147e09681a304d2 0x147425582670dc5 0x158424683cb0946))) (q (q (w 0x131c00484950a0a 0x113409684130aca 0x147c12782cf04d6 0x158424684c70caa) (w 0x104c2b284950a0a 0x33c06880fa8013 0x59c0418015090a 0x12dc255809500d2)) (q (w 0x14140bb849f0946 0x83c106826a80d3 0x1a40c9409587a6 0x84c1f983ef049a) (w 0x4b40d1800903e2 0x131c32a8559099e 0x262098565092a 0x1a60bc80b50a15)))))))) (q (q (q (q (q (q (q (w 0x33e112822b07a1 0x158424680690012 0x12b2004c12d0826 0x2e438b420f8172) (w 0xb3e28684d684cf 0x16fa133c2670e0d 0xfce0b885b308c6 0x159432a873f0e0d)) (q (w 0xfcc251c3fd081e 0x122a133c02304ce 0x19540c943f38426 0x10da245c40d0aca) (w 0x2dc043426784ce 0x5d439644ab802e 0xcf606c833c8a0b 0x196a133c2670871))) (q (q (w 0xbb422a450b8e86 0xc2c28587068a1b 0x12ac004450b82e2 0x156c2838565092a) (w 0x49c28587070826 0x40406b84848013 0x196c05b807f093e 0x169c2d58069089a)) (q (w 0x5c438381270af6 0x104c2b284c70caa 0x13ba004c00900a2 0x1ae43aa44ef8726) (w 0x16e429183a502ea 0xe3c0b887010b7e 0x156c32a86a70e0e 0x1c0421e84130aca)))) (q (q (q (w 0x16e41d285b48a17 0x147e20084488a3b 0xc7a004c0090a15 0x494080450b848a) (w 0x262518008824b 0x10e2251c3a50879 0x10dc13380230012 0x99e05c81948013)) (q (w 0x822004c0090ead 0x3ac24345218c1e 0xbc1de854705fe 0x3a42434529822a) (w 0x90428185010796 0x5400b852907a2 0x4b438480fb0202 0x522074c1f903e2))) (q (q (w 0x60c0a341f18306 0xe4417f41f9829e 0xe5c06f83cf0d9a 0x3740124391824e) (w 0xe4c083810d021e 0x252294c12703e6 0x1d1c07f40958732 0x3740d8801b0dc6)) (q (w 0x7ec12780e904d2 0x83c28384c7012a 0x1384247852302ea 0x1cfc01785470722) (w 0x156c3538561091a 0x1a41e584970a52 0x196c05b8655089a 0x104c2b284cd024e))))) (q (q (q (q (w 0x37600780fe812b 0x3a608080cd01fd 0x254028807f090e 0x113432d80b7077a) (w 0x17cc2c18095825a 0x159426386550c1a 0x159c2f441b18826 0x194a0d8c1b103f7)) (q (w 0x2e40bd863708da 0x159432a865b0326 0x6c432581230826 0x11442f441b183f6) (w 0x159432a81b10ace 0x167430f85d70826 0x2520d8c0230012 0x17cc2c1864b00d2))) (q (q (w 0x175c26386550c1a 0x1a62ce84130aca 0xc0c124818908b5 0x42c10b8024812b) (w 0x122406b8105021a 0x85e00a84fc841f 0x125c26685f3041d 0x12ac30685830796)) (q (w 0x48c2098565092a 0x83c0918216841f 0x16742098565098e 0x104c2b28655089a) (w 0x114401180090bae 0x104c2b285d70caa 0x83e01180090b3a 0x2e41c8c1230335)))) (q (q (q (w 0xf0c04a86370733 0x10041ff862d0c8e 0x104c2b286550c1e 0x2e40cd40958b3a) (w 0x66227ec59d0957 0x1ec03c80ff0a0a 0xc0c316844900ca 0x2dc1de450585da)) (q (w 0x121c226819b0a53 0x6c08080ff019a 0x141418f82470c0a 0x17cc2c184fd0c6e) (w 0x1674028850f0c1a 0x19542ac80950246 0x2562098565098e 0x195404a873f0ca5))) (q (q (w 0x83c22884130aca 0x19540d885d700d2 0x167430f84130aca 0x240fd80230012) (w 0x8e0c1845a8013 0x173a034c1310d5d 0x5ec32e409582de 0x2407a40cd87fa)) (q (w 0x6c6195833c8263 0x4ae09580b70335 0x141c0d680e10de5 0x169c34440e18d4e) (w 0x10c422a41ad8af6 0xfc41ab420f8782 0x1146194833a867b 0x45608a811301f5)))))) (q (q (q (q (q (w 0x13f609c832b07c5 0x1d4a282c0d70215 0x8dc1d843298652 0x8fe1e983cf047e) (w 0xc8a1d8c153027d 0x159e23c82470556 0x15a619d83f104c9 0xec407380d501f1)) (q (w 0x19432ec04f0296 0x1ae60a98085010e 0x1b8620282f30881 0x9ca144c28903b1) (w 0xd3e0dc834f07f2 0x52a033c0670911 0xe5419443f982a2 0x1940e487228653))) (q (q (w 0x7a60d281e88913 0x105c1b683790389 0x46c22b46f388f2 0xa4414346f58232) (w 0x1be624684d8850f 0x1ae2396c7010945 0x1d1e26b84af0982 0x6fa38cc7190335)) (q (w 0x106a10ec271043a 0x10ec20d475188be 0x3941d8475582a6 0x1a3e34787228ebb) (w 0x115a3b0c06b07f2 0x12842a0476388be 0x1d9e23886568ecb 0x195a3b4c2a30835)))) (q (q (q (w 0x1db6238876b86e6 0x1dbe0a984730ed1 0xcec284c50904c9 0x1b861f786e08ee3) (w 0xcfc0eb80f706ad 0x145435383f5083e 0xedc1a940f78a22 0xede05c819886af)) (q (w 0xf3a1fac2a70d69 0x8e41e84511872e 0x14ae29581988d6b 0x3da1abc35707a1) (w 0xfbc36140f7864e 0x134c287867704fa 0xccc1fd477384ce 0xcfc00981e88eeb))) (q (q (w 0x9be129826e83d3 0x923bbc24d04f5 0xd2a24bc3cb092e 0x19c422341bd837a) (w 0x51c0a5817500ca 0x96405885448ce3 0xfb41a940b18516 0x8e418942598bb6)) (q (w 0xc4e235841a8517 0xfb606a805b0761 0x1a8a2a2c1530295 0x2e437845db82b6) (w 0x19f6039867c8d47 0x7623bcc4390bad 0x15ac1e8477b8386 0x6600c823d0ef6))))) (q (q (q (q (w 0x15ae227811d0315 0x1a223bec2a70ce5 0x10721d9c3b90766 0x70c28943b9854e) (w 0x94417c8405076a 0x116c05786bc84a3 0x4ce0c1813307aa 0x1a2217cc0470e45)) (q (w 0x10721eac2f505de 0x119c20c451386d2 0x1e0602884848eff 0x15da3c1c0630d0d) (w 0x2e43618085092a 0xc8415f822c8aef 0x7402080430ace 0xaac23c824703d6))) (q (q (w 0x7ae12b8686803b 0x9c2116c1590625 0x1072189c2530522 0x1b435e45678522) (w 0xcf619e827a8d0f 0x1af6181846d08a9 0xf4a398c3670e61 0x1af201dc03b007a)) (q (w 0x118409a403d8786 0x120427081ae826b 0x16b62d6820889c3 0xcce19983bf06c9) (w 0x1af6180843308b1 0x9f23c2c0b90dd5 0x14f425085710dc2 0xbcc1da83550a82)))) (q (q (q (w 0x179423885e88a83 0x11ec23a864a8bcb 0x5d436745e58bca 0x14f403285710292) (w 0xed420283550a82 0xed4073867086ab 0xd5620382f306aa 0x14f6094855f0bd1)) (q (w 0x4fa1aac24d06a9 0x874139454181aa 0x9ce1d7850c843b 0xbaa286c4a10a6d) (w 0x81c1c2843d02e2 0x115408e82330402 0x1a722afc42b08b2 0x2b40a34571886a))) (q (q (w 0x2ac0c5469d8296 0x8041c281bc8d9f 0x6f6197835d0e7a 0x23a308c6110411) (w 0x9a40328013009e 0x1274249827f03ae 0xcfc29785370a1e 0x70c12683270356)) (q (w 0x182e30582088927 0x720dbc3a7036d 0x16ac0d6401d86f2 0x9462128250835b) (w 0x19a0cfc19f09c1 0x8a41ea4067801a 0xece11583b287ab 0x1dca249c4070925))))))) (q (q (q (q (q (q (w 0xf5c09944e185e6 0x33e067823e8267 0xbf211fc4050ce1 0x100427f42fd8452) (w 0x13fe06f86a887af 0x62270c40509c1 0xb5c21e4019825e 0x1bd40a6412f8e02)) (q (w 0x19c61bc83b88b57 0x99403d83390201 0x1aa6126873b0892 0x86e1f0821b07b5) (w 0x1c221edc1ab09fd 0x38227fc4130986 0xac40e540e180a2 0x4b431a46e1853e))) (q (q (w 0x30c35647738b92 0x1f603e80fe8187 0x72a040c0a30101 0x72a3c3c2ab052e) (w 0x15321dcc5670772 0x11ec38e454d8472 0x1c76079814c8acf 0x1c7a011c46f0045)) (q (w 0x37c38f446f87fe 0x1e2612b82748e3f 0x1e2e2b286550a45 0x54409f478d881a) (w 0x1be637c83d08f1f 0x1c523c8c0b30261 0x5c42d647158472 0x95c1a4460f8c1e)))) (q (q (q (w 0x1840ad867f027e 0x5ec0cb85fc8693 0x8140fe860e832f 0xb3c0c941fd8406) (w 0x9ea102c12d0407 0x11cc20d45fd8386 0x66637c81988c1f 0x19fe31683130c3d)) (q (w 0xba416b82e50b59 0xb9c16c852085d3 0x18b237cc61f0b7a 0x1e4e3278637052e) (w 0x1d4e1f383970ea5 0x2ea248c49101f9 0x7f401b40bb83fa 0x14c60fe8530806f))) (q (q (w 0x8220c4c1fd0311 0x7f4099420983fa 0x2c60fe80b08267 0x7f631684070c8d) (w 0xc241e1814106c5 0xd2c19882088283 0x101c2db430984da 0xb942ab43318b62)) (q (w 0x155e218852086c7 0x1aea3cac1290955 0x11a431b4797871e 0x1c4c329479988be) (w 0x101c31747138f32 0xb243cb479b8c92 0x185417185ae8f2f 0x1e7e37a80f28f3b))))) (q (q (q (q (w 0x128a3d0c3c5006d 0xdbc1ec47a388c2 0x8d40ec47a58786 0xd9c39883d90382) (w 0x11b432547318786 0x91c3d247a788c6 0xeae1d586ba8f4b 0x6ec10447a985ca)) (q (w 0xeae16f83aa8f57 0xba612f82e90df1 0x77613881dd04e9 0x115237cc431043d) (w 0x6ba3d6c42b08c6 0x100c2cb449b8936 0x101431347af8b3e 0x1de23cdc79b0806))) (q (q (w 0x4b435a47b182f6 0x87e10f87aa8d6b 0x1eaa064c0330191 0x10ac3b147b38866) (w 0x1ed6202862c8ec7 0x18e631c84050c45 0x18a23dbc4030c8d 0xf1a3dcc64d080a)) (q (w 0x1d6c32843c78862 0x1d9e1b687668eb7 0x17ea348c6910b7d 0x184a3ddc607080a) (w 0x1b123dec621080a 0x10b43ba46c580c6 0x106c1b6847e885b 0x14c23bac1530ce6)))) (q (q (q (w 0x22604487bf817e 0x18fa0dec3690379 0x187c2e7864b07b6 0xf6e0de86370c0a) (w 0x15ac3e0c031003d 0xd7403587230116 0x15ae32b8151065e 0x15d425084490c3d)) (q (w 0x1f0e31682f30e96 0xf6c1b6856b01c9 0x5c40b480890762 0x1b84158815100ba) (w 0x1543ae43db8552 0x1b8415481bd0ad7 0x1d9c2de47c58562 0x62a1edc3db0f8a))) (q (q (w 0x193a3e0c1690f82 0x1f1e1ed87c582e2 0xc4054801f0115 0xf6c3e385ba8f93) (w 0x1f1e07386b687b7 0x1f2e316874b0bad 0x1f362d8874b0b45 0x1dda2b7c2270add)) (q (w 0x156420547cf85e6 0x5243e0808a8fa3 0x224035805d02a2 0x1f0633380f102a2) (w 0x97439e81b70411 0x1afc026835d070a 0x79405580e5065e 0x22c0c581e103ce)))))) (q (q (q (q (q (w 0x5a403580f10292 0x22402e87c1027e 0x1682044c66702a2 0x1bc0a481750a46) (w 0x102c2b2865502a2 0x1f32055c08907b6 0x7862ac867702d6 0x5440a481750f15)) (q (w 0x22405581e10b9e 0x16fc1ed840b00d6 0x2ae04485b30112 0x5d40b587450ba5) (w 0x16920f0c1510292 0x16a2044c0ab0112 0x7962db80ab8386 0x79e2dd82a90b5d))) (q (q (w 0x1c3207bc1ab01ed 0x1f3212ec6350ee6 0xcfa1edc4130da2 0x102e19381ab0a12) (w 0x544284c06b0d25 0x103a044c0890ba7 0x62a31ac51f0e72 0xc52054c0a90192)) (q (w 0x10429840c9846a 0x106037808f011a 0x23e0a883510a11 0x16f2284c1b90d61) (w 0x1ac60b5869382d2 0x1f2a1edc17107b5 0x1041ed85590cee 0x13dc358808902a2)))) (q (q (q (w 0x15402043db80aa 0x16ea368c15109ef 0xf6e1ed87398f8a 0x19dc13e806503c1) (w 0x9343e882f30a1e 0xb5c1b141e18bd2 0x18412b842d04e2 0x177c2f481e10bba)) (q (w 0xf6c2f185e70da2 0x2320f0c08f0112 0x174035827d8f7e 0x2240f085b302a2) (w 0x2c603780b083c3 0xd542da436382ae 0x92e125827a86ab 0x9ee2d781e50f9d))) (q (q (w 0x16c436185750942 0x5ec21381c506c6 0xf6c289856a87b7 0x5ac3bc815702e2) (w 0x2421edc1e10112 0xd8c39181e30152 0x246339815700de 0x16bc2db83550b71)) (q (w 0xdc41bb80910b62 0x5c4339816b07b6 0x55c044841b08e2 0x1d54336409183c2) (w 0x2442d240a980c2 0x78404481710152 0x1f0c032827c8123 0x55c02e81690ef2))))) (q (q (q (q (w 0x79407b827a83c7 0x16bc2db85b50b52 0x17940f1862d0b42 0x8720f1c1570836) (w 0xd8c0f1806104ae 0xf341b98379038a 0x106c048877508fe 0x7840ab80890ce6)) (q (w 0x2460b885b28113 0x22604486370112 0x2240f0c6ff0ca5 0x78e0d586ac8113) (w 0x30e37281ab0185 0xa2a0f2c16b0ef1 0x23213dc12d0a56 0x176a13ec05d02b6))) (q (q (w 0x56c20d428b86e2 0xd8e238868486ab 0x128420f81c30679 0x154a19ec5750ae6) (w 0xf6e1cb81290a9a 0x8ae1158229088d 0xed4332867704b1 0xb3411b831484b3)) (q (w 0x21e00a8086846f 0xb360bd816b0b11 0x79218ac089086d 0x48c1a341e582f6) (w 0xe0018496885b 0x2e42dd80cd0b45 0x1b3a066c17102d6 0xc52223c04d0232)))) (q (q (q (w 0x146c20d40cd819a 0x48c35c843b0036 0x5ac0b885a10262 0x135c26084af02a6) (w 0x5ac3bc817b032a 0x65426986770f9a 0x5ac3bc817b0172 0x5c406380cd02e2)) (q (w 0x1c9a066c3150112 0x334048431587e6 0x32606483de819b 0x193a1f9c1690ef1) (w 0x173c09180b90d5e 0x125e04480cd0b3a 0x1cba043c051010d 0x3411d44a18536))) (q (q (w 0x96c2238722801b 0x175a11dc0730e0a 0x111e0bd825b8d26 0x63412f80cd0d25) (w 0x6c302451b887e 0x13043e586b90942 0x134c26b8677095e 0x10fc0c685230246)) (q (w 0x167428d84470172 0x22412f80cd092e 0x3342e7843f031a 0x54c21f818d04be) (w 0x10fc0c6825f092e 0x125e3588778819b 0x127a250c4370b39 0x24431b451b816e))))))))) (q (q (q (q (q (q (q (q (w 0xd62066c0cd0123 0x14ae0e187370eca 0xcb4344454d876a 0xf3c1a98211047a) (w 0x70c1da825107a2 0x70c07b8736847b 0x1a0c2c785930b2a 0x3de23c83c90e4a)) (q (w 0x94623c836d0cad 0x39c29580650d1d 0x8f21e4c3b506a2 0x1cdc0768515083e) (w 0x8fc03282fb0a9a 0x9642a583c90296 0x16342bc812d076a 0x70c12685870b22))) (q (q (w 0x164c30782ab0b1e 0x8f606684730e4a 0x8f42cc848901ed 0x8f6066858706a2) (w 0x13c1cb80df0df5 0x17f211fc1ab0762 0x1ac13e4259849a 0x183c2de82af0182)) (q (w 0x17ac2fd427d855e 0x4a428843c98c56 0x1c404b804c883f 0x1c6155869e809b) (w 0x192c096870d04b5 0x3fa04bc5cf0c8e 0x1e1c0de425b8036 0x3340ad827c8913)))) (q (q (q (w 0x1d3a288c59d04fb 0x64a28ac4af0982 0x6c295c51509ae 0x17ac2a9c6050a9b) (w 0x15ce325812d02a6 0x107c1cb83af0649 0x1354353812d01be 0x136424684d70982)) (q (w 0x3342238572864b 0x25e28885cf012e 0x14a206ec0e901b9 0x19407b4511816a) (w 0x1ba40a987230b2e 0x1bcc00e452988f2 0x11e4374401d8556 0x15d61c786be8ae7))) (q (q (w 0x15ce0668573012d 0x48c2bcc74d09e9 0x106c3c981c303ae 0xc2c12881530c8e) (w 0x6ac00d84790812 0x16241b9863e8b13 0x162630284790cae 0x15cc2ce85cf003a)) (q (w 0x8fa04bc0cd012e 0x6f4126859501ca 0x8f43c385930b2e 0xb340a9841b0e4a) (w 0x97c37485990b1e 0x33404b8473087e 0x8fe16985ac847b 0x722166c4890d29))))) (q (q (q (q (w 0x54c2cb80f700ca 0x33411e82510a52 0x4b429540f784fa 0x90c19580008393) (w 0xcfc1a080b70422 0x14e4070819103b6 0x1d3425f84d709ea 0x48c06f83470a2a)) (q (w 0x17c4000c1ab0036 0x54c00d81c90b02 0x722070c30b03ca 0x38431e815303ca) (w 0x3dc04b80cd0036 0xbec2b7873681c3 0x60427e844500ce 0x19dc0b58779084e))) (q (q (w 0x5c26984d50a1e 0x9340e48193002a 0x1c941a883c903ca 0x102432b815306f6) (w 0x3dc066809708e6 0x17fc2be85ed0bea 0x19e0708603025a 0x169c2bd81530001)) (q (w 0x61e6830b02e2 0x5ec00081710b69 0x33404b816b0ef2 0x3dc04b8067050a) (w 0x16e40a285b68003 0xb340b8816b0ef2 0x19e12f843f08e6 0x403384730ed5)))) (q (q (q (w 0x183a000c0cd012e 0x386155806782a6 0x604b80cd0002 0x3de31d81450c79) (w 0x604b800100e9 0xcd204bc0b50a35 0x54433c4145870e 0x3a43c0418182ea)) (q (w 0x64a03fc07f01d3 0x3643c041818302 0x1954223819281b3 0x192c096840d0aca) (w 0x76e00085cf0c9e 0x108c21283ef0629 0x9f60b581da847b 0xf3c1e882110481))) (q (q (w 0x76c13e84388423 0x4b403a427d82f6 0x88611081be859b 0x1e9217dc4630755) (w 0x101c12c431588da 0x2b605687c884b3 0xcf2001c0390005 0x11c404f4039880e)) (q (w 0xe0058002813f 0x1d62005c3ff0e3d 0xcae1e681db0002 0x9f40ed82cd0325) (w 0x9f619584dd079a 0x1a44166c29f09ed 0xcd632781690657 0x174316829f0081)))))) (q (q (q (q (q (w 0x2b40c5433d8656 0xfe407880550317 0x1b44377806f0d32 0x63419e875b0c8a) (w 0xa5e14b860e867b 0x1b4219fc2af0c1d 0x5c4195437b853e 0x54419a833c8657)) (q (w 0xff42028403087e 0xcac19ac4a104fa 0x9f42508151087e 0xcd413e83fd0eb2) (w 0xf343db81da84fb 0x54c00d81c88657 0x181419ec27d066b 0x1de40bd87b50db2))) (q (q (w 0x76c0a9832b0d26 0xff432785cf079a 0x18ea0edc3cd03b6 0x135414086a70ea6) (w 0x18cc33183b70c02 0xcae096879b052e 0x76c00081710d21 0x5ec19e43ab887e)) (q (w 0xa140ed816b0ef2 0x5ec19583ab0db2 0x54c201816b0ef2 0x9f40ed843f0002) (w 0x10e40b581da84fb 0x76a195c17b03b6 0xcac245827d0eb2 0x9f42dd432b825a)))) (q (q (q (w 0x76c0b8832b07fa 0x9f403a81da84fb 0x1d64000864e83b7 0x12ec2a4427d8002) (w 0x166416686288657 0xde40e280b0859b 0xa7c1aa867308f2 0x18b2058c7af0f36)) (q (w 0xdb4339859d053e 0x76c21f82cd0162 0xa7e0a9827d080a 0x54c166853f0161) (w 0x10140ed843f053e 0x5ac0c540b184fa 0x52402a80f10c9e 0x1b4414e815107f2))) (q (q (w 0x166c3ad864500de 0x63413e84030162 0x5a42eb406f887e 0x62e09187208163) (w 0x1cfc2eb427d81be 0x103c2b286550d26 0x11e43b4429f87fa 0x19a41a4865e859b)) (q (w 0x1bc250861f00c2 0xdee1bd87bc867b 0x2241bd82a90151 0x10fc0c6833d067e) (w 0x15a054c4a100de 0x1d6c044405785b6 0xaa621f8293054a 0x1b443ad80570111))))) (q (q (q (q (w 0x2a430e864f0552 0x1bc21f818d0942 0x1be1a480e480af 0xd0408081d307a5) (w 0x136435384c1091a 0xe5c06f84d509ae 0x148c33583408113 0x166a054c0df072e)) (q (w 0x15e02b815302a2 0x1ee2154c4770945 0xcf621f87bd03b6 0x187a19fc0010c3d) (w 0x1e6a1a4c64b03b6 0x11e40a982510e4a 0xd2421f833f04a3 0x16f404f83f286f7))) (q (q (w 0x173c323836d0cae 0xd2419f840300ae 0x65432c80fc813f 0x1c8c0a5817501ce) (w 0x124425840fd82a6 0x16e403181ea867f 0x7ae0a982a3059a 0x4b428b870b076d)) (q (w 0x7240b487b0859b 0x16f402b815303d6 0x181402b809f0036 0x39c19f80848393) (w 0x1c8c0a3806507da 0x15c05c81530036 0x1941f680fc83d7 0x6c0f5817509c2)))) (q (q (q (w 0x1c6207ec0570172 0x3f431641eb8246 0x27c0e486370c0a 0xcfe3a3852281fb) (w 0x54c11d43498246 0xe9c1a5423b809e 0x7260e485ce8697 0x135c257823b0f09)) (q (w 0x2e421f818d032a 0x1de40bd86050c6e 0x15c2e780fd0d26 0x140412140fd8392) (w 0x37c0f541c98796 0x3f607e864e83d7 0x2e413d423b83ca 0xcd430d424385e6))) (q (q (w 0xcd619e80010b8a 0xcd412880010ead 0x430d4251887e 0x1c3c1a34335867a) (w 0x42fc43ab8246 0x18521e4c43f0f76 0x42e286130486 0x1512121c33d066a)) (q (w 0x15dc01c806501ce 0x186400d82f30e96 0x42e286130c2a 0x10fc12184d10f36) (w 0x430a4039884e 0xacc01c42438c72 0x1dbc03b83c904a2 0x6c3a183488073))))))) (q (q (q (q (q (q (w 0x2e4013425182e2 0x9442e385c9004f 0x5ac3bc82850072 0xe611d80fd00ae) (w 0x9462fc81db0c05 0x3f4142c153052d 0x32c1d942978072 0xce424682f705e2)) (q (w 0x1c4413d81990352 0x2e411c854309b2 0x15fc2f78615076e 0x6c0ed812d0c2e) (w 0x94c02d821c8197 0x32c31241a98522 0x4b419f40cb84a2 0x6c14886c50e86))) (q (q (w 0x16a414886c50b72 0xa5c06582910d8a 0x15c01c823b01fa 0x100c3b386008197) (w 0x1d0210ec5f90002 0x9ee00084030ece 0x185c30a80b903d5 0x15c10e801b04f6)) (q (w 0x87614b80cb01fa 0xe410e81530d15 0x32e07e80cb08e2 0x173420187670b95) (w 0x1712000c1db0002 0x3f401c80010352 0x76c31240cb8196 0xed40de86188353)))) (q (q (q (w 0xb3405c81990382 0x186c30a812d0472 0x8ec21f82510352 0x3f401c80cb050a) (w 0x32c07e876d00ae 0x19f428981c48333 0x6640d4c29102a6 0x17120ccc0390196)) (q (w 0x3f40cc80010352 0x122000c0390196 0x188c31382670ada 0x32e09481968073) (w 0x6000875901f9 0xeaa013c17b004d 0x19c1bd40fd8036 0xd020cbc0010556))) (q (q (w 0x18fc2e7839701be 0x4a40c984d50d4e 0x18c39481a50c96 0x400e818d02e6) (w 0x1de40bd805700ee 0x4f403841998d26 0x6a61bb82ab069e 0x6640d4813b00e1)) (q (w 0x1c32038c1970002 0x384038413b8252 0x1df404f40718002 0x1c40c6847f06f2) (w 0x1a5a070c001087e 0x38404f8001054e 0x38621f8242813f 0x5c43bc80270b61))))) (q (q (q (q (w 0x38402b809f02d6 0x4a42e640e180e2 0xe40138632832f 0xde41b886250276) (w 0x5ac33981e50ef2 0xa9c04f807100ae 0x18ca013c00101c2 0xe61bc837104ba)) (q (w 0x10ec09e83130011 0x172401c8551083a 0x1de400080270536 0x27c0b880c702d6) (w 0x634038805700ee 0x173406585ca8013 0x19dc20184448073 0x99c05484d30c86))) (q (q (w 0xa1c176803901ee 0x4c413781a503be 0xddc1bc83710876 0x9c14d86730d2e) (w 0x5c406387430002 0x634038805700ee 0x5ac3bc842702f6 0xbe2000c009013e)) (q (w 0x3cc0a986610232 0x6d410440098cc2 0xe60d084b4804f 0x142202bc0010c9d) (w 0x5c402b407180b6 0x173a000c0010b76 0x27e0008057853e 0x1cfc054c16b0b45)))) (q (q (q (w 0x159432a81710197 0x41fe840f00ea 0xb4c1544075813e 0x19540c0409f885e) (w 0x38609184130aca 0x168c17187910721 0x1b5c09840f78e7e 0x16842e082e302f6)) (q (w 0x97c0b5807701ee 0x103c2b28655019a 0x111207bc00107fa 0x68c1fe823d05fa) (w 0xe442e7413b8456 0x103c2b28655027b 0x3dc00083fd0303 0x35c1c181088333))) (q (q (w 0xe0206bc111021e 0x37c08586b701a2 0x34606b837f073a 0x1c04186a10019) (w 0x1e06880250006 0x85c37180390909 0xeec1f8824d001a 0x110400381f30426)) (q (w 0x19dc332823d05fa 0x131c26684950ab2 0x103c2ad85070aca 0x1324271849907fa) (w 0x13a403f802f0a8e 0x17cc2e78511012e 0x33418581db0b06 0x3dc2078565098e)))))) (q (q (q (q (q (w 0x5fc0af800107fa 0x6640c780b702fa 0x173a003c0f70c1a 0x1c0c980f70246) (w 0xff420785650caa 0x5ec2eb40078002 0x59201cc00701ee 0x121c25b81390aaa)) (q (w 0x4ec288809700a2 0x109c22184450226 0xc2c2c185d70be6 0x156c28384cf019a) (w 0x156433b80f70c1a 0x2d40c9803f000e 0x159432a8039032a 0x1e00083fd081e))) (q (q (w 0x16e42db803d0b61 0x1b1a01cc5bf0b66 0x100431a403d88d2 0x11641418696807f) (w 0x81c119407f8e46 0xd6c159823106f2 0x195c34b86f5015e 0x51c391845908ae)) (q (w 0xd6c3cf408382a6 0x115c18287a0819b 0x16aa068c46d08b2 0xc1401f803700ca) (w 0x182206bc45905da 0x92207bc2270eee 0x1c92084c0bb05c2 0x2ea087c15308d2)))) (q (q (q (w 0x44e22d831f078a 0xdf209dc6830d65 0x3c410d83df074e 0xad419180bb022e) (w 0x44a0bec2e1048a 0xc0c089c24505c2 0x29401f417f88da 0x28404040a38146)) (q (w 0x28611480f68103 0x29621584350bad 0x193a07bc4ad0b9d 0xf63168637007a) (w 0x127c07d80d90ded 0x5c31f84af0982 0x12ac36e828109ae 0x173c131812d0c0a))) (q (q (w 0x51c032864b01ce 0x54c39180b908ce 0x5d4327803d00fe 0x18342c1817902ee) (w 0xf624b862d0be6 0x3400d80e90dc5 0x1584263848d0422 0x14042e784130aca)) (q (w 0x2dc0c780970796 0x17cc306858301ee 0x11741d786c70f4e 0x5d431686370606) (w 0x2e438b85ce801b 0xf40bb8179001a 0x1c5c327400d892e 0x18da01ec5cf0bee))))) (q (q (q (q (w 0x4c406cc5bd05c2 0x1dc01e80b30172 0x10cc218852104be 0x125c316800d02be) (w 0x1d6422f807e801b 0x172201ec0070e02 0xbb428c83110e2e 0x4c4164843b08b2)) (q (w 0x63403b8171018e 0x1c04364815f04be 0xf60ba803d000e 0x1b2401e81710e85) (w 0x125c0ba80070e02 0x5c42d8403d801a 0xec4117843c80ff 0x195c22c8047062e))) (q (q (w 0x117c39180830d2e 0x3401e807e808f 0x20c1bc8588801b 0x1dc233877f0b9e) (w 0xf60a9817504be 0x1c4c22b80cd0cad 0x141203fc153028e 0x8dc3c08003020a)) (q (w 0x12bc20a849f0dee 0x135c26d80170996 0x173c3ca86dd09aa 0x18342c1818d0a7a) (w 0xc2c04180b90be6 0x175c0bc817704be 0xf4325807f0d26 0x1c391806500ee)))) (q (q (q (w 0x4ea01ec64f02ea 0x1fe391815308ce 0x131425987910109 0x4a42e7801b01fe) (w 0xaac30285bd05c2 0x1dc31b87130d2e 0x39c391806504be 0x1fc3258153028e)) (q (w 0xaf2041c175000e 0x41427d82cb05de 0x354085810702c2 0x1bdc02780510762) (w 0x1b7426584af0006 0x4a426a84d70caa 0x18342c1824d0f2a 0x5d439180650be6))) (q (q (w 0x20c05c817902ee 0x1484105807f0c96 0x10d42198431014a 0x5d4327803d0842) (w 0x1c72001c00d04f2 0x1564287851f00ca 0x115c17683c30822 0x3443d3803308b2)) (q (w 0x60201ec64b0802 0xf4028c6370172 0x1ada01ec40102ea 0x6dc31f812301be) (w 0x5342e780e702fa 0x19431a407f8812 0x44c176845300fe 0x100413c825f0f4e)))))))) (q (q (q (q (q (q (q (w 0x10cc29083f70c96 0x5d403b80510862 0xf62de803d0802 0x39c096807d0959) (w 0x146032814d0b9e 0xaec1f180d302cd 0x149409c81c70852 0x127c24782fd0f02)) (q (w 0x2dc034407d8a0e 0x1c0bb807c80d3 0x17cc30685830162 0x3da034c0690b7a) (w 0x14401f80690172 0x156c05184cf098e 0xf429d85590aca 0x9340ba80030802))) (q (q (w 0x11c3ac4003801a 0x5d413c80070e02 0x16e201ec07704be 0x19401f404788c2) (w 0x16e409a83c50e3a 0x11c22c845705da 0x11e003870102ea 0xbec094875f0b69)) (q (w 0x39c1e382090b42 0xfc032814d0e3a 0x116406b82ed0066 0x1c38084630d7a) (w 0xce29d8565098e 0xcc3a184ad0b41 0x5d401e8171008e 0x107a001c00d0006)))) (q (q (q (w 0x1c0f0400d8a9e 0x142a001c0030067 0x11541e0820905c2 0x1af40bf8556807b) (w 0x10c401e403f8d8e 0x11e1678194807b 0x42416a803d0a41 0x6140c480bb0262)) (q (w 0x192c3d3803f030e 0x11a01ec303040a 0xf431b803f8172 0xf6001825f00ee) (w 0x1e32028c2cf0a45 0xf431680698802 0xc2de864f0b9e 0x1f60c28146807b))) (q (q (w 0x8d439d82c9063d 0x9fc0ec82ed00f2 0x93420381c304b2 0xaac2a9407f8166) (w 0x54c00184690d2e 0xde43bf40838246 0x52c0c380f2810b 0x28e0a980650e46)) (q (w 0xe4c09b80eb09f5 0xbd41d880cf01aa 0x1b7c224804f05de 0x28c05c81230006) (w 0x18fc140862d03fa 0x18342c1864709e2 0x134c28781530be6 0x136424684d50d4e))))) (q (q (q (q (w 0x1ae400d8605010e 0x8dc26b84c1095e 0x2e40c884db082a 0x120a027c0030246) (w 0x9a439981a50aea 0x139c27784828147 0x1cdc224801105de 0x13ec049849e8023)) (q (w 0x41c08281030f02 0xfac1f2816302ca 0x160c051807b0022 0x9341a885f30c1a) (w 0xc9431f401181aa 0x18b402c83b10022 0x8dc02783710db2 0x5c30280850c96))) (q (q (w 0x105404386b90036 0x132c28384af0982 0x135c26d84cf0a1e 0x2e40c884d309aa) (w 0x173c09180830c6e 0x16f40a981690bae 0x962008c003007a 0x11b414a403d85da)) (q (w 0x7640d381c8809f 0x3fc076805983ae 0xae203dc4bf09da 0x96413f81c700f2) (w 0x123c27585250a1e 0x101c0e1824d00b2 0x143c24e807e80b3 0x3b407f84bd098a)))) (q (q (q (w 0x2d403d850700b2 0x70c00d830b000e 0x89414480a080b3 0x2dc00d81c300b2) (w 0xbec04f85ac80b3 0x1ee16f823e80f3 0x118c181804f041e 0xe3c03d843c809f)) (q (w 0x83c03c85b50dfa 0x1c042d880390606 0xe61e684630616 0x1e42db803d041d) (w 0x118c28e85b50e62 0x168400d842d079a 0x131c2ac850f0072 0x12742ad86a70aca))) (q (q (w 0x1c0b884130ac6 0xc041e187ac8073 0xea436685ad0b6e 0xdd4077403d871e) (w 0xf203cc24700f2 0x1ec23186bb01be 0xb24354800a807b 0x10f4176811f0b6e)) (q (w 0xe8410783df062a 0x1e42da803d0782 0x13c2d884010b42 0x1c0401c85a9048e) (w 0x159426385590a1e 0x104c2ad86a70a0e 0x1c008846302e2 0x16e410285a0800f)))))) (q (q (q (q (q (w 0x440b88003000e 0xeac0918058800f 0x16c42db83310b6a 0x54c08787670d06) (w 0x742d085a90036 0x15ec0018077079a 0x168200ec46302e2 0x19c15585a90a9a)) (q (w 0x742dc812902a6 0xc0b880070b76 0x5c400840078022 0xe601f85c8803b) (w 0x2142da80fd0b51 0xf60a985a10d06 0xc441b882ed0abd 0x4c413182c90b52))) (q (q (w 0x136c20a816b0b42 0xf432b85b9032a 0x1dc063801104be 0x1d0c02385bb031a) (w 0x16ec22f80030b66 0x1c00e8743008e 0xe01980110006 0xc22003c42b0f45)) (q (w 0x10fc1d28007025e 0x1eac1a540078f52 0x94c14687828023 0xec40a882b6803b) (w 0x19bc0df4033827e 0xb1a01ec1ff0866 0xe2c22e403f8866 0x8240a1843107f6)))) (q (q (q (w 0x37c2e740478d36 0x173c1cc859c809f 0x11c039823080b3 0xb74031804d0d36) (w 0x197c04e82e705b2 0x1be4104404780c6 0x95c17382d9008e 0x195402c8636808f)) (q (w 0x100431640598aca 0x16541cc863080cf 0x19c02c840e80ef 0x1660b681510bd2) (w 0x131c07d80df00ed 0x173c20985650caa 0x176406f84fe80cf 0x1de2f085c30b16))) (q (q (w 0x48c0cb406780ce 0xdf42f483dd00f3 0x11401b811b01e2 0x26c0738067023e) (w 0x5b4039869b029a 0x544010822102a6 0x6fc10c81cf009a 0x94c13a8271051e)) (q (w 0xe42c3404d80c6 0x47c022403980a2 0x1dc0c4869b0136 0x1340ba81430072) (w 0x5b40df80210432 0x9c4147822102a2 0x94c023806304ea 0xc54325402180b2))))) (q (q (q (q (w 0x1ab41c783970c8e 0x181439481a50682 0x156c26386a70e12 0x48c20084110aca) (w 0x173c2ce862d009e 0x54403185e90c7e 0x760b68021003a 0xfc03983010065)) (q (w 0x1eac01e80990d36 0x9d413886f90372 0x74023806304ae 0x1be43d983fa803b) (w 0x74327402184ea 0x197c00ec15302e2 0x95c010403380c6 0x4fc0238033068a))) (q (q (w 0x11c3c4801d00c6 0x49c3af401d80c6 0x15743a9840c8043 0xa440e540338a66) (w 0x1884001859e8073 0xd342f4403d8002 0x260a98008807f 0xec2022c4e50a05)) (q (w 0x11e030866900de 0x1a12026c1570dd9 0x15c2003c373000e 0x8541a0404f8786) (w 0x1b4a028c39b0222 0x16623d836d0786 0x165a033c46b08b1 0x1be2f180030ec2)))) (q (q (q (w 0x5b432480010bc5 0x1ce20485b7003a 0x1bc03bc16d0b6d 0x165a037c0730c32) (w 0x1ce2f180030ba6 0x195439f816b0ba9 0x191432484130aca 0x191c2f185cb00de)) (q (w 0x1bc00e85b680df 0x1bc039861880df 0x118435d406f80ee 0x1de1b9856680e7) (w 0xbfa03dc4650d55 0x1a04037407f8656 0x21e1b6806e8107 0x732049c36700dd))) (q (q (w 0xcbc037409b86a2 0x27e1e1806e813b 0x1ba050c35d00dd 0xd7c03740a386c2) (w 0x2c61b2806e814b 0x1ba059c3510465 0xdac03740b586de 0x2ee1b8806e816f)) (q (w 0x1ba063c36900dd 0xd6c03740cd877e 0x346078806e819f 0x1ba069c13500dd) (w 0xccc03740d787ea 0x3be0a0806e81d3 0xcc2078c3510f35 0xd440a240f386a2))))))) (q (q (q (q (q (q (w 0x3f61a8874881ef 0x2202cc05900dd 0xa2c037400986a2 0x41e296806e8207) (w 0x73a027c04f00dd 0x55c041406f80b6 0x10614980408213 0x902085c09d07f5)) (q (w 0x11610681af008a 0x4fa087c6e7028d 0x60c0ce4113829e 0x1b54308412f88d6) (w 0xdcc17282d704da 0x105a098c3630e5a 0x51a01cc0d70072 0xa8404840cf819e))) (q (q (w 0x4d6151809081af 0x24209bc4630121 0xabc048413988ee 0x4fe16d80908277) (w 0x2420a0c2a50121 0x11f4048414388f2 0x53618b8090828b 0x2420a7c2e30121)) (q (w 0xb7404840c18182 0x57e236809082af 0x2420b0c2df0121 0xc0c0484163848a) (w 0x59e180809082cb 0x2420b4c3050121 0xab40484177848e 0x5fe14c809082fb)))) (q (q (q (w 0x2420c0c28d0121 0xb4404841858632 0x63e16a80908313 0x24205ec0bd0121) (w 0xc8c04840c5818a 0x65618d80908323 0x2420cbc31d0121 0xc2c11840918642)) (q (w 0x68618582ea8333 0x1e720d1c30b08fd 0x11c400341a7827e 0x4be0aa812e800f) (w 0x4220d4c4070bf9 0x1c098410988be 0x460ff8010800f 0x13fa098c4750105))) (q (q (w 0x5c40d641b5825a 0xb401581ef03ea 0xa630681f70052 0xae05b809d0d95) (w 0x822016c0d700e1 0xb141fd40718312 0x1d438340b78586 0x58c0c841ad8e02)) (q (w 0x6de01483bc82c7 0xba0dcc0290795 0xa4288402f8052 0x25e0148096837b) (w 0xf52014c02909f5 0x4ec1aa41c581da 0x7262388652838f 0x1c4c2df81710345))))) (q (q (q (q (w 0x20c0d1c1c9031a 0x6c21641c9811e 0x73e3ab861e839b 0x2f605e80c5006d) (w 0x112062c2070341 0xf4c01d800503a6 0x37c09381010682 0x153c26386a7072e)) (q (w 0x103401985650ab6 0xd04082819e800b 0x132c353810d00a2 0x7ac26a8089002a) (w 0x4a41cb80b90956 0x704058403b81be 0x7a4080404581ce 0x15942ad84c70d4e))) (q (q (w 0x40626e83908113 0x1dfa082c7c701d1 0x96a086c37302b6 0x61422d41298cb2) (w 0x60c08b811b025e 0x61609f843c825f 0x67e28386a70ad1 0xe6c1ca80db0051)) (q (w 0x36e23d81068053 0x6860e0824b03b9 0x6420e0c17707b1 0x78a0e9c0d702ee) (w 0x76e0e187370a1a 0x77609d879906a9 0x18ba0efc0310a61 0x5d403a85d100d2)))) (q (q (q (w 0x23400f829d0292 0xc402a81df0116 0x7e0a8868700da 0x40a018c1510391) (w 0x15405640698dce 0x1b4391803500d2 0x7c00086510d3a 0x40a00fc1510d0e)) (q (w 0x5443464035811e 0x21c1ed864c80ab 0x1c8c0a581190dce 0x3c40ed406981aa) (w 0x1941ed864d010e 0x18bc02a80d500d2 0x195c34b86ed0276 0x188401a86070346))) (q (q (w 0x5440188641008e 0xd605b82c68063 0x11e0a280bd0339 0x1aac22d84330331) (w 0x46c0a340558306 0x19c22d84310166 0xe407740678306 0x142201cc107010e)) (q (w 0xd0c13a4069854e 0x4dc0c2805b01ee 0xda036c3fb027e 0xc9c17f4087814e) (w 0x1ea2046c33b08a2 0x60413840a7826e 0x13cc38440ad84a6 0x2f609a841a816f)))))) (q (q (q (q (w 0x1132077c32d0389 0x3c609080ed0252 0x51a057c0af03e1 0x66410380b30dea) (w 0x60c0338453015e 0x1ad207bc46b02aa 0x149c2a5830f04e6 0x1e5c39a41038472)) (q (w 0x40e215854b0206 0x41e290814f0b59 0x366083816101b1 0x41e05c812d0e29) (w 0x46632080010bc1 0xd4a090c18f01b1 0x322077c35901de 0x128a064c2c90876))) (q (q (w 0xcc00641298272 0x66c08f80c8801b 0x15942b18655082a 0x15c408d86e68067) (w 0xfc40d4407d80fa 0x11641d782ed06ae 0x1d72064c1c30ec6 0x33c03d411b8012)) (q (w 0x49203dc42b0306 0x39434640cf802e 0x106c09d803c824b 0xc209cc409017a) (w 0x152018c4090002 0x19e03380f7015e 0x60c02a80af08b5 0x2160aa808480ab)))) (q (q (w 0x15402c83c5021d 0x2140c181550396 0x8c141841a80ab 0xf14373402382aa) (w 0x56406d84670046 0x4bc023402383f2 0x1c8c0fc802300aa 0x60c2338159045a)) (w 0x47 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8523808833),(1,5704785945),(2,36574359983906217662251049),(3,77380587629366377950388350),(4,16711327847),(5,544994935452770345),(6,4464621033075522412585),(7,1324114368627269666),(8,72846414752968926645887181),(12,34156213151728085561057297),(14,17114505373),(15,10671562817),(16,1333127618886967334),(17,1148554810351952048),(19,1053962173867958469),(20,32946955232161787170308100),(21,1062975420436652134),(22,125908377215072),(23,1823983139865886726),(24,139654688088129),(25,7647094891083120497178720818700320),(26,9224389972431117967570),(27,11678236816),(28,9445881520549642543206),(29,2292162378420124876147123833479174),(30,1144030863786180673),(31,1572928),(32,968391030222299284),(34,1071980962973802535),(36,14093884491596093202491),(38,140754200223897),(39,1153061708514156646),(40,13135432915899916877860),(43,138546988916801),(51,5192928283219350844513177071050849),(52,1121522215592468628),(54,77078356178950925845323872),(55,130306423800013),(56,1053963823135424608),(57,1148557009375559900),(58,1040449),(59,136905372770497),(60,16106659889),(61,9408979016403654213734),(62,1153061704890253415),(63,10884146518071693852718),(64,1261042532360593428),(65,1153058409173942374),(67,95668317380752),(68,62644250816882361441922880426691862564),(70,906279707803923528736559366190),(71,1253479),(72,9445732883617782431840),(73,132506789388390),(74,1581096),(75,14462540113055049785350),(77,14362927207),(78,15369789542),(79,140203907735654),(80,1071984269831225446),(81,1044959371652808806),(82,1071984269830963302),(83,9408979014205973307488),(84,16979820602),(85,900805694293991495),(86,990910129816895584),(88,1071980969417031782),(89,1080995317913337959),(90,132506789159014),(91,279807092827433378072276271129),(93,136904835670118),(94,1153058408100200544),(96,88521223381088),(97,4464575992130372706340),(98,8670965126723062169697),(99,136904835899494),(100,255938169573077139147233386898917200998282724123418672),(101,11807055703650268094505),(102,132507192090726),(103,1333088032106160145),(104,11745419366),(105,1148557009375182950),(107,119311307448416),(108,128657693294688),(109,1121528811319918694),(110,89471357796391453502808072),(112,84120760229929),(116,1085496716101468262),(119,32702415028987023324860419913770432984772627267590),(120,31132533372477877369774105),(121,117658214129767),(122,40),(126,1080995318114664551),(128,545000430460280864),(129,68460434711207591045210209553370972201),(130,4888642606144809415371306352058404),(131,34155733486834876093374489),(132,9408979025202162901094),(133,137454323122278),(134,1148554810352246937),(137,12953354388),(138,1333126515751460900),(140,1144039662563557476),(141,16711975015),(144,128657692794976),(146,15302328473),(148,9335178533710396620896),(149,1441187617638129681),(152,9335174023511283269734),(153,9408924973208125767857),(154,136903762026592),(155,141304359002208),(156,9445877016946189008961),(157,136903761535072),(158,175938772410400),(160,119311307055200),(161,141303956250720),(162,141303418986592),(166,122610379333728),(171,121510330343520),(175,141304358903904),(177,77380144776890474221011040),(178,140202699579488),(179,140202699612256),(180,140202699120736),(187,132505178546272),(190,119310501748832),(191,119311441272928),(194,9445872513899808071776),(196,121510733455456),(197,11807249373823246868516),(199,121510732996704),(200,9445723876418527690848),(202,9445732885817342951520),(203,9445732885817342558304),(207,15385071001765033975876),(208,6937128842448873234205247974129751),(209,1157564758922084417),(211,139103052759124),(214,2072827),(215,11953868503918762827780),(216,1603340847750127651),(217,11953940565911115702276),(218,36574175336301700571234329),(219,1783450743219552262),(220,1751925545827958790),(222,14610114065644726198278),(224,77380144857966264442232928),(227,140754199715936),(229,14362935495),(230,10920927395334955802649),(231,1736788),(233,77380144776888824685133920),(238,140204443902048),(240,2080894),(241,13134545706773861965860),(243,977366891315003476),(253,2064448),(257,66524816064560),(258,544997681681383465),(260,15705260236),(264,911225422852347120575190532112),(267,1333091880732401669),(271,9224403481030506987717),(300,12618036868861838139465),(304,13134536690778379681813),(318,11807249373825662984233),(372,15705284821),(383,13503584176538450182190),(387,1144046262788374702),(404,195720251220009),(419,1333121018260430856),(426,140754200232089),(460,1441205211434917913),(475,11806353092076257017881),(476,1121523864859893944),(491,544986138285875268),(493,34155881083312061513474084),(517,31133566511757491043901476),(539,16979787800),(550,1441187618846269481),(567,544994935452770340),(576,1751936541212590084),(579,1787965338231554052),(582,3481969),(585,4381456082568430915963916080717860),(586,3547417),(589,9924726655810712150020),(590,3514697),(592,1245208),(594,3449161),(595,140754200363161),(597,1441205211434975257),(599,3449113),(604,3252519),(608,3449129),(609,3088681),(611,3547433),(613,3416365),(623,3219781),(626,3252549),(636,1603340847884836905),(643,3416405),(647,3383639),(651,99136086609449551411879961),(656,138554170360012),(666,4464643547225368592420),(669,25233924183),(672,12349243429),(693,16711975065),(700,12138786289223351869448),(726,128657491853468),(773,1117021365079736440),(810,3547457),(811,17181909224),(813,66524815949856),(814,732935765678293518866658271240),(818,3383655),(819,1360025),(820,140754200207513),(822,120960776315028),(824,1121528812662235320),(825,16712007896),(826,16779067605),(827,3383679),(829,12349284415),(831,9298280530413041139796),(833,1153058409979617464),(837,1153058408234655928),(838,12349374617),(843,17181909208),(849,11806425167262682259481),(850,990912329042010260),(851,3416421),(856,187),(859,4464643516984772050980),(864,1603406268692201508),(877,1144000071621664827),(878,2398292919958219440136),(880,136903761911961),(885,10330505466592283009044),(886,1153058408234418329),(888,1441214007527940128),(897,1337628469735489572),(899,2072640),(905,141303955308640),(908,2398292924906760044552),(909,2433145),(912,96724986870360038816686116),(917,990910129817329812),(924,2031736),(936,1148557009912266936),(940,16980574328),(952,32644723813301223768604740),(956,1523770),(957,12101528030949210136584),(959,1148554810352271544),(967,11007107220),(981,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x4ec0ea830d0815 0x70c249824d04b2 0x1274297850f0356 0x11e06f81e30a6e) (w 0x5643bf81330045 0x1674001861e8047 0x1c08d803880ab 0xc0e78467087e)) (q (w 0x1e011803f086e 0x119c027815300f9 0x8c00e81728073 0x1c02a8039000e) (w 0x18b2003c023007e 0x434092401d809a 0x18fa003c00702b6 0xfc0ad804702de))) (q (q (w 0x72011c0070062 0xc401f802302de 0x5bc302401d800e 0xac40e7803f003a) (w 0x1c1aa86690062 0x8e018803e803b 0x76003801d08f6 0x1c01f80010ba1)) (q (w 0x7404a8409003a 0x740ae80da803b 0x1dc00ec0070046 0x40d184a68063) (w 0x741b98031007e 0x1baa00ec0070812 0x19425784c10cba 0xe6409186dd09ae)))) (q (q (q (w 0x102400085d10036 0xf433886070172 0x42cf86830286 0xc6003801d0812) (w 0x135c26081cd0ba1 0xf433886070b3e 0xc408c8001003a 0xc60038409031a)) (q (w 0xe6400381430271 0x1024000801d0b3e 0x42e88031000e 0x44a003c0070812) (w 0x36c19b800901ca 0x1c1a004c007007e 0x1a0c31f401d800e 0xfc004847b003a))) (q (q (w 0x16ea003c153000e 0x1c03340098826 0x169200ec46b02a6 0x11d422f85bf0002) (w 0x1692018c5bd0812 0xf6000803982de 0x1c1a023c5bd0812 0x16140b587790076)) (q (w 0x1c2dc857b0cd2 0x20c2da85bd0b42 0x54c01880bd04be 0xc03d85a48077) (w 0x106402385bf0b0a 0xc401d85af0b7a 0xf6c383404782a6 0x16e406f8047038e))))) (q (q (q (q (w 0x20c2da85a1000e 0xc420c80bb0b52 0x16f401d85af02a6 0x82c062843c8077) (w 0x6407780fd0166 0xbb422a83af023a 0x3cc05582590192 0x19942c286ed0b62)) (q (w 0x4b408180030a1e 0xec01885a70af6 0x16f40a9842b0b42 0x1c2dc823903a2) (w 0x662de803904be 0x16943bd812d0af1 0x16142d8801d0036 0x642d781e70d16))) (q (q (w 0xec01884090472 0x1d4400385b90b42 0xe200cc5bd02a6 0x762c285af0006) (w 0x642d482b1054e 0x662de81530ea2 0x6405e813b0039 0xc42de81530ea2)) (q (w 0x6401e85be8033 0x1a3200cc5bd0812 0x48c390815101aa 0x104c2b284c70caa) (w 0x16140a880190b76 0x16f42d087070006 0x3ec02d8540803b 0x131c00e85af01ce)))) (q (q (q (w 0x642dd84130aca 0xc62d285a10246 0x48c00c82030b75 0x5d401881468073) (w 0xc62d085a50072 0x7cc1bf81af0119 0x84401682ff0b6a 0x37400d80150b52)) (q (w 0x137c25c85470a02 0x25c0de802f0372 0x5442c284ab0256 0x64c226817b02f2) (w 0x742d7857b0de2 0x1a9c2b284c70caa 0x104c2b0848d0ab6 0x168409680190b76))) (q (q (w 0x168c0b585bc805b 0xc42d285b9005a 0x34c36d85a2805b 0xe40ba85bd02d6) (w 0xb62d0802d0b4a 0x1b2017c1370309 0xe8c2d68255035a 0x742d7802f014e)) (q (w 0x2a2017c02d035a 0x104c2ac86770092 0x4a42dc802f0b7e 0x642dd81ad034e) (w 0x16f42d2802d003a 0x12a40298080805f 0x85c2438481036e 0x23c2c280cf076e)))))) (q (q (q (q (q (w 0x35407d80ed01d6 0xbc00e85a70af6 0x159426384950caa 0xb400c85bb0826) (w 0xc62d285a10246 0xc43c783990b09 0x159432a802f0b42 0x642dd85a50826)) (q (w 0xbe00e85af00b6 0xc61c780730b79 0x16e2004c0190011 0xbc2da83970062) (w 0xe627c85a08063 0x1a9c2de81a70062 0xb400e80090ab6 0xb201dc02f0b6a))) (q (q (w 0x242ad86a70072 0xca016c02f0b6a 0x3842d040338172 0xba41e080330b0a) (w 0xe3c1cb85b90062 0x16f400e85af005a 0x642dd803b0012 0x662d2802f0b6a)) (q (w 0x159432a80cb0b41 0x642df80090b7a 0x262de816f0b4a 0xca40d8807f001d) (w 0x131c3538021022a 0xe5c06f85650ab6 0x5b4004400f8826 0x2200ec0230033)))) (q (q (q (w 0x55c004402182e2 0xb602f80088047 0x22017c0c10011 0x37c061403180c6) (w 0xa607180288067 0x51c0a480d1010d 0xee02a85e88073 0x82201ec1210011)) (q (w 0x5940f04047873e 0x1360af81e08093 0x42027c3ff0201 0x1c0c07d40118402) (w 0x1660b381e080a7 0x17e1e882390c09 0x72031c1dd0039 0x10c40f0401d8212))) (q (q (w 0x19e21981e080cb 0x782036c44b03c1 0x27c0f04073889e 0x1ee0c381e080ef) (w 0x78203ec16903c1 0x10fc183407f88aa 0x20e04c80088103 0x2202ec05d0011)) (q (w 0x63c0044085817e 0xb401182768013 0x21e0c486a4805b 0x702046c1c303ad) (w 0x1941044095816a 0x2d40f6409780ce 0xe2433a409982ee 0x13403f409f870e))))) (q (q (q (q (w 0xe140048208814f 0x88c03840098446 0x2a6111820880e3 0x18fa038c09f00e1) (w 0x24053400b8016 0x193a04fc2c1057e 0x1fa053c021000e 0xfa43b840ab8092)) (q (w 0x67c2ad841107ce 0x181431f861f0356 0x29c164838f015f 0x822038c02100e2) (w 0x88c038839f013e 0xafc160807e80e3 0x11e1118046813f 0xe3c05a800b0b9d))) (q (q (w 0x29c010804700e2 0x18fc06f80528167 0x2640d2838f0042 0x53403e80370086) (w 0x29403f80e7022e 0xf8408f83870712 0x2c0388177009a 0x29c010838f01ea)) (q (w 0x27c02380a90166 0x73a004c009009a 0x1d40fd400b8006 0x24023c0210087) (w 0x19c03280d88013 0x6ac1eb862d0156 0xb2402680950c0a 0x187c003864f0012)))) (q (q (q (w 0x982029c0210046 0x994135824f0052 0x10442ad85070d4e 0x25430280af0356) (w 0xff403a85e9028a 0x160c00482c900a6 0x1c32783370be6 0x2601080230c3e)) (q (w 0x2600480cd0079 0x193c09180890821 0x37c0bb8021000e 0x1c32783ff03f6) (w 0xa601085cf064e 0xbc02680490121 0x642f4803b00ea 0x5dc01080290136))) (q (q (w 0xea014c00904be 0xa40be803d8032 0x19b2014c02104be 0x14e06b80310046) (w 0x1c601880230e55 0x6c20884c3068d 0xdc03d803880fb 0x1c4c34b4037810a)) (q (w 0x8431f4039826a 0x1fe11c80b680f7 0x1ce2042c163037d 0x3c006406380c6) (w 0x192c1cb846f00f6 0x1ec06f80630bd2 0x1004082400d8042 0x16431681cb0a42))))))) (q (q (q (q (q (q (w 0x840cb81630092 0x1b04058400f809a 0x1adc2ad80e70d4e 0x18b40e584010822) (w 0x2403b800f02fe 0x37c30280330356 0xa40c840098042 0x134004817d02ee)) (q (w 0xb40e980848013 0x240e780230282 0x8402685e90246 0x18c017807b001a) (w 0xe4327400981ea 0x2401f802100aa 0x1f42008628801b 0x3e09180df036a))) (q (q (w 0x2b400780210c09 0xc0e780230062 0x18b42008004801f 0x3c03880210c96) (w 0x342508003039e 0x1601f800900f6 0xbb429a81a101d1 0x9dc0ca81a5004e)) (q (w 0x35c0bb850f010e 0x1adc302855901ce 0x18b4200807d0822 0x840268031015a) (w 0xc0e78023000a 0x3401f81230942 0x3d4004807b01be 0x26032860a800b)))) (q (q (q (w 0x193a002c0190009 0x3e01d800d8ad6 0x131c01d815104f9 0x3c20985650caa) (w 0x3e07a85e900f6 0x62a006c00d0b39 0x14ec2b28655098e 0x1e3c02080d50c5a)) (q (w 0x1674030800d02a2 0x3607a85e9001e 0xd04028849b0049 0x5426586a70222) (w 0x1a8c38c84d5002e 0x1c325839700fe 0x37c09180b90006 0x3c32d864e801f))) (q (q (w 0x1405c807b0246 0x8407a800d0bd2 0x1c32540058032 0x19c004400d8c9e) (w 0x1403a803e8013 0x401f40058032 0x3e19b80048003 0x145c1d7804501fd)) (q (w 0x274302805f0036 0xd200ac005024e 0x19c02c818904aa 0x4404b8674802f) (w 0x46002809d0126 0x6ca012c1bb0009 0x1eac002400f801e 0xa610f8004804f))))) (q (q (q (q (w 0x12016c0c70009 0x4c4002402f813a 0x7600e80048067 0x12015c02b0009) (w 0x42c002403580d2 0x3441c68080800b 0x10601780a30142 0x1403783890759)) (q (w 0x9a015c02b04ae 0x95c002827500ca 0xbc00b80310046 0x54433d8204802f) (w 0x17a402b864e804f 0x123400a8016808b 0x158c2b084c7093a 0x193c2ce84130aca))) (q (q (w 0x44015864b0b9e 0x192c2e78027008a 0x193c2f480450022 0x10403640118032) (w 0x95c1dc83fb0142 0x1c01681530cae 0x12008c02f0022 0x4600881ad04ae)) (q (w 0x1c6c07c4015807a 0xdc073808b0026 0x7c091866700d6 0x6407a80d50bd2) (w 0x540a8805d0f1e 0x193c009c0210086 0x522009c0130eb2 0x1b403980050096)))) (q (q (q (w 0x400a86e10142 0x54c33986570032 0x4c0168409005e 0x40aa80328003) (w 0xc21b40058026 0x1401f8003839e 0x440098001003a 0x160c482c68003)) (q (w 0xfa008c08f0001 0x13c07a40138032 0x5600080130172 0x159432a813d0025) (w 0x5425040178826 0x764106800e802b 0x12742728217011a 0x15942b181bd098e))) (q (q (w 0x160c00b841301e2 0x6c00981230386 0x2b431685cf0002 0x8c35886050bae) (w 0x97c018801500a6 0xea007c4a10042 0x3c009800b086e 0x5639c800f8032)) (q (w 0xb24252877b0cfd 0x2e40cd810709ae 0x181400082390036 0xd407a8079001a) (w 0x97c00780310042 0x128400a80070026 0xec00980030003 0x12000c0190002)))))) (q (w 0x19c12a80590106 0xa2001c001008e 0x11c13a80250012 0x8c0018257001e) (w 0x11c01c805b0002 0x2c25040018002 0x880010026 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h44 h52 h58 h62 h64 h73 h84 h90 h91 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R u101 Z1892 101),(R u57 Z3002 57),Z4109⟩,⟨(R (R Z569 u28 28) u44 44),Z2198,Z3317,(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z996 u28 28) u52 52),Z2411,Z3689,(R (R Z996 u28 28) u52 52)⟩,⟨Z1568,(R u37 Z2710 37),Z3931,Z1568⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R u101 Z1938 101),Z3105,Z4139⟩,⟨(R u7 Z713 7),Z2260,Z3385,(R u7 Z713 7)⟩,⟨Z1187,Z2486,Z3754,Z1187⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2781,(R (R Z3960 u14 14) u84 84),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z365 71),Z2033,(R Z3232 u64 64),Z4157⟩,⟨Z797,(R u101 Z2310 101),Z3510,Z797⟩,⟨(R u91 Z1372 91),(R (R Z2567 u52 52) u58 58),Z3791,(R u91 Z1372 91)⟩,⟨Z1765,Z2834,(R Z3983 u84 84),Z1765⟩⟩,⟨⟨(R u90 Z482 90),Z2126,Z3292,(R u90 Z482 90)⟩,⟨Z880,Z2370,Z3632,Z880⟩,⟨Z1461,(R Z2644 u123 123),Z3862,Z1461⟩,⟨Z1853,Z2910,Z4073,Z1853⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3052,Z4116⟩,⟨Z579,(R Z2220 u123 123),Z3322,Z579⟩,⟨(R Z1049 u5 5),Z2432,Z3712,(R Z1049 u5 5)⟩,⟨(R u91 Z1598 91),(R u101 Z2734 101),Z3944,(R u91 Z1598 91)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z3124 57),Z4143⟩,⟨(R u71 Z739 71),Z2265,Z3412,(R u71 Z739 71)⟩,⟨(R u22 Z1197 22),(R u57 Z2493 57),Z3760,(R u22 Z1197 22)⟩,⟨Z1724,Z2793,(R Z3968 u14 14),Z1724⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z2057,(R Z3236 u64 64),Z4161⟩,⟨Z808,Z2329,Z3519,Z808⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2583,Z3825,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z1799,Z2855,(R Z3992 u84 84),Z1799⟩⟩,⟨⟨(R (R Z519 u9 9) u27 27),(R (R Z2141 u44 44) u58 58),Z3296,(R (R Z519 u9 9) u27 27)⟩,⟨Z918,Z2374,Z3645,Z918⟩,⟨(R u94 (R u90 Z1532 90) 94),Z2675,Z3868,(R u94 (R u90 Z1532 90) 94)⟩,⟨Z1866,(R u57 Z2921 57),(R Z4077 u62 62),Z1866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 Z1908 37),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z4131⟩,⟨Z597,Z2252,Z3335,Z597⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z2458 u44 44) u64 64),Z3718,(R (R u22 Z1102 22) u30 30)⟩,⟨(R (R Z1627 u28 28) u30 30),Z2754,Z3949,(R (R Z1627 u28 28) u30 30)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z3142 121),Z4147⟩,⟨(R u71 Z751 71),Z2269,Z3436,(R u71 Z751 71)⟩,⟨Z1202,(R u121 Z2519 121),Z3776,Z1202⟩,⟨Z1735,Z2807,(R Z3972 u14 14),Z1735⟩⟩,⟨⟨Z455,(R u57 Z2076 57),Z3247,Z4166⟩,⟨(R u1 Z823 1),Z2356,Z3613,(R u1 Z823 1)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z2594,Z3829,(R u91 (R u90 Z1423 90) 91)⟩,⟨Z1818,(R (R Z2884 u52 52) u64 64),(R Z3998 u84 84),Z1818⟩⟩,⟨⟨(R u91 (R u73 Z531 73) 91),(R Z2166 u122 122),Z3301,(R u91 (R u73 Z531 73) 91)⟩,⟨(R u91 Z961 91),Z2385,Z3656,(R u91 Z961 91)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z2681,Z3883,(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u37 Z1875 37),(R u57 Z2926 57),Z4095,(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨Z160,(R u101 Z1932 101),(R (R Z3100 u122 122) u123 123),Z4135⟩,⟨(R u73 Z632 73),Z2256,Z3373,(R u73 Z632 73)⟩,⟨(R u71 Z1172 71),Z2468,Z3724,(R u71 Z1172 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R u22 Z2769 22),Z3956,(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z2028,(R u94 Z3199 94),Z4152⟩,⟨Z777,(R u37 Z2278 37),Z3501,Z777⟩,⟨(R u57 Z1253 57),Z2560,Z3783,(R u57 Z1253 57)⟩,⟨Z1752,Z2815,(R Z3976 u14 14),Z1752⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),(R u121 Z2102 121),(R Z3260 u123 123),(R u90 (R u73 Z472 73) 90)⟩,⟨Z868,Z2362,Z3617,Z868⟩,⟨(R u90 Z1433 90),(R Z2619 u52 52),Z3858,(R u90 Z1433 90)⟩,⟨(R (R Z1843 u44 44) u52 52),Z2906,Z4067,(R (R Z1843 u44 44) u52 52)⟩⟩,⟨⟨Z547,Z2170,Z3307,Z547⟩,⟨(R Z991 u28 28),Z2394,Z3663,(R Z991 u28 28)⟩,⟨Z1556,Z2690,Z3895,Z1556⟩,⟨(R u37 Z1885 37),(R u121 Z2942 121),Z4105,(R u37 Z1885 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u101 Z1895 101),(R u57 Z3010 57),Z4110⟩,⟨(R (R Z570 u28 28) u44 44),Z2203,Z3318,(R (R Z570 u28 28) u44 44)⟩,⟨(R u22 Z1025 22),Z2414,Z3691,(R u22 Z1025 22)⟩,⟨(R u91 Z1586 91),(R u37 Z2716 37),(R Z3935 u62 62),(R u91 Z1586 91)⟩⟩,⟨⟨Z247,(R u101 Z1939 101),(R u57 Z3116 57),Z4140⟩,⟨(R u7 Z722 7),Z2261,Z3386,(R u7 Z722 7)⟩,⟨(R u22 Z1193 22),Z2487,Z3756,(R u22 Z1193 22)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2784,(R Z3964 u14 14),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u71 Z366 71),Z2035,(R Z3233 u64 64),Z4158⟩,⟨Z799,(R u101 Z2320 101),Z3512,Z799⟩,⟨(R u91 Z1373 91),Z2573,Z3811,(R u91 Z1373 91)⟩,⟨Z1773,Z2837,(R Z3984 u84 84),Z1773⟩⟩,⟨⟨(R u90 Z485 90),Z2135,Z3293,(R u90 Z485 90)⟩,⟨(R u22 Z883 22),Z2371,Z3633,(R u22 Z883 22)⟩,⟨(R Z1469 u30 30),(R Z2645 u123 123),Z3863,(R Z1469 u30 30)⟩,⟨Z1854,Z2911,Z4074,Z1854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1905,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z4127⟩,⟨Z593,(R Z2221 u123 123),Z3324,Z593⟩,⟨(R (R u22 Z1097 22) u30 30),Z2435,Z3713,(R (R u22 Z1097 22) u30 30)⟩,⟨Z1603,(R u101 Z2738 101),Z3945,Z1603⟩⟩,⟨⟨(R u7 Z315 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z3132 121),Z4144⟩,⟨(R u71 Z745 71),Z2266,Z3427,(R u71 Z745 71)⟩,⟨Z1199,(R u57 Z2497 57),Z3762,Z1199⟩,⟨Z1726,Z2796,(R Z3969 u14 14),Z1726⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z2064,Z3239,(R Z4163 u62 62)⟩,⟨Z810,Z2330,Z3528,Z810⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z2588 u122 122),Z3826,(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R (R Z1813 u67 67) u97 97),Z2856,(R Z3994 u84 84),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨(R u91 (R u73 Z522 73) 91),(R (R Z2143 u44 44) u58 58),Z3297,(R u91 (R u73 Z522 73) 91)⟩,⟨Z921,Z2377,Z3652,Z921⟩,⟨(R u94 (R u90 Z1533 90) 94),Z2676,Z3875,(R u94 (R u90 Z1533 90) 94)⟩,⟨Z1869,(R u57 Z2922 57),Z4078,Z1869⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z1910 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4132⟩,⟨Z615,Z2253,Z3337,Z615⟩,⟨(R u7 Z1139 7),(R (R Z2460 u44 44) u64 64),Z3719,(R u7 Z1139 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u22 Z2757 22),Z3952,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z3143 121),Z4148⟩,⟨Z758,Z2271,Z3437,Z758⟩,⟨Z1217,(R u121 Z2525 121),Z3778,Z1217⟩,⟨Z1737,Z2808,(R Z3973 u14 14),Z1737⟩⟩,⟨⟨(R (R (R Z465 u9 9) u14 14) u26 26),(R u121 Z2093 121),Z3251,(R Z4167 u62 62)⟩,⟨(R u1 Z830 1),Z2358,Z3614,(R u1 Z830 1)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z2615 u52 52),Z3830,(R u91 (R u90 Z1424 90) 91)⟩,⟨Z1831,(R (R Z2885 u52 52) u64 64),Z4050,Z1831⟩⟩,⟨⟨(R u91 (R u73 Z535 73) 91),(R Z2167 u122 122),Z3302,(R u91 (R u73 Z535 73) 91)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2388,Z3658,(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z2684,Z3884,(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u37 Z1876 37),(R u57 Z2928 57),(R Z4099 u62 62),(R u37 Z1876 37)⟩⟩⟩,⟨⟨⟨Z161,(R u101 Z1934 101),(R (R Z3101 u122 122) u123 123),Z4136⟩,⟨(R u94 Z681 94),Z2257,Z3375,(R u94 Z681 94)⟩,⟨(R u71 Z1174 71),Z2482,Z3741,(R u71 Z1174 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u22 Z2772 22),Z3957,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z2029,(R u94 Z3200 94),Z4153⟩,⟨Z788,(R u37 Z2291 37),Z3506,Z788⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z2562 u52 52) u58 58),Z3784,(R u94 (R u90 Z1325 90) 94)⟩,⟨Z1755,Z2829,(R Z3977 u14 14),Z1755⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),(R u121 (R u73 Z2106 73) 121),(R Z3262 u123 123),(R u90 (R u73 Z476 73) 90)⟩,⟨(R u22 Z871 22),Z2367,Z3618,(R u22 Z871 22)⟩,⟨(R u90 Z1436 90),Z2627,Z3859,(R u90 Z1436 90)⟩,⟨(R (R Z1844 u44 44) u52 52),Z2907,Z4069,(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨Z548,(R Z2191 u44 44),Z3308,Z548⟩,⟨(R (R Z992 u28 28) u52 52),Z2401,Z3665,(R (R Z992 u28 28) u52 52)⟩,⟨Z1557,(R Z2696 u84 84),(R Z3897 u14 14),Z1557⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4106,(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u101 Z1896 101),(R u57 Z3011 57),(R Z4112 u62 62)⟩,⟨(R (R Z571 u28 28) u44 44),Z2205,Z3319,(R (R Z571 u28 28) u44 44)⟩,⟨(R u22 Z1028 22),Z2418,Z3696,(R u22 Z1028 22)⟩,⟨(R u91 Z1592 91),(R u101 Z2729 101),(R Z3939 u14 14),(R u91 Z1592 91)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u37 (R u7 Z1962 7) 37),(R u57 Z3117 57),Z4141⟩,⟨(R u7 Z725 7),Z2262,Z3388,(R u7 Z725 7)⟩,⟨(R u22 Z1194 22),Z2488,Z3757,(R u22 Z1194 22)⟩,⟨Z1712,Z2790,(R Z3965 u14 14),Z1712⟩⟩,⟨⟨Z386,Z2051,(R Z3234 u64 64),Z4159⟩,⟨Z804,(R u101 Z2322 101),Z3514,Z804⟩,⟨(R u91 Z1375 91),Z2577,Z3823,(R u91 Z1375 91)⟩,⟨Z1787,Z2841,(R Z3990 u84 84),Z1787⟩⟩,⟨⟨Z493,(R (R Z2138 u44 44) u58 58),Z3294,Z493⟩,⟨(R (R (R (R Z913 u66 66) u81 81) u84 84) u86 86),Z2372,Z3635,(R (R (R (R Z913 u66 66) u81 81) u84 84) u86 86)⟩,⟨(R Z1470 u30 30),(R Z2646 u123 123),Z3864,(R Z1470 u30 30)⟩,⟨Z1859,(R u57 Z2919 57),Z4075,Z1859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z1906 37),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z4128 u62 62)⟩,⟨Z595,Z2250,Z3327,Z595⟩,⟨(R (R u22 Z1098 22) u30 30),Z2437,Z3715,(R (R u22 Z1098 22) u30 30)⟩,⟨Z1606,(R u101 Z2740 101),Z3946,Z1606⟩⟩,⟨⟨(R u7 Z316 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z3136 121),(R Z4145 u62 62)⟩,⟨(R u71 Z748 71),Z2267,Z3433,(R u71 Z748 71)⟩,⟨Z1200,(R u57 Z2499 57),Z3763,Z1200⟩,⟨Z1732,(R Z2803 u86 86),(R Z3970 u14 14),Z1732⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R u57 Z2067 57),Z3241,Z4164⟩,⟨(R u1 Z814 1),Z2340,Z3534,(R u1 Z814 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2589 u122 122),Z3827,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z1814 u67 67) u97 97),Z2859,(R Z3995 u84 84),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R u91 Z525 91),Z2154,Z3298,(R u91 Z525 91)⟩,⟨Z924,Z2382,Z3653,Z924⟩,⟨(R u94 (R u90 Z1538 90) 94),Z2678,Z3880,(R u94 (R u90 Z1538 90) 94)⟩,⟨Z1870,(R u57 Z2923 57),Z4079,Z1870⟩⟩⟩,⟨⟨⟨Z155,(R u37 Z1912 37),Z3095,Z4133⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z2254,Z3339,(R (R (R Z621 u5 5) u9 9) u14 14)⟩,⟨(R u7 Z1148 7),(R (R Z2461 u44 44) u64 64),Z3721,(R u7 Z1148 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u22 Z2760 22),Z3954,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z2011,(R u121 Z3144 121),Z4149⟩,⟨Z764,Z2273,Z3439,Z764⟩,⟨Z1228,(R (R Z2537 u81 81) u97 97),Z3780,Z1228⟩,⟨Z1749,Z2811,(R Z3974 u14 14),Z1749⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R u121 Z2096 121),(R Z3258 u123 123),(R u90 (R u73 Z469 73) 90)⟩,⟨Z864,Z2359,Z3615,Z864⟩,⟨(R u91 Z1427 91),(R Z2616 u52 52),Z3835,(R u91 Z1427 91)⟩,⟨(R (R Z1839 u44 44) u52 52),Z2892,Z4060,(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z538 91),(R Z2168 u122 122),Z3303,(R u91 Z538 91)⟩,⟨Z971,Z2389,Z3660,Z971⟩,⟨Z1553,Z2685,Z3885,Z1553⟩,⟨(R u37 Z1879 37),(R (R u57 Z2929 57) u58 58),Z4103,(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R u101 Z1936 101),(R (R Z3102 u122 122) u123 123),Z4137⟩,⟨(R u94 Z688 94),Z2258,Z3382,(R u94 Z688 94)⟩,⟨(R u71 Z1175 71),Z2484,Z3742,(R u71 Z1175 71)⟩,⟨Z1657,(R Z2774 u62 62),(R Z3958 u62 62),Z1657⟩⟩,⟨⟨(R u7 Z341 7),Z2030,(R Z3205 u122 122),Z4154⟩,⟨Z794,Z2299,Z3508,Z794⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z2563 u52 52) u58 58),Z3787,(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R Z1760 u66 66) u97 97),Z2832,(R (R Z3978 u14 14) u62 62),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨(R u90 Z478 90),(R u121 (R u73 Z2109 73) 121),(R Z3263 u123 123),(R u90 Z478 90)⟩,⟨(R u22 Z876 22),Z2368,Z3619,(R u22 Z876 22)⟩,⟨Z1439,(R Z2641 u123 123),Z3860,Z1439⟩,⟨Z1846,Z2908,Z4070,Z1846⟩⟩,⟨⟨Z551,(R Z2193 u44 44),Z3310,Z551⟩,⟨(R (R Z994 u28 28) u52 52),Z2404,Z3666,(R (R Z994 u28 28) u52 52)⟩,⟨Z1562,(R Z2697 u84 84),Z3915,Z1562⟩,⟨(R u101 Z1889 101),(R u57 Z3000 57),Z4107,(R u101 Z1889 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u101 Z1901 101),(R u57 Z3013 57),Z4113⟩,⟨(R (R Z572 u28 28) u44 44),(R Z2217 u123 123),Z3321,(R (R Z572 u28 28) u44 44)⟩,⟨(R u22 Z1032 22),Z2430,Z3708,(R u22 Z1032 22)⟩,⟨(R u91 Z1597 91),(R u101 Z2732 101),(R Z3940 u84 84),(R u91 Z1597 91)⟩⟩,⟨⟨Z288,(R u37 (R u7 Z1971 7) 37),(R u57 Z3118 57),Z4142⟩,⟨(R u71 Z736 71),Z2263,Z3390,(R u71 Z736 71)⟩,⟨(R u22 Z1195 22),(R u57 Z2490 57),Z3758,(R u22 Z1195 22)⟩,⟨Z1723,Z2791,(R Z3966 u14 14),Z1723⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z2054,(R Z3235 u64 64),(R Z4160 u62 62)⟩,⟨Z807,Z2325,Z3515,Z807⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2580,Z3824,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z1788,Z2843,(R Z3991 u84 84),Z1788⟩⟩,⟨⟨Z500,(R (R Z2140 u44 44) u58 58),Z3295,Z500⟩,⟨Z917,Z2373,Z3644,Z917⟩,⟨(R Z1472 u30 30),Z2674,Z3866,(R Z1472 u30 30)⟩,⟨Z1864,(R u57 Z2920 57),Z4076,Z1864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z1907 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z4129 u62 62)⟩,⟨Z596,Z2251,Z3328,Z596⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z2456 u44 44) u64 64),Z3716,(R (R u22 Z1100 22) u30 30)⟩,⟨Z1614,Z2753,Z3948,Z1614⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z3137 121),Z4146⟩,⟨(R u71 Z749 71),Z2268,Z3434,(R u71 Z749 71)⟩,⟨Z1201,(R u121 Z2516 121),Z3775,Z1201⟩,⟨Z1734,Z2806,(R Z3971 u14 14),Z1734⟩⟩,⟨⟨Z440,(R u57 Z2070 57),Z3246,(R Z4165 u62 62)⟩,⟨(R u1 Z817 1),(R (R Z2353 u14 14) u62 62),Z3589,(R u1 Z817 1)⟩,⟨(R u91 (R u90 Z1421 90) 91),(R Z2591 u122 122),Z3828,(R u91 (R u90 Z1421 90) 91)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z2881 u52 52) u64 64),(R (R Z3997 u62 62) u84 84),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R u91 Z529 91),(R Z2164 u122 122),Z3299,(R u91 Z529 91)⟩,⟨(R Z943 u27 27),Z2383,Z3654,(R Z943 u27 27)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z2679,Z3881,(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u37 Z1873 37),(R u57 Z2924 57),Z4085,(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨Z158,(R u37 Z1915 37),(R (R Z3099 u122 122) u123 123),Z4134⟩,⟨(R u73 Z626 73),Z2255,Z3372,(R u73 Z626 73)⟩,⟨(R u71 Z1161 71),Z2462,Z3722,(R u71 Z1161 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R u22 Z2766 22),Z3955,(R (R Z1630 u30 30) u64 64)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2025,(R u94 Z3188 94),(R Z4151 u62 62)⟩,⟨Z775,Z2274,Z3443,Z775⟩,⟨(R (R Z1230 u84 84) u86 86),Z2541,Z3782,(R (R Z1230 u84 84) u86 86)⟩,⟨Z1750,Z2813,(R Z3975 u14 14),Z1750⟩⟩,⟨⟨(R u73 Z470 73),(R u121 (R u73 Z2100 73) 121),(R Z3259 u123 123),(R u73 Z470 73)⟩,⟨(R u22 Z865 22),Z2361,Z3616,(R u22 Z865 22)⟩,⟨(R u91 Z1430 91),(R Z2618 u52 52),Z3854,(R u91 Z1430 91)⟩,⟨(R (R Z1842 u44 44) u52 52),Z2903,(R Z4063 u62 62),(R (R Z1842 u44 44) u52 52)⟩⟩,⟨⟨Z546,(R Z2169 u122 122),Z3304,Z546⟩,⟨Z973,Z2392,Z3661,Z973⟩,⟨Z1555,Z2687,Z3886,Z1555⟩,⟨(R u37 Z1880 37),(R u121 Z2939 121),Z4104,(R u37 Z1880 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u101 Z1937 101),(R Z3103 u123 123),(R Z4138 u62 62)⟩,⟨Z700,Z2259,Z3384,Z700⟩,⟨Z1182,Z2485,Z3746,Z1182⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2780,Z3959,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u7 Z342 7),Z2031,Z3211,(R Z4156 u62 62)⟩,⟨Z795,(R u101 Z2304 101),Z3509,Z795⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z2565 u52 52) u58 58),Z3789,(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R (R Z1761 u66 66) u97 97),Z2833,(R Z3979 u14 14),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨Z479,Z2117,Z3291,Z479⟩,⟨(R u22 Z877 22),Z2369,Z3620,(R u22 Z877 22)⟩,⟨Z1447,(R Z2642 u123 123),Z3861,Z1447⟩,⟨Z1847,Z2909,Z4071,Z1847⟩⟩,⟨⟨Z557,(R Z2194 u44 44),Z3314,Z557⟩,⟨(R (R Z995 u28 28) u52 52),Z2406,Z3670,(R (R Z995 u28 28) u52 52)⟩,⟨Z1563,(R u37 Z2703 37),Z3921,Z1563⟩,⟨(R u101 Z1891 101),(R u57 Z3001 57),Z4108,(R u101 Z1891 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
