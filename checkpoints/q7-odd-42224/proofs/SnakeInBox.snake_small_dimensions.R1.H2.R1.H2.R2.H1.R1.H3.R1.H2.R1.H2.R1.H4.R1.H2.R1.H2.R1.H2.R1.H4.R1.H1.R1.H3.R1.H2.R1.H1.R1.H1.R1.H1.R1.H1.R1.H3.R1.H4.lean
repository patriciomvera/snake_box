import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1105987) (lf 286725) (lf 286725)) (lf 102816082665643) (lf 1695943) (lf 62129856946257)) (node (node (lf 14026940557) (lf 15302230060) (lf 14026940557) (lf 14026940557)) (lf 132504104607913) (lf 136904298930377) (lf 139104127525053)) (node (node (lf 3959676955) (lf 16107044931) (lf 3959676955) (lf 3959676955)) (lf 9150449853405299277976) (lf 123710025212121) (lf 3457315)) (node (lf 11476983971) (lf 125358017413317) (lf 136905372803273) (lf 3277151))) (node (node (node (lf 319495) (lf 16912449543) (lf 319495) (lf 319495)) (lf 130304812916909) (lf 132506252353737) (lf 1085498367919587536)) (node (node (lf 3556941843) (lf 126455917625396) (lf 3556941843) (lf 3556941843)) (lf 1387137825643986964) (lf 1810525) (lf 3162371)) (node (node (lf 270367) (lf 1867855) (lf 270367) (lf 270367)) (lf 139101174472885) (lf 1892515) (lf 3244337)) (node (lf 99517413531813) (lf 12101532526851584983048) (lf 68727060930667) (lf 3211631))) (node (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 121510599237829) (lf 8523800679)) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (lf 3691307031) (lf 8389369933) (lf 3326217)) (node (node (lf 4362346527) (lf 138552693194836) (lf 4362346527) (lf 4362346527)) (lf 8523309111) (lf 13208400242012120989734) (lf 3408193)) (node (lf 100616656707747) (lf 876621) (lf 132507057823917) (lf 3424633))) (node (node (node (lf 1187975) (lf 15302197288) (lf 1187975) (lf 1187975)) (lf 35737416572945) (lf 15101272277) (lf 136904768684216)) (node (node (lf 1261025489527685128) (lf 109964048269376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107875993) (lf 12913288357382577569822) (lf 3326231)) (node (node (lf 123705863954585) (lf 139653412798566) (lf 123705863954585) (lf 123705863954585)) (lf 106115490054304) (lf 62129453998121) (lf 3195211)) (node (lf 10920940892388331913224) (lf 7315628109) (lf 62129856897071) (lf 3408255)))) (node (node (node (node (lf 1327238) (lf 1695879) (lf 1327238) (lf 1327238)) (lf 129205167022243) (lf 53331750395977) (lf 62129722499121)) (node (node (lf 11879587985) (lf 138550008840236) (lf 11879587985) (lf 11879587985)) (lf 8855301943827497320592) (lf 9150593986187708924056) (lf 139104060407996)) (node (node (lf 10404369013426501148690) (lf 13422420040) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12617998506) (lf 123709890896033) (lf 3227943)) (node (lf 24741763391523) (lf 12027736546106338197510) (lf 9150666052579048063176) (lf 3408225))) (node (node (node (lf 1368199) (lf 92369177608216) (lf 1368199) (lf 1368199)) (lf 8707655931444491223180) (lf 8265082710607389065360) (lf 1085498367650955440)) (node (node (lf 3556974613) (lf 139650057355316) (lf 3556974613) (lf 3556974613)) (lf 1387137825643986964) (lf 68725718605909) (lf 3252619)) (node (node (lf 253975) (lf 16107823216) (lf 253975) (lf 253975)) (lf 1135012671898681516) (lf 15638241477) (lf 3473717)) (node (lf 1026915284316102818) (lf 110514274869385) (lf 68727060930605) (lf 3408241))) (node (node (node (lf 900812294115631238) (lf 139648178307096) (lf 900812294115631238) (lf 900812294115631238)) (lf 1071953480082866342) (lf 990910679573102740) (lf 2039929)) (node (node (lf 10256524826167014998022) (lf 12482797626) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12349530278) (lf 123709890928845) (lf 3162383)) (node (node (lf 53330676293663) (lf 131956428636256) (lf 53330676293663) (lf 53330676293663)) (lf 8523276319) (lf 128108608413863) (lf 3522881)) (node (lf 8486285992611741450374) (lf 1794253) (lf 139104127590605) (lf 3539321))) (node (node (node (lf 1433735) (lf 138549740404776) (lf 1433735) (lf 1433735)) (lf 91882494582086001678942224) (lf 15101272265) (lf 8389615675)) (node (node (lf 101715631349911) (lf 123158187999296) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703129) (lf 15101321375) (lf 3473689)) (node (node (lf 123708011454617) (lf 138555109113976) (lf 123708011454617) (lf 123708011454617)) (lf 565315) (lf 136905372803303) (lf 3342667)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 110621361574202983892762670) (lf 11274616839)))) (node (node (node (node (lf 4630585349) (lf 15033491552) (lf 4630585349) (lf 4630585349)) (lf 26941055131661) (lf 53331750363153) (lf 13577312605488510795824)) (node (node (lf 3422724115) (lf 105565196386356) (lf 3422724115) (lf 3422724115)) (lf 3557187619) (lf 6241869851) (lf 8523800687)) (node (node (lf 6241394715) (lf 126457259802696) (lf 6241394715) (lf 6241394715)) (lf 12550750362) (lf 1013431976714764448) (lf 3457321)) (node (lf 24741763391493) (lf 44535120453641) (lf 13355992209000642732074) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 102264782405656) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 6107586579) (lf 974899)) (node (node (lf 46732801155093) (lf 109963377180726) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 68725987057749) (lf 3350935)) (node (node (lf 10805829783) (lf 16913129596) (lf 10805829783) (lf 10805829783)) (lf 8523358267) (lf 1892455) (lf 3408183)) (node (lf 56627600613411) (lf 8560262142083443769540) (lf 13429788191944845393964) (lf 3506545))) (node (node (node (lf 9887797121270329483268) (lf 102265856147496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622121) (lf 14967054487) (lf 206716307161192)) (node (node (lf 12282175639) (lf 116560715481146) (lf 12282175639) (lf 12282175639)) (lf 12282282134) (lf 1008927827197329612) (lf 3293455)) (node (node (lf 4362346513) (lf 15436906598) (lf 4362346513) (lf 4362346513)) (lf 4362477601) (lf 66528037642343) (lf 3227975)) (node (lf 26940786663433) (lf 1679437) (lf 9298240007368016167116) (lf 3391869))) (node (node (node (lf 1140957193) (lf 102266124582956) (lf 1140957193) (lf 1140957193)) (lf 132503030849705) (lf 14564270233) (lf 8255266875)) (node (node (lf 119309428007061) (lf 136352327729216) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 9371954918371161129118) (lf 3244315)) (node (lf 1008911880453030032) (lf 46734412161093) (lf 136904835915945) (lf 3391829)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 132507192058031) (lf 12080021511)))) (node (node (node (node (lf 4630814725) (lf 16107044871) (lf 4630814725) (lf 4630814725)) (lf 59926672416781) (lf 101553901283135817486237712) (lf 132507192107217)) (node (node (lf 1220629) (lf 13893009460) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 14967087323) (lf 2089198)) (node (node (lf 1279072873855795212) (lf 139651399532616) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 103916399665325) (lf 1892581) (lf 3309867)) (node (lf 10773132750418740527108) (lf 57729259970569) (lf 1958123) (lf 3359083))) (node (node (node (lf 40134926082057) (lf 10201194520) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 1531274456545771540) (lf 1666398940255895602)) (node (node (lf 117110136316053) (lf 123157516910646) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 8389402717) (lf 3514795)) (node (node (lf 14966579351) (lf 15302557780) (lf 14966579351) (lf 14966579351)) (lf 8523358255) (lf 13208400242012188368934) (lf 3277119)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 139104127639781) (lf 3252619))) (node (node (node (lf 253969) (lf 11274936360) (lf 253969) (lf 253969)) (lf 26941055115281) (lf 122060287819926) (lf 16712007864)) (node (node (lf 10330320810210796666888) (lf 136351925076026) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614297269) (lf 69825498701915) (lf 3211543)) (node (node (lf 53328528744465) (lf 17047519358) (lf 53328528744465) (lf 53328528744465)) (lf 106115557105825) (lf 66527500754985) (lf 3424585)) (node (lf 10920688686960707141640) (lf 5436448781) (lf 1957999) (lf 3506557))) (node (node (node (lf 3288604689) (lf 11543371820) (lf 3288604689) (lf 3288604689)) (lf 106114751766673) (lf 123709622493337) (lf 208915598884972)) (node (node (lf 7969822186296669536392) (lf 14227767363) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 1585320401457348640) (lf 3440925)) (node (lf 10699336765825203077155) (lf 125907840344261) (lf 132506789388457) (lf 3359067)) (node (lf 58827831877675) (lf 647239) (lf 140203773452463) (lf 12482723847))))) (node (node (node (node (node (lf 286739) (lf 13422362631) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 1827023) (lf 62129856946225)) (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (lf 132503030800529) (lf 123709622395033) (lf 16980476124)) (node (node (lf 3959644179) (lf 16643981379) (lf 3959644179) (lf 3959644179)) (lf 1531963) (lf 123710025212065) (lf 3178789)) (node (lf 1368227) (lf 125358554316997) (lf 136905372803241) (lf 3318163))) (node (node (node (lf 581639) (lf 16912539772) (lf 581639) (lf 581639)) (lf 130304812884133) (lf 123709085524113) (lf 1085498367919587504)) (node (node (lf 5704425491) (lf 131953475846196) (lf 5704425491) (lf 5704425491)) (lf 169328347856932) (lf 53332555817045) (lf 3187075)) (node (node (lf 2080595991) (lf 1867983) (lf 2080595991) (lf 2080595991)) (lf 139101174472877) (lf 1925283) (lf 3375413)) (node (lf 125905692598437) (lf 12101532530700077023240) (lf 62129722712109) (lf 3244399))) (node (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 121510599237781) (lf 8523800631)) (node (node (lf 17044108140563) (lf 138550679928886) (lf 17044108140563) (lf 17044108140563)) (lf 65424633159703) (lf 123709890978005) (lf 3178765)) (node (node (lf 6509830175) (lf 139652204838996) (lf 6509830175) (lf 6509830175)) (lf 8523309103) (lf 16040927463) (lf 3440961)) (node (lf 100617059377319) (lf 745539) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 1302673) (lf 126455112319016) (lf 1302673) (lf 1302673)) (lf 62126769446953) (lf 14564368585) (lf 8523849851)) (node (node (lf 1261025489527668744) (lf 12885549120) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614297257) (lf 15101321435) (lf 3375385)) (node (node (lf 123708011454623) (lf 136355548954736) (lf 123708011454623) (lf 123708011454623)) (lf 106115489988768) (lf 66527500509225) (lf 3244363)) (node (lf 101716168335497) (lf 7315496973) (lf 69826572574767) (lf 3539327)))) (node (node (node (node (lf 872488965) (lf 14227767303) (lf 872488965) (lf 872488965)) (lf 1053937981860438178) (lf 62127843418185) (lf 62129454063665)) (node (node (lf 14027071633) (lf 139649520484396) (lf 14027071633) (lf 14027071633)) (lf 8855301943827363070096) (lf 1794139) (lf 139104060407996)) (node (node (lf 120409073901723) (lf 116561655005256) (lf 120409073901723) (lf 120409073901723)) (lf 12617998490) (lf 123709622460577) (lf 3375401)) (node (lf 29139809902627) (lf 15503794375) (lf 8855486620552901755048) (lf 3440993))) (node (node (node (lf 1630343) (lf 94568200896536) (lf 1630343) (lf 1630343)) (lf 8707709974640019669132) (lf 8855378520966094717072) (lf 1085497268139327664)) (node (node (lf 5704458261) (lf 102266795671606) (lf 5704458261) (lf 5704458261)) (lf 169328347742228) (lf 6241869909) (lf 3285391)) (node (node (lf 6375596055) (lf 16643981391) (lf 6375596055) (lf 6375596055)) (lf 4362559543) (lf 130307766132933) (lf 3506485)) (node (lf 1026919682631049378) (lf 128107132035271) (lf 62129722466349) (lf 3441009))) (node (node (node (lf 3020038157) (lf 94569274638376) (lf 3020038157) (lf 3020038157)) (lf 1450033) (lf 120960776315028) (lf 206716307161192)) (node (node (lf 10256632915856606773254) (lf 109963645616186) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12349530262) (lf 139103322218709) (lf 3211535)) (node (node (lf 2214797329) (lf 136354475212896) (lf 2214797329) (lf 2214797329)) (lf 11732696719620588290078) (lf 15503777959) (lf 3547567)) (node (lf 8486322024707362447494) (lf 1925325) (lf 139104127590573) (lf 3187075))) (node (node (node (lf 1433759) (lf 139649252048936) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 16711950553) (lf 8523833451)) (node (node (lf 119307280507017) (lf 15302393920) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184565) (lf 140202833862815) (lf 3490073)) (node (node (lf 123708011454609) (lf 139654620758136) (lf 123708011454609) (lf 123708011454609)) (lf 581699) (lf 132506789404873) (lf 3178833)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 140203907735787) (lf 11275395112)))) (node (node (node (node (lf 2483134469) (lf 1867783) (lf 2483134469) (lf 2483134469)) (lf 59926403964965) (lf 62127843385361) (lf 13577312605488242360368)) (node (node (lf 5570207763) (lf 12080144436) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 6376087579) (lf 8523800671)) (node (node (lf 1279039888104259596) (lf 131954818023496) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 106115557187765) (lf 1013431976714698912) (lf 3506473)) (node (lf 29139809902597) (lf 57729259986953) (lf 16040960235) (lf 3539297))) (node (node (node (lf 40133852209157) (lf 105563317338136) (lf 40133852209157) (lf 40133852209157)) (lf 401455) (lf 1744981) (lf 1007699)) (node (node (lf 3556941829) (lf 12214460470) (lf 3556941829) (lf 3556941829)) (lf 103366442524836) (lf 6510321749) (lf 3416479)) (node (node (lf 14966595743) (lf 17046683727) (lf 14966595743) (lf 14966595743)) (lf 4362526767) (lf 65428391780391) (lf 3506487)) (node (lf 30239724216359) (lf 7969930299079227113608) (lf 132507057873125) (lf 3539313))) (node (node (node (lf 112711552868493) (lf 105564391079976) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688745) (lf 14564253847) (lf 25233924200)) (node (node (lf 12282224791) (lf 123157785346106) (lf 12282224791) (lf 12282224791)) (lf 106115288719541) (lf 1135030266232520908) (lf 3326223)) (node (node (lf 6509830161) (lf 16107995248) (lf 6509830161) (lf 6509830161)) (lf 175926222913568) (lf 62129454243913) (lf 3260743)) (node (lf 26940786647049) (lf 5436448837) (lf 8855504637150434525356) (lf 3416479))) (node (node (node (lf 2214731785) (lf 105564659515436) (lf 2214731785) (lf 2214731785)) (lf 132504104607919) (lf 16711884953) (lf 8255135803)) (node (node (lf 6789122479188201341064) (lf 138551351017536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 1843297) (lf 3277083)) (node (lf 1335331) (lf 46734143692805) (lf 128108608430249) (lf 3424597)) (node (lf 1400875) (lf 14832738445) (lf 140203907735727) (lf 12080701492)))) (node (node (node (node (lf 1105927) (lf 16107233392) (lf 1105927) (lf 1105927)) (lf 11068532859376786292772) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 1677893651) (lf 116560312827956) (lf 1677893651) (lf 1677893651)) (lf 3959840803) (lf 14832853147) (lf 2089182)) (node (node (lf 1279072873453092876) (lf 14227767375) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 139100906021045) (lf 1925349) (lf 3391789)) (node (lf 99517145063587) (lf 57729796874249) (lf 16040943787) (lf 3391851))) (node (node (node (lf 79791760605864921497911300) (lf 116558433779736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 909359) (lf 1531270608053633044) (lf 8523817079)) (node (node (lf 12080840853) (lf 15302311990) (lf 12080840853) (lf 12080840853)) (lf 1499191) (lf 68725718556749) (lf 3547567)) (node (node (lf 999887088878043286) (lf 126458065109076) (lf 999887088878043286) (lf 999887088878043286)) (lf 8523358239) (lf 13208364209916567142438) (lf 3309887)) (node (lf 88858040197222780681601030) (lf 8560262142083443753096) (lf 139104127639725) (lf 3277175))) (node (node (node (lf 385041) (lf 13892911144) (lf 385041) (lf 385041)) (lf 62125695672361) (lf 14899937430) (lf 16711876792)) (node (node (lf 10330320810210796666888) (lf 138550948364346) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115288719529) (lf 53332690034719) (lf 3227927)) (node (node (lf 53330676293657) (lf 131956831289446) (lf 53330676293657) (lf 53330676293657)) (lf 106115288670369) (lf 57731273269289) (lf 3457353)) (node (lf 10920940892388331929636) (lf 6241755205) (lf 62129856929895) (lf 3539325))) (node (node (node (lf 5436088337) (lf 13892943916) (lf 5436088337) (lf 5436088337)) (lf 132504104607917) (lf 136903762026697) (lf 208915598884956)) (node (node (lf 7969822190145161576584) (lf 15033172035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084382990303170461848) (lf 12986944728738600452128) (lf 3490077)) (node (lf 11208532131) (lf 125908377215173) (lf 136904835899593) (lf 3440987)) (node (lf 10994520702001000833058) (lf 778319) (lf 8855513644349823500462) (lf 12483354682))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422878792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 1958095) (lf 62129856716849)) (node (node (lf 11879456905) (lf 131952938975276) (lf 11879456905) (lf 11879456905)) (lf 132504104607889) (lf 136904298930329) (lf 16980476092)) (node (node (lf 6107389979) (lf 16912449603) (lf 6107389979) (lf 6107389979)) (lf 3959775259) (lf 123710025113761) (lf 3326245)) (node (lf 1400995) (lf 1630279) (lf 132506789159081) (lf 3342687))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 6936768500368374268044) (lf 132505178546321) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 136351522422836) (lf 46732801122323) (lf 46732801122323)) (lf 169328347856916) (lf 68725987057755) (lf 3195139)) (node (node (lf 253979) (lf 15435874383) (lf 253979) (lf 253979)) (lf 139100905971885) (lf 128658297356450) (lf 3391797)) (node (lf 125906229469349) (lf 12101532530700077006856) (lf 68726792478765) (lf 3285391))) (node (node (node (lf 756688309946753158) (lf 136349643374616) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040452267) (lf 121510330671253) (lf 7986798647)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 11437512780695877238806) (lf 139103322218715) (lf 3195149)) (node (node (lf 35736342749209) (lf 15302656096) (lf 35736342749209) (lf 35736342749209)) (lf 8523309087) (lf 15638257831) (lf 3473729)) (node (lf 127005875314855) (lf 876611) (lf 139104396091565) (lf 3473785))) (node (node (node (lf 1433745) (lf 131952670539816) (lf 1433745) (lf 1433745)) (lf 62125695639569) (lf 16711885013) (lf 8389615723)) (node (node (lf 88520954929301) (lf 13893107776) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297241) (lf 140202833862875) (lf 3408153)) (node (node (lf 106113677861009) (lf 138554572243056) (lf 106113677861009) (lf 106113677861009)) (lf 106115221553312) (lf 132506789404901) (lf 3260747)) (node (lf 101716705222821) (lf 14027432133) (lf 110620845065368920025317422) (lf 10200743943)))) (node (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (lf 1053944579064422562) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 7674638256168252833928) (lf 100067638165556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 6376104027) (lf 139104060407996)) (node (node (lf 12483543195) (lf 123158724870216) (lf 12483543195) (lf 12483543195)) (lf 103366643761306) (lf 1013431976714764496) (lf 3408169)) (node (lf 29140078338083) (lf 1035941177416278150) (lf 1925227) (lf 3473761))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 6107603027) (lf 1007735)) (node (node (lf 29138736029701) (lf 105565330604086) (lf 29138736029701) (lf 29138736029701)) (lf 103916265447573) (lf 8389369947) (lf 3318163)) (node (node (lf 778271) (lf 16644694136) (lf 778271) (lf 778271)) (lf 4362559535) (lf 130307766132901) (lf 3522869)) (node (lf 1368103) (lf 128107668906183) (lf 68726792233005) (lf 3457393))) (node (node (node (lf 3020005381) (lf 98967321215016) (lf 3020005381) (lf 3020005381)) (lf 26941189365801) (lf 118761551593620) (lf 206716307161192)) (node (node (lf 100615985504407) (lf 12482895930) (lf 100615985504407) (lf 100615985504407)) (lf 101167352037526) (lf 139103322218701) (lf 3244303)) (node (node (lf 4362346521) (lf 138553498501216) (lf 4362346521) (lf 4362346521)) (lf 11732696716321784971294) (lf 1071984270166769830) (lf 3178821)) (node (lf 8486322024707295297670) (lf 1925339) (lf 130307497500845) (lf 3219847))) (node (node (node (lf 927837191354318982) (lf 98967589650476) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 15101272217) (lf 8523833435)) (node (node (lf 119307817394325) (lf 126456722931776) (lf 119307817394325) (lf 119307817394325)) (lf 101716973658265) (lf 17114587355) (lf 3522841)) (node (node (lf 864779649745617040) (lf 139654889193596) (lf 864779649745617040) (lf 864779649745617040)) (lf 680003) (lf 132506789404841) (lf 3244369)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 132507192090799) (lf 11543085063)))) (node (node (node (node (lf 4630618117) (lf 1867911) (lf 4630618117) (lf 4630618117)) (lf 26941055082509) (lf 62128917192721) (lf 13577312604388730732592)) (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 6107586587) (lf 14093884496544902529118)) (node (node (lf 10478164982626674442252) (lf 136352864600136) (lf 10478164982626674442252) (lf 10478164982626674442252)) (lf 106115557187757) (lf 1013431976446263456) (lf 3522857)) (node (lf 29140078338053) (lf 57729796874309) (lf 1941739) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 10201096216) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 51132995510293) (lf 1007667)) (node (node (lf 5704687637) (lf 13893025846) (lf 5704687637) (lf 5704687637)) (lf 103366442524820) (lf 68725987057741) (lf 3449251)) (node (node (lf 10671579287) (lf 17047347326) (lf 10671579287) (lf 10671579287)) (lf 4362526751) (lf 65427854647335) (lf 3359035)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 139104396091627) (lf 3359091))) (node (node (node (lf 13691388045) (lf 11274838056) (lf 13691388045) (lf 13691388045)) (lf 62126769446959) (lf 14966907031) (lf 136904835801273)) (node (node (lf 819742003801809030) (lf 15302344762) (lf 819742003801809030) (lf 819742003801809030)) (lf 101717107974313) (lf 1135028616763703500) (lf 3358995)) (node (node (lf 6510092321) (lf 16644866168) (lf 6510092321) (lf 6510092321)) (lf 106115557171377) (lf 62129454243881) (lf 3342663)) (node (lf 57727112224777) (lf 6241787981) (lf 9298240007368015970476) (lf 3441021))) (node (node (node (lf 3288473609) (lf 11543273516) (lf 3288473609) (lf 3288473609)) (lf 106114751766697) (lf 123709622493385) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 139650862661696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184553) (lf 1585320401457348688) (lf 3375389)) (node (lf 2617548835) (lf 11953832472922519257092) (lf 136905372803301) (lf 3490133)) (node (lf 32438747504683) (lf 15906480269) (lf 140203773485287) (lf 12214255623)))) (node (node (node (node (lf 73735) (lf 16643981319) (lf 73735) (lf 73735)) (lf 11068532859376786243596) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 14967070875) (lf 17114710238)) (node (node (lf 1279072873855746060) (lf 14228774996) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 139100906021037) (lf 1876131) (lf 3457325)) (node (lf 99517413499043) (lf 12101532530700077023300) (lf 1925291) (lf 3195245))) (node (node (node (lf 92919001391241) (lf 123155503644696) (lf 92919001391241) (lf 92919001391241)) (lf 11879702699) (lf 12544200348022960848916) (lf 8121147495)) (node (node (lf 14228324501) (lf 126456051843126) (lf 14228324501) (lf 14228324501)) (lf 3691405351) (lf 6241820749) (lf 3178761)) (node (node (lf 1318945) (lf 131955623329876) (lf 1318945) (lf 1318945)) (lf 3959873583) (lf 13208400238713586106406) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 630851) (lf 139104396091621) (lf 3375481))) (node (node (node (lf 385055) (lf 116559507521576) (lf 385055) (lf 385055)) (lf 35737416605713) (lf 14497136790) (lf 136904768684216)) (node (node (lf 1261025489527685140) (lf 139650460008506) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115288719513) (lf 69825498701855) (lf 3277079)) (node (node (lf 53330676293649) (lf 136354877866086) (lf 53330676293649) (lf 53330676293649)) (lf 869298094524989600) (lf 66528037642313) (lf 3490121)) (node (lf 10920940888539839889416) (lf 7315497029) (lf 69826572574827) (lf 3359103))) (node (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (lf 132503030833297) (lf 119311307448473) (lf 1711436586065690716)) (node (node (lf 7969822190145161560200) (lf 1867843) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150418326558640242840) (lf 1585320401457250336) (lf 3522845)) (node (lf 11476967587) (lf 125908377247941) (lf 136904835899561) (lf 3162463)) (node (lf 10994736874783114616866) (lf 909391) (lf 9372022478413690945710) (lf 12885426183))))) (node (node (node (node (node (lf 1335431) (lf 1105999) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 1712209) (lf 62129722695729)) (node (node (lf 14026940553) (lf 136350985551916) (lf 14026940553) (lf 14026940553)) (lf 8855301943827497320616) (lf 136903761928345) (lf 16980345020)) (node (node (lf 50031738707987) (lf 17046683715) (lf 50031738707987) (lf 50031738707987)) (lf 11585104749883086422042) (lf 123709890961617) (lf 3211559)) (node (lf 1351717) (lf 12027628456416746422278) (lf 136904835670185) (lf 3375457))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 132506252353681) (lf 1085498367919390896)) (node (node (lf 1677893637) (lf 138550545711156) (lf 1677893637) (lf 1677893637)) (lf 1387137825643986964) (lf 6510321755) (lf 3227907)) (node (node (lf 6375596059) (lf 16107044943) (lf 6375596059) (lf 6375596059)) (lf 864795044787683500) (lf 15906709733) (lf 3424565)) (node (lf 125906229502117) (lf 128106595147973) (lf 68727060930637) (lf 3309935))) (node (node (node (lf 900803498022609030) (lf 138548666662936) (lf 900803498022609030) (lf 900803498022609030)) (lf 16040452263) (lf 120960776315076) (lf 13798732086666477748278)) (node (node (lf 30238650343447) (lf 105565599039546) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 139103053766869) (lf 3326221)) (node (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (lf 8523276335) (lf 131407277777095) (lf 3506497)) (node (lf 127005875298467) (lf 12175328519692063703106) (lf 132507057627309) (lf 3506553))) (node (node (node (lf 1302663) (lf 136350717116456) (lf 1302663) (lf 1302663)) (lf 62126769446929) (lf 14564368537) (lf 8389615707)) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703145) (lf 17114603743) (lf 3424537)) (node (node (lf 123705863905425) (lf 139654083887216) (lf 123705863905425) (lf 123705863905425)) (lf 869298094524989600) (lf 136904835916005) (lf 3293515)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 110621361578709332567638062) (lf 10201653272)))) (node (node (node (node (lf 2483101701) (lf 15033171975) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 62128917192777) (lf 13577312605488510992432)) (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 6241869907) (lf 2089087)) (node (node (lf 14631026843) (lf 15302459464) (lf 14631026843) (lf 14631026843)) (lf 103366643761306) (lf 8302034753247350751392) (lf 3424553)) (node (lf 29140078370853) (lf 1646665) (lf 7449976939) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 100065759117336) (lf 13745036271621) (lf 13745036271621)) (lf 1433647) (lf 5704933395) (lf 974931)) (node (node (lf 46730922074117) (lf 12214362166) (lf 46730922074117) (lf 46730922074117)) (lf 101716973625493) (lf 53332555767885) (lf 3326211)) (node (node (lf 10805829787) (lf 16912449615) (lf 10805829787) (lf 10805829787)) (lf 4362559519) (lf 1062977070777794724) (lf 3359031)) (node (lf 30239321546787) (lf 119311039013061) (lf 13429734148749316948012) (lf 3482023))) (node (node (node (lf 5167751181) (lf 100066832859176) (lf 5167751181) (lf 5167751181)) (lf 35737416622125) (lf 120960574849172) (lf 25233924214)) (node (node (lf 10671562903) (lf 13893058618) (lf 10671562903) (lf 10671562903)) (lf 101167352037526) (lf 139103053717709) (lf 3260687)) (node (node (lf 6509830169) (lf 139653010145376) (lf 6509830169) (lf 6509830169)) (lf 1581121) (lf 1908841) (lf 3211591)) (node (lf 1384489) (lf 128657491869900) (lf 139104127393965) (lf 3375485))) (node (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 16711885001) (lf 8523833403)) (node (node (lf 119307280490633) (lf 131954281152576) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280873) (lf 17114587295) (lf 3195163)) (node (lf 1008911880453079192) (lf 1613893) (lf 136904835915977) (lf 3342673)) (node (lf 8560118009301034123400) (lf 13758931085) (lf 140203907735783) (lf 11543830572)))) (node (node (node (node (lf 2483200005) (lf 15436144742) (lf 2483200005) (lf 2483200005)) (lf 59926672416805) (lf 101553310987325458780586000) (lf 132507192107241)) (node (node (lf 82814444134824463330082835) (lf 12080242740) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405347) (lf 104576584825608357357961242) (lf 17114710238)) (node (node (lf 1279072873855795220) (lf 138551887888456) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 139101174472891) (lf 1013430876934635680) (lf 3195179)) (node (lf 10773096719422698307588) (lf 44535120437257) (lf 15906726059) (lf 3408231))) (node (node (node (lf 40133852274697) (lf 109961363914776) (lf 40133852274697) (lf 40133852274697)) (lf 385063) (lf 1531274456545771588) (lf 679987)) (node (node (lf 46732801122309) (lf 116560447045686) (lf 46732801122309) (lf 46732801122309)) (lf 101167217803412) (lf 6510321741) (lf 3482023)) (node (node (lf 14966579355) (lf 123159530176596) (lf 14966579355) (lf 14966579355)) (lf 8523358263) (lf 13208400242012188368966) (lf 3244351)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 132507057873069) (lf 3539315))) (node (node (node (lf 13691617421) (lf 109962437656616) (lf 13691617421) (lf 13691617421)) (lf 35737416605737) (lf 14899937478) (lf 16712007896)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 1826911) (lf 3490067)) (node (node (lf 35736342700049) (lf 16913301628) (lf 35736342700049) (lf 35736342700049)) (lf 106115557171361) (lf 66527500755017) (lf 3408201)) (node (lf 57727649128457) (lf 7315529805) (lf 9298226494919463764140) (lf 3473789))) (node (node (node (lf 5435957257) (lf 109962706092076) (lf 5435957257) (lf 5435957257)) (lf 132503030833321) (lf 136904298930389) (lf 1711436586065690716)) (node (node (lf 7969822190145161576596) (lf 13422362691) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184537) (lf 12986944728738600452128) (lf 3391773)) (node (lf 2885984291) (lf 117111747322053) (lf 132506789388489) (lf 3539285)) (node (lf 32438613270563) (lf 663631) (lf 140203773485231) (lf 12214919222)))) (node (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (lf 130303739125925) (lf 132505178579089) (lf 132507057660081)) (node (node (lf 46730922074131) (lf 15302295604) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 122060556427418) (lf 17114710238)) (node (node (lf 2214846487) (lf 15033172047) (lf 2214846487) (lf 2214846487)) (lf 106115557138605) (lf 1925351) (lf 3178801)) (node (lf 125906229436579) (lf 99135754491495030974873608) (lf 1941613) (lf 3309933))) (node (node (node (lf 110511187435657) (lf 15302066200) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 1531274456545656852) (lf 8121147447)) (node (node (lf 14228553877) (lf 131953610063926) (lf 14228553877) (lf 14228553877)) (lf 3691405335) (lf 8389369941) (lf 3227913)) (node (node (lf 2214846489) (lf 136353669906516) (lf 2214846489) (lf 2214846489)) (lf 3959873567) (lf 108203214782563847118569510) (lf 3375425)) (node (lf 96218610196643) (lf 745549) (lf 132507057823949) (lf 3408249))) (node (node (node (lf 9961593105864873607174) (lf 123156577386536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 14899789974) (lf 136904768684216)) (node (node (lf 1261021641035644936) (lf 12885450816) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184567) (lf 12913153249393756454942) (lf 3293463)) (node (node (lf 106113677910169) (lf 138553901154406) (lf 106113677910169) (lf 106113677910169)) (lf 106115490054320) (lf 66528037642281) (lf 3162443)) (node (lf 10920940892388331929608) (lf 5167947789) (lf 69826572574823) (lf 3383707))) (node (node (node (lf 10805715085) (lf 123156845821996) (lf 10805715085) (lf 10805715085)) (lf 106114751733905) (lf 136903762026649) (lf 208915598770268)) (node (node (lf 1269787) (lf 15435874371) (lf 1269787) (lf 1269787)) (lf 9150449853405433495704) (lf 1585320401323032608) (lf 3359011)) (node (lf 1351843) (lf 116561924391109) (lf 128108474212521) (lf 3244383)) (node (lf 10994736881380318609451) (lf 1712335) (lf 1974385) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25825bdc0d105c20b2a5bcc0b108752dde31e8b758aae19424d0c9a10c9d2dce0e082c896e32684329476583220782355c3c70d561d925b7c1ad0a792db60db853c96d700e43298b6701bd2da632980dd16cf1f1c5b2c7910dd52d8e4d586e696c311cc51c4b5f851e276a5aec561081e0e8a5adc0d105992d6631f865096af007c01082c496ab06dc2ad81dc96a7056c50c867896a326141514b4f81620aaa5a6c49b021d2d2e0b2827f05e60d925a4c05f069a2d1e36787a50e712d160998b43811201b25a0c37d088d2cfe31d864e967b138c22b4b3b84e201b259cc52100112cde2f78696966b0a14139806c966716d4598c5c3079d2cbe068845a965b0e2c22b4b2b8c7619323afc089048201b2351c6a30ebe0f1a594c0d115812c9e3e686a4964b198c33c4b238f861f520b8c6430bbe15544bc416f82de018c0b84b21826e12742784b1f81620a9431b843a963b158c3294b1b8faa1dce3e187729633080c1844b178c6a19ea58ac2f70cb52c4e21684a908792c462ef860c961f167c3454b0d8ec20f1a585c31906151bee2cf86828d731ae437d46b386a62a243a0862f0d661dc421d4b09851e0aa2583c62f0c9d2c1647585bd11dd2c0e273869a95fb0d0447a46e195fa1c92358c6e1078e1ac43b44b0196020aaa100c20106112a3617c8a8c9603263437c4aff8b02195a4bec58712f91ad635a87c115f52bf635987bf15f718fc3274af983de05ec0f84af78faa19fa57ac9eb08752bce101822694f7171453d4af186461a1a577c55115db2184575c51910c52ba61f5838295cf0c94572c19d057129760ce8a5c8def1f4c37b468d8b8a1a32571c7430d6a1f043268ae18aa22b7e4eb883e95bb167c250868295b709dc2e2862a95b3068456bc27703e12656341851b13292b561f683eb0d052b4e0d08a5c8cc312143304ad1910a2b3e2de8682959b2594565c5cb0d052b262f78698958f17143414ac58556283650687248ea71e943a94ac38d6e1f12560c38b08b92afe3e086b50e860d4a506c6b314192af631f8a8995120d4a55dc74906a52ae625f8ab78cd219ea55ac6330cf52ace24c868295631acc3df864e955f06845304aad88f61972555c0bd056d2aa63ff89b511d52a9e0b4848501f52a960e080089547070c1634aa18f221f6254fc1c105992a7613781c303dd2a6e35b87288dfb1aec37e471d8f5e1c7254cc7ef136a220254bc26f00d92a5654a889e94bf297c3274a958fe626d2549c1f103de05ec0d54a9183360aca547c6b30f1213fa546c4871517161c32e4a898e861b7e35a87c10c9d1ab635686de941f12cc5074a8789fe1ad43c54a8589720472541c5cb14f52a060b480f494db121c5364a7f8b8a1a124ebc51910811d264eb874894fb14644504a7b86461a12377c7cd0ddd1c6e3e9871a94f3206c0044a77903e0022507c4ff141e1dc253ac4a1089529ce3f9800894e321843f589b494df172c3424a6d8af61972535c9830e8129a63f7800894cf12cc21f47178f9a1c5a532c83f14c71f9c4da4a61863e0aca52fc9970f7d297619282b29393272437b4a5b8b961a2a52cc4870cc1295e17c82f311e129562a8864c94a7203448e806c94a31ffc0044a4f8ff60022526c8eb02d22512525c3210d0d292614081ee948f0ba41768852948b15fc17681a503d9290e4a289591483139c34b4a3f850218a24fac5b913e928f616c865a94770bc432d4a398ace195a51bc57d0cc128d609b810e94670fac1c04a3188ca196a221c4430d0d28be0bf82b2945b05ec004472f8e5e1f7c3714a2b80be0f1c36587cd0ec128a61e684d2944f26641a94a258aea195a511c5bd0d09288626b869a943f15d432c4a1d8996112a50dc5670cb128664e38352942f1d1c3c7c7910f1d285623f865c942713e4508c7d1141f1f4c3c44a0d8e820d4a505c9c50f5128260d382b2940f02e4502c3210569280e259815509f11f763ef87dc9403061400449ff8f861f023cac7950a7104d609a80d493fb095c4fdc14d06a527e626b869493ef071416449f58b920f3a4f9c5c104fa08b4040862a93e31aec39649ef8e4a27b63e986e493d7274439549e9897e19ea4f3c18703e11ed63da863893cb0a040af83648d7b017c01d86c90f961af24f1c6450a712786250867e93bf1d54369c05f0d621b4a4eec4b909f1276e0c782a293b31cb44ebc6510d761f224eac2f5135d274e4c687d493a31ae43ba49cf8b0626ea4e6c28f0549272e26184c9079d27263e98740938f1d044e2c7d30fa1270e4d2865893830b944dfc47f0cb526ce0d289b2937b0b6432c49bb85de19624dcc7df0f2926de3ef872e936b147400449b38af20a0c0f880870c5526c60cf8008935f160c32c49ad8f8226ae3e187429353047408b804d020604044d3c00500be1a943e686ca934b15d448746a9800a1a9e35486a6934719444d0c7bf0d661c94152499f851e0a8a4cec28d0545266e14682a493331aec3a449978fa61dc24cac4c5099a0f3a4c9c005078e1a9c3dc87629323132c341498f86421a124c6c6b50e4d1abe00286b10d5d262e33c89898c9a261e3e887d30f7d26163df89838fa61c924c0c05f04d21b243e5871e92ff17cc34c497d85de19724bdc17d001125e60db853892ef103425b84fe92eb22f42a888be92e70dec22349718aa2254a4b7c32b11b1) (ReplayFast.packedGroup 6 0x1e443ae46d58f5e1b523adc7af0f591c063d7875a8b231f7c2c846d78fbe1b5a0bcc7df02f1025e3ef80968c8f1eec32346398f6e18e22c8c7990b211bfe3cd8590892f1dec24b46d78ef2125a1e3c767078d05e637f81788dab1c040bc40978daa025a368c6d7012d017e368805e8d931b2402f46cd8d9a017a5f2c2d513ed0d2e131834a95432a846334bd9803e2f622f2c3fd0bc92d162ae8be48d7b007435e49e585e62792553c46f15812a7616d8a9c948b0bdc553475f808629120dec021037906ee01081ba8bcf0ff42f3441987ee10621bac36906e917a61fe85e889c30fec27044df87f6137a01dc01d00750e260118388870f008c1c3441787ee105a065c01f0195032600f80c8880b101460a442b880a1d7a201c403168901260128048808b00940224047804a011a1ffc3ff085510a61ff842881ab009c06a41cb8052072a0e4c029039117ee20285fa839b00a40e644f1880613c22fec4050bf92c862018b20826b009c09a4cd997b619ea593c4e70a211b3e367805e800b001459386d8992b12fc64a47c18c9e1f043e187d519af12c433d4cd585260a440c986a899a702c44e64cd185b60d72352c6a50009333e0db81dc999b157c4a94ccb81821172558c669156219e2664c28f16e11cd63ef8734998f198c31d8ab10ced1a86272869a832f00140cb86a10f961c0a646c4bf191933162b186508dc30a3437082a4998709f4136806c98671c8c3dac7df0f691d862588c328d4f001435386f08bcb0f1c2f287610f9a1e82660c7dd0f7932fe06982ca997b0b74165477189321a6a396c7c90f7e1d2c3e9872d0ee22f565ea82a4997719ec65cc9d3055530c61708c3096372c6c33d4cb785ba0d8265ac0d108b10b1e0138029058d1fee46787fa9967010c07e4b238d3223d2393cb230e4d32c62f586989943198c6508b2a995f00a401382d0995b03341664a558c7a2952655c06f145532a61b78ca78b8214ba652c5930d31328e3288ca1930e19f264fc55d0c9532761c2845c993713d4309869f89ae176434f4c99834614ba64bc5f50d31325605a8c26992702d44e64c91836e177c29f4b478cc619ea3d2c02d01e90d2e129826506962d1c02f46cf8f4a1b3a647cac911792c8e5918ab6991b02d460e4c8b816a128460e4c89862a0d8a643c13d06c51e563ef8794990b02d46054c838be61a72640c0c1058931fe24d830a98fb0a9c38881da98f71c441534c79816a31de31f8c758c9a1f243a5872d13350816102830898e7128457bc64d0f821f0c57b4c7186de026421e4c6f8a322182636c8bb18d7146445e4c69902e002260dc6631835319e314862b07e2164c1e74c6592b6318e28c895298c314644ac4c5f8932115a62ec519107d2df631d8b7c98b714644754c5987d60f9c1d842cf81820b3a62bc2dd17192ed631f828d176931560c7886098a70a344ed4c5189ce115a627cc4f0ac6155c4314c4f90ae15644884a9784fe2a5a626c46d165f139c5974c4b983e23aa624cab10cfd311e01e808c954310141ff86288eeb1dd4550867e988b1f043df87c30fa61f543b88c438cf618cc21b4c418f7e194a61fc5a912a530f61658c3b804e0022516c2cb0592009c5164c398a3222ea60cc40f0c291c9660c89db0e4a1c9c3e987c30f7e1f54327862d0cf530de2af864c986b14644a34c3395622ada618c2c9038601b406682ca985f251c616c519128930ae1f3862a985318c43178c0a984f306c1524c258cc618ec611cab10cf5308631b862f13411fee3fd806c983f14644764c1d98322684152862d18371c9c591867a983318c45588b16982f030426b845a982b146428d85fc98271f2c35080049823010c0f74c0f818a037a35fc7b90d7d2a8e16d8aa292c3258432288c4951f0bbc15847d1951e1f42606c27506bd1c2e4dc870a98170a94604c9eb0871301e32787bf0fa61dc405a8bd5134130163348c03897219ea3b4c769078d30060588bf097ff0c6415c4bfd8b02120432b4bfb835a0b425fcc2d905952fde0708b6306a52fc65f880e297eb0a341624bf38ab22fca375c6eb0f221f1c3274bf392b214644b04be797ce02a45f8c6eb0f222fbe39582a497db0b2c0f182d097d7209c4da895895632ac43e84be983860b225f3c0a901c52f962078653150f2a1c3e04be38162038a5f0c4b108712f7e2c08bdd8902197a5edc63308712f6606380c5134d2f5e1538bd58c6e10e25e9c4d708bd2a6e5a7871195361c425e8c67d16372c6c21c4bcf88d6196a5e6c57d12b12f2e33c8bc99416185213cc27904d601b25e3c14f09fd2f162ec86268dcf1b9c3e1878b17392f0e55086ea8ddb1f0c37346bb8d761bb25e0c25f157d1b2e365805e977f260c3ab4bbd93de038a5ddc2f7137d2ee617c89be976f02e415a4bb596a219425d9c98516bd2ec62b7865695872b0c3884baf890e196a35bc6b70e212eb620c8bab80be1dac3e586c897531ef43284ba782aa2afe55f8652974b0bac32c470f8f861c3a5d1c0ab170d2e8606082ca935726ac3874b9f93561d625cec40f09fd1d8e3b183c697371c443d786e893db27b43b84b9981a211725cbc2e305952e560ad80dc972711cc32e4b9184c60d4a5c7c25f06a52e3606882ca97170bdc5c4c4730cb52e1e0a78b82970b15ec32b4b838072038a5c0c2e516ff121432d4b7d8c7a)) (q (ReplayFast.packedGroup 6 0x782218c51912b90a8607180dd006a2f62093c295069625bc09386830b3e347c40588f91236239c578887d031e02a415087230e521c74692843104b624f42de893888630cfc19e86d30d9a0a5410e821b009e013418281f703f21da43548bd90862025a68fc3410d061a1c19e833f053e0a540588d130e461cac3948b6513a21e3c38e875b1a4e0c8c695818f1a3e338c3418d2f0d06167c38e8d25136e0a546918645036e0b146908d3183ee05e2690c6b708d6195c690854f00620772690c0c51a42195a691c46b1a4534be4a485bd1289338e0c782951a261cac3c789d10d722d9439180b1029e12cc60080dd022e00c401a82c119c60c140bc4d1f8b3e0cf419f8341052a096c10e821b060a07dc025804d1a3e34b44068d0188d63402696c42f018a025a695c88b0d36135c581887f1a53053c25984f89a4f167c15d82fb11ea1a6432c865b0bb2185c2a788ef0c1a2c0c23788e9081e2382692c25900960872691c6830cae348c28b861d164e259a691c94918ce251a690c80d0a2e1874480892717b1340668086569a3f053c67180dc9a3b11ac5934d1b930602a41504cf990f62cc44424cf5885e10e2093ccf519f2292c44d812710d933e64738873024f1eac67c812699eb336c676caf1112125be4198a4b15e220ac416829513b61ca43ad834110921a0c34c859f0bb225bc421825b0c1e153c2b0865708de20da1a5cced069633d268cc5691a2f11ac32b434b8656234441880b1069621c412b818f158a056c4698337160623721a5c8cd0ff20a346898983029a1d041a98337066a0d2c563cac711ad345605482a49a2702c41524d118ade343e23786569a1b257c685c51912ad2e7e5cf83a49a1315d44ab4d05833a0aca681c5cb12b133ee2068a2a99db33b467d4d018a9e167c28b8511080e187430a84e712cd33fe2b48658886b056c01c8561081e2e0c1d2843509fd33f6290840099f70aec47146e7829e12cc3738ba299eb0cac46d4ced8656236c66d888e99cf305c27c4cdb864a1a1a60ac03916b9238e471884d10a2213c434832b1496214a471c8e3111221b44378ce71a01238e66d8c1511c6223446088c3105e341c66fc0ab04ae05341a987430dda038c01c846f1161238e66d88e3108e20c4416832b19f925be2de883e91c730544b787ab19e91ff60d98cfa8f5733bc23787ab122e2084482892f11e6229c17586590a9e1ff446fc46b12991ff601c80ab0966053c5c386e50dd21bdc35b811d0e02012c67647ab88d6337c3fe88df00721eaa46fc14f096602ac07186e50dd21bb437b89970d6e1e2c08e843f09f213fc025836907f6292c44a87f119fd1ff60a784b301561ff446f88e311c200e45c386e50dd21bb437b89970d6e1e2c08e843f09fe012c67fc3950e0233b619e89a899bf23a4525889c92df25bc2378cde99b7305466d8cff1a063414676888d1186341e52588ac9a0b21344298a4b10d1340e444886d1a03292c4394cff908e20b467eca4b106533b66768cf919e933ee0d78bd899f3196c5c288eb05d6227a67bc321113d33b66768cf591e225a452588a499e70dcc21f4ced99da33be46388db1496223a676c12711e6229c675c2eb0cb51eae5258894824f02ac32b865b0a9e33ac01c8127029e33b428b84070f56037c374875b0d06167c30e8cef19e3096c30a47ab880e00e42a782c10d06167c30e8cef04b6077c30a870f0f5533be47782eb11450ffe5ec81b3049a077a093c65b19d600e432b854f0156038c37286e90dda1bdc4cb86b70f160ffc67684b309fe13e421f8117081e049c1b4837302060414380834109c21dfc35488130aea2062671c33d19c51c060d7818903b90ffe055803901c61ba438086e3136e153c14a8517080e0e8c1d2837319de008c341861d07d20ffc037833f067a277c32281b7058933be380803907460fe41b586b7067a0b040ef81dd04b206245ec4ced913a0bac4744ceb91c20bac44a49df87f2277c1c44cdb982a336c43788c1109e20bc12b8ce9829a0d4c3a186ed0156038c01c88b1170a22ea670c56f0af6254266dccdb19c133965c2886099b7336c6728ce7865621c2672c96f0156053412b83530e861bb406e80e3006a00c4387832b06660b0446488cd17b2062432b854f03b5338e05584b309fe10fc1fb836917b13386195885099bf02ac0a6832b10e2232c12b803906a633765b180e299b70cac4184c678ad2195a60ac8d11136250449f88b7017a305419588e6982b0c8417582b496d712e40aa8116961b216442a89a6901b23ec48f880f134d1f7e12a85a114551f4e0d682c50182078e07a81e301ed10963698784811b139424f403f807e109404647cd85220a4c35447cb8cfe19e425684c10cca1d8a3e1c2030f391eee2b18b6a8f73204400447b7904600223d7c7e700111eb63fb80088f3b2034004479b902a00223ccc82700111e463f580088f072014004477d90120f3a3bdc80700111cf600d8008880300ac004438d88020e321c4c3f907110e1e1fc838687130dac1c4438786d60e1a382c73d0e091b1e39e86c68d831cf436043c78f060f1a02fc78300bd1c263dc87088db71ee436d47518f721d423bcc7cd16191a963e686a48ecf1f343ce46c58f9a1b12364c7cb0d911d2e3e5877c8e2b1d2c38a47598f861d6237fc7d30dfd1b463c886d08ebb) (ReplayFast.packedGroup 6 0x15ec485896f1a361c3266dc8d11076336c6b0c93d159e24e26adca6b0545336e66d889a9ab3167c69bc60f19bf176434c4cdb84c62b1a30ec61d0e192b1e0548d68934b24ec465c5191271036e16c865901b624f437dc5751271036e41d8cdb10fa0b6432c854f0d0e0c8412d88e7029a0d4c3a186ed0e1e353c01c890b0af624e2061c0811a6e036c56380c319be1bec4d288cb031e35b42ba88849197232c46b857511a9232e1478d130e561ca45b286b7119635c41478d130e562d9439486b71196153c058890f0072077406f88bb035a030416f82cc9197153c05885750af622fc48982df007235640ee46fb9ac21bec6af8acf117d1bee56788ee818734dc5638cdf01861bec12d88808df734dc0588ac719be030c6b682ab0e521adc6b6896f11d6243c45d82df03eb11bc32d40c399be030c125825b10e621bc16f8364818707d42bd854f0162030c0c7887310e221bc43b828f05be00e4689872b0e522d9435b8d5a818707d42b3857b0a9e02c406188cb12de18e638689830555030e058828f1a2631f4395872913e21adc38e875b12de078443b890911ee244401880350df60084147821d0436183c02780c30a6619cc216863883eb07d46b0c8eb1abe22ea692c1ad0da3030416841f58d06358412d818f0b3e17242dc8687169e1cac394871d043a086c6b18d5f115e1fd445988b51a4a013c026848b1156030e058828f03ee07d40fc87630ed21aa4369842f0206030c3684d63853e0c9a6b0c87310de357e16f865899bf2b2c343832311d52b1e0588d61158e35bc6af8cdf0162357c6b14d718b02254a6afc54f0aea15ec46b88851226273412b818f0072357a6b7cd6f1ae21a0a6b9cb4f13de2e0a6b8c5c512a535be05885750af6235c489828f0072355e0a68bf0958f355c6b782571102053456380b1139a1cac5b28b830d06195c2e2846f122535be6ab80b11ac535b60c788809aaf355c12b8acb15a135ae00f801d01bd35a60a68d5c9ac3098c0588d611ac705346b14d678cae359623589449ac7357446a4d6184c6355e058814d1aad357e38881e09aaf35745658d569abb28344e64d439a8611726adc1df1ab3037c0d682ce99cf339c06e4d5790e235560c78ac48f1b0ce419d86cc81b7020406d878d1a5333a44514d0788321a8c3b54ced8aea227a674cacf113d1e363c68d0705b219643438321134b23bc2ba88ea8f1b34dc4d2878c99bf095c44049a585b2196c32c846f0d0e0c940a689a504ae22142ba8880934b153c16c83530e861bb43878d4f00722694489478d8d0e0c94437825719bd036e0408d3719d2341c3c68891111e33b416f886d0cb6196412d854f0156225c449846b08de227406d88948f1b33a46838687064223ac16c8d290cb11ac638a86bb1a9d036e0a784b30072103c27f87930f1a1bf435d875b022e047406d86150c260254080810507c6032c2c786b09a0f341c4464ce99a6e098c67488ab111e0b6432d86590a9e34043a186ed0e1e353c01c846f1195340613189fa99d334dc6808ce89aa7195c28b854f080e354637d8614913322641e74d4f83c2077c0c381ad056e0b3404c8d4b8182037a6a4c5930bf534061318d491a961d143ad83310d06353c680889c9a9f10d46a6c89519c6227a6a5c35302b60cc444e8b031151352613185ff05b2196c32c846b08de05341a987430dda352c6a485311a52162a6a5c90d01562e0a6a4c2d9086a244450d890e99d3098c4468687064a21bc66fccdf19d122d645a83ce9a8f06b41644d45932e35026a1c0d309e2115a677ccef0c251ec63c787b09a8302ac25984389a7b0b6432e47598af611bc32e44358e8e1e3c3a187590dda10d269cc2d9056534de418882f1a6e34e441982df0cb611ac237883d106e20fc16f86590a9e2bc4415818f0aea286c421884104b6103c69e88491a7f1a0c34c83650b7209042fd4d3d851e177c30987b313e202d41544d399a7234ee4218acf107d12be25184af0ed134e641f82630a3221042aa833110921a0c2cf85cb10562d7c4f886990f6617643074d37905e20b416c86591a6b20fc694c5270d0533be3d8878f09fd1eae2ee8778873b0dbc1c2839c869711bc2b7865c824f06743d740818696049c4a088f3108e236c4b487ab068225b40408d1d12990206423894111b613cc67789651a52061c0c7888912ae09ec2e085750c4618ac29786570bd617cc28e83e5075e08342148081045134a60588295054e1ca435b8d29122e34ce2c08d0e9a5300e45aa8d0c99df211c4a089570dce33ba5aec0b1054e1ca435b803916aa02c4153872b0e522d943ae86b71a3e00e42b08b8303ba2d740a381b313bd33be48b8ce388de2e12517c5750c451eae47988a705d6196c517831f0f562222517c8f3114e0bac51787b68c3b260c5af41278696049c46388d911a220c45788cef10e20a34058818f054e1cac3948b650d721e3c3ad861d11ba1a6c26b8d1d1a52234a30ecaf110e223343fc8349068e338c4698d3311ae1a0c23586570c3a145a699c6fb04b611ac32b85170a9e101c30a4ce39a3e053c25986cf01ba13e408b86f3018a136408441278696049c478893f108a0d044b58af1110e1a1c19088a519c62c0c4a54d2f86461a32695c95d1a4f14644aa4d2394b62552690c4d909ba28aa68fc03502b2038a4b7c0390ac2))) (q (q (ReplayFast.packedGroup 6 0x16d442d814d19b61a8442f4d6190ba20a432987c913e221a46b0885310ba20a46a2ca4b1a89358632987c913e2334c4268687064a231c4254d4599a6213269dc267151134de69486a90ecb00c43b24d29831206bc0ed47038e060662692c1570d9933e63a88c93870e14f25e0c6330ce219cc14e876897571564686417583c205d40ef4b3182b60d4a0dec1bd03bd2c8e0c381e0960b34940ef49fd85a60b2202dc05b1b0124c65d58416919f24c41e7405b8102016c46888cf0abe3582467c83b0d0e194c3e4899913e2233c44d891d851e3452467c321064a239c4fe887c918f05345e048738a3224ea0eac91d079d016e040805b10e620c40ea86870c7619343e489f1118e324c41648c786420cc441941d590920754439c55f1a75075632987c50eb620fc56786831086167c2e58d371055016e040805b03aa235c56788d483ab233c2af86530f9227c434381d5111e36ec5a788c7031e365446a887111a636dc4ca41d58abe0c8419288c71b7e36f202dc05b10e60752568ca7d113d19be38d866e925309640f048738c76193c3e489f110e6334c69448738d0e0c844398682829700d40a580e290e70cc4582471b8b7a172449483ce8cdf254c4918b3083ab02ac02d866f0ab2158c0ea868303f20a3c66989a10e5618bc4e88d410e3616f44b3891312921eae2348b268e37254c4ac89510bde290a359c5c51b1d19be02d81d50d06194c3e489f119a607e645185bd113d0756343868306420c943378b050d0621ec2b1859f029a21cc1a98a890d661eac39f87410e8618b431783690e36265c37686d7053a038c01881d506ea1d3410d81f90d46247c472cb03126521ee44285bd110121ce12b8ad111011eae0a6835315121d043178d448cdf1a0c34383210ca61f244cc866f160a0c940a6835304ae222c442887f0b6a1a6c2728cf88cdf194c3e3878f0f921bf419087ab11de23942da85c3029e19ba3d5c6530f8e1e3c3e486fd064a056c6de8257110a21ec2da85c30cdf336c1e7405b964602ac31d855f0ca61ef43ee866f19de0d0c3e2875b0f7e265c3e489f10d76016c6b583451b2e1b2c43983311b36334c448832310da096c3d54d9b8d12167c6e08d9b04960d8a439c63b0abe194c3de87dd0cde33bc3e486bb068a35ac1a1805b0d961efc4cb8d970f8a1d6c198868706420c946df88730f571b5c3d58d9b9ad61b2c6cb866f0c2a183c6ce85dd0dae1de2591c55f0ca61f143ad87c913e22c8c3438cd311521a0c669859f1b362244191886d1a6f096c69b4dc199a622426cdc59f04c634da591c55f0ca61f143ad86870d060c84192859f1b7e183c2ec8d9b164536fe12d826310e536f60a68abe86930d241a386ca9b770c8c5a7818f10e136e63e687629b6f172c46a4db585a60aca6ccc1471b3136ce6898b4f05220a4c0c98db18d521e326d7c03502ae038a0a9c15309fd103630a840d082a1b2a6d6c17b059136ae0ed800f03bd36a601c81dc9b4f238c14a88ae9b4b007c00e80e09b47061c15c4da185a60ad226dc4db09f1367e1fb83fd0c2536761ea83d3087d366e0a68d929b3304a45b44d8f8b96254a3b3c12901b91c1e1fb83fb09f916c61ee843e87b700c400c81e0853b10e41ed843a80b718ec32787c90d7600d4071807b00f2016c3df89971b2e1ef46b587c50eb61c542af861503be184c0f0858f0bbe05d42d88637052a0a7421d81bd00321a9438345b182ea365c33783b71b1e1d9c3528019032210fc1f085b09b1f1c1c1a081bc8daf10b408284ab1b1e1b5a26fcd8f09bd365e1b68369087536560ad8d938abe098c55f4d91828a04ac06e4d8f885a123421c4d8d853a0eda6a9c42d0946136436b4d51885e001600280ca9a7f1b24365874d0d4a10bc21c843b07b60dd2677c3fd07f61a52471c36d0f691eae2d185ab0ef1103630a860f081a1eaa1dbc42f0f690206040885110d2219c67783b70d0e34fc14f832511c534fe1a7885d1052213417d8d3f1aa5216e42d83ce876f214442e8cef109e0a544148853149621341a080b110d60a943958b6513a21e3c68e885f029e12cc60080dd09fe10fc27c80c1072e135c22d846f10ad021e1db83b1010e0112677c85119de213416c86590d06149c4304cef90ba20a467788531aa2354e6a988649b17195c6c4c57510c1354e42d833110d61a0c34d85b50b8613b41e74d51816233bc42989cd0e521d6c67288571aa2217c23586831aa6097c42585cb10c133962378ce49a7f196c23788571a7e354605889cd0e561e3c0ad840f066213f4510886a99df0b7c6778865143e2182677c2df0cb633bc69fc46b10bd33be16f8cef04960d92677c28f05be357c32d8d87109611bc42b840f0bfe153c0588d510f6627c41548c551436218c6778d3f10d533be2ef8cee9b0f0c8c1b04d8593a23502040c0811b01360e50f8956886b098c0ad843506a533be0a784b3081e33ba6c0c9570a3a1eda6bfc481170935f62b08c18810302046b14d7b8eb61ca26bcc4d71aef177c32086949aeb030406e4d71885a128c21c4d699ad21a0a6b7c039122935a62de89549ac7030c4aa4cdb815612cc08b84f901fe135c24f4af1805a038a06dc5b90d15030e28e8a768103020406188d1107622dc06d889b051e336c4738d5f05be2bc449e8d1b943e24e2578c89b12722bc443e825b031e) (ReplayFast.packedGroup 6 0x12cc6034ed380ea2d22768c23309fe13e403e812d0d99124608e849102113b3e3e68eca846b08d411885389d9b071417082c88bd308ec2f44ecb81420a92764c46308ad3b1e1f7837e9d8b16d43424e8b80ea01dc30a442b86c20d7c745842a9d8718f42ac864c8fa31f4433f4ec188ca19723efc46508951c7e19983350da61b2438f87df094a12d473c876904d23afe33285a50cf11f7e364871f0cf619fc33286670fbe28ac2d682689d7b11ac70c86570ae2161c1c64ebb8f02138255ac9c5132e12c455a8be09d73099c3efc5a70fbd3ade25284b50ef1269e0d981af134d29d61528a750cf532764db89b9058a14f40608c9c9bf3035c06a43b982b6020e25884f8808b120421083b9008a020c0428df90a2a3ad624c8aa09d67119406a4eb1893213c2757c09f015e1a92756c4a914553aae04d86a89d530f4c5154ea78a3214740e64ea5894a3a8e333867a9d4312d474fc5a70cfd3a7633d867907c212943b14e9b86a60cd4199815d14553a662b3865c9cbb098472e4e978aea197a5e4c25b17913a56054814d177b2ef41554e9385c626ba53ac09914e93a4615582a3015a1f32747c47b15fd3a3636586cd0d4a1f3404e82a49d1704c41654e8985c63a1e2be865897932f2433f4e858b5219fa741c4b118113a061718e4e981302c460487db0faa27c43b98bd4981302c458b867b1a2618cc6044e7f8d3611441654e7d8d96064c0c582930d4939ee2aa85e10c252ab62c38aac9cef168473b4e7984aa1f7c5158e778cca19e273ac6630bbe1a52739c5e30bba28aa738c2ab19aa0a92509ca130cf52846508867a9623103c2a98b109cdf053c4ee4e6d8f9a1e32735c7dd0d292a2e2378a8a95372a6c7134e698cee284427a4e678ad219725c8c15b1721399631a86769cc7177c5054e61881e13f206ac45d01aa115a72fc5cf0d15035609c80d48cdb099c1a9466b8cd619b2513ca270f2539760ae83528cdb19b45154e5b898e112a72cc9b91cb133ee20a8cfa9cb3351c29c4e578b8a35ce19286848c4302c46b942418c56188412085fc9cab02a45c34e538c56188412084049ca3055427d4e4f8ae21962726c40f0ac2184a725c155016a0d4c535ca6b0549392626386869c8f11ec5d84e4587e21a1a721c4a10d0d27be15589ef170d39064f882aa9b430c846d04e3f8e5e1cac3948b650d6e347c5aa81df0316064c1198bd88e5f0b1439780de9c7b06dc63e4e3b88ee195a71cca6b1a2538de4c18d129c6b1c444b749ed829a10e44f680dc9c6711dc32d47b18966103c0aa87b09c63067c1594e2f85aa2dca716c14f01b92dfe1788b7e9c57132c34347b189fe1ec430a4e298b321a62713c26312dd28ce519844a9c4b2b541c04e2387920e02710c8ab0cd2230a70fc10f0621381e1468e0693d727ac1524e1d82b6300270bc46508ad33761778e16967702b45628353001e337257ac24316750a9e0568af501c61b944c18997054e00645bc4af5801e004457a4b3b8302082a141c2831675386e32b85690b020e32399c73310d215f44ab4e1988d6314270bc1a106320aca709c73f0e861d144dc86ed0eb614dc07183910c252c7e4c18997163d372e6fb86ed0e863402399ce131046255c2b3857b122e0e343998b65007202ac06f80c108d61172399c9570af6245c2b3895f1a122594709854f0e8e1ccc3898e171a0223cc01c892f120a208470c826504a637bc4618645036e0a341628b55018e03140c98dca9c3300e40ef81b71bde230a70bc71312ae15ec48b80390ace257c68489650a9e229c70b88f304c6077c0d681b711860b641644e179c2e384a57acaf5054d385e70b88a68d8b045c08e812500a21b143654e1785d62f3a709ce1312ad339e5b2878f19cd385616f865a9c2725342ba857b0afa259448b86e710d1384609880d49c1f0e0422340a78062029c0714e0d85ae0b3214bc29705321a92705c37b0899382650c867e9c0f02c45f0877713e2344a702c5f70d3137ce1758df294172c94505860e9c071bb43c54e0193b6063c39486b716a9183633c8a0b0c1937fe33c89d3054537f601c855b0c8a06dc5aa8701058a077c0c8825917b11c9e3938cd286cf09ec18f83669bf727b406f4df98842120428b4df7815637d60a68b8297bb15ec5ee4df3863e0d826f8c57b090234f26f7c2df179d37b65e789469bd70b6415b4101820204fc08b4de9912a15bc4504de7867e0cf43664d53820a354a6f2c4bf1849378e31f8c229b8b247c6e24de18a32377e28e8c689bbb29044a24ddb885e10ea6ecc11f025613e26ebc8bb0a3a1eb23bdc77b124108e611c823503b537563df89c51571304e08f80de8e07304c3814dd38bd61a5a3bdc51d0ef5374619c833b1455373e01c83749b9b235428e8a4e94c3069c53048738c7a21ca6e5c6cb0f3f062c35245af819603821e3c5af078e1e7a6ddcdbb1289372641289071455371e40c89011455371640788fb1455370e1308dc182ae0d4a6dec51d14f136ee28e87b89b6f14645be4d9b8976169c33b4d95834e067c5344d6186da0da421b4b5796ae1fd266dcd6b1b2e28aa040c92111fa204c515405b8102016c4288cdb1ac221a26c7c5cb109535865778865159e21826a2c25f1095336e42e882910d2194c3e487c70dfa27c43c78d6110ca336c6a2885299b70cc443586830b86)) (q (ReplayFast.packedGroup 6 0x348e2508d229fe3071c53b4fef8c8234aa5f3c14d17cd3fb62ba8d169fcb0e2c0224fd99fb219047f48fe5128e345c4a8857514d6256a7f2cfd91fca11ac6164ee595aa3b927f5c6410861237e46f89689fcf34244b24fe598ce28e453589529e6b18c479a81e094d718c40548a6b1a0137ee31780b11bf63daa7f0c6311fca0a927efcb4709423db27ecc15b0c82035c3188fdf1fc23f647f483530e82260c15280991fcd3fa6320863b1a553f8e35988890b8225927eccfe11fbe3f64320863b01ae074c7f180991a563f9e7f285190fbe24ea7f2c0990fbe3e4a7f1c15b0c622fc27f0cfd90c623f840e98e1c9fc318c471cce3916613f760ad862f1fb93f7e2508fde9fbb3dac3b9878b1fb93f7e0ad863101523f7a349c69314253f7e7ef82a49fb3056c7ec8d5a9fbf1cac3c78fdd8d2613e26adc6311ab60d4a7eccfd902b618c4151872b0f1e1a4c7edc4f907aa13f27ecc26104c609440ad86430c620a8c3958b650f1e3694383833b0d261e3436484fd0db61dac20c8b83007202742d74c3b8a42118c61d8ac09faf257474489509fab0b8c32e4fd3863a1a2a7e8c15d0cd9054e20a81529aeb35d422c4fcf826a117a7e6c2db05913f2e0218a329f7b097c7de4fc988e611627e2c6691f893f1e2d384c10cfd3f162d486789edf3dbc1554fc39e8e1f3405282a49f8312845a34fbf8bbe155412d8fbd8b52282a10fc21f0571289e2078a2709fd3eee16f8e229a4334847264fb99d3a02747a34fb7863a29ba491c14f17cd202640489b51245335666a8b4e9f6b0b5c15b4fb38f92193a7d8c18f05553ebe03e8a2a9f5b069c5ff4fab897230927d4c3170d09390672086509f4f2e8406e4fa5830607227d1c63d1315023e04782c49f43097438f4f9f84ba28aa7cec14d15112fb601680e101822fb27cdc779049e09743654f9985d60aca7cbc299018a0b124c3c9870c993e561738a909f2724e4058883e9f2324f445188431d0625227c7cb6301b13e360db828d1e6a3cda5cdc03903be2e6c06f4f8b8e2a077a7c4c0c116d13e1e16f82c896b70b945ad4f85866e22fa7c1c8a304c621327c0c85f04c625227bfc5ff1eee21827bec8bb1ef70cdc4754f7990c225442aa89529eef254c2b0890e9eeb02a40a68ac49c8b39143424f739306271458b82a494530f2c5144f7186a60aac15182610f1a3dbe05987cc93df02a44f74f6d88f625ca7b5c0b1087133d604f8cf49a4309941298d208bc718042f184ff09ea05646904f698aea14bc315865707ca0ebc2144f678c520fa43114f65832a1f327b1c38d08b93d8617482b49ebf08ec34a4f5d9176067c3d64f5b82b200d407047a780be1e9a79fc4651d663a3c79f4f59932e271433b4f57932e2f5a7aac17d0f593d4e2cb83089ea31b3c36e80ca9e9f2564590c3371175280622e8e17004e2c8450083108f871f0c1844f4d894a28aa7a5c2d9058e2ce27a4c4771c293d1e0c9818b0d513d162df85b3119d3d0e19588c29a13342432b4f418be6188a79fcc6707193cf617188689e77195c32d858305f53b46263868293db02ac4f64d5186da35424efc2ef1d0d0a2e04f89de850f0a1c032828a9cf3099c73c4e138aa6384a69fcd971a7d18161fb860496bb0a345ae4e7b8e0e3b42700c28d1c012abe1738aae9ce70ff47394cfb87ee33ea4d3c021134d386e32289788daf19cc36b4d2187f634826a8c01f1aa137264998dc89b8f249c6e34b0d8fd22c326a9c2531cf501162c080449a6300ac70d4d2d8ce6354a14dc29b1a61277e14c8d2c811b130c046487b8046277a38dc5b90e351ace359887a925b24b41e7438d80560e3279cc18103913cde2aa826303b527b625f89ec9e6b1c441514f338b761a12798c9670aea2562797c19d0f313cb618d8686926b274c33f4609926a0f3a302c6090c09115622a845107653cae5b98a769e530c241018a76875b0eb422f4f27838229da1d6c3ad08b53c9629484469c4719d402d8d43862e0d821cec38f08ca350c1ce84469a8711946a18e23088d3c8e013802b08b93c862d489569e3f2dcc3cd4f1d96e631a254ec065008e2a7265fccbf00d930361918c0c9e33146444f4085810a3c62208c41102ba13fa78dcb730f5d3c6602381ec9e2b103c78a4f178a8e1a5a3e8c4b902aa1f42621c997138a310a4f0c9c513c128ce519844c9e2b053c25c87d09e272dcc5394f1185922a960148aa49e1f16a45924289851207c2786c19b14d11dd605584bf0eea10e2785c31b1e130cc46e64f0786360c2a782c2b303361eb2781ce2f0f6d3bde77b82c89e03239c12f887c9dff23b412f88829dfb27443ea86769df73bbc5844ef984be210a77bc1c10f6d3bd62ef893a9de701040f8460599f618142c848d986360c8446c833111e13bc60ad8b82806702b401980e2943b118450e4049809203ea777c72b131a27443ea8cd8810b07a404281ec9ddb02d4054883a9dd712e45094ee98cc6300a732c983138a39941514ee7959e12846054ee588c2132c70749f5925a27d25a1c12f16852cce4968b329dc70024200802708bd3b86437818f109d3b7e3be80088cef2f6c33b4b5196a2194a76ec1ad03cd3b6e068846708b93b6625c80a918393a8e2568ea29c8339043e444d9894e136427a4ac383b62b0c3284ed79656261e4c38b249dab0e2c2388b98980f) (ReplayFast.packedGroup 6 0x2e1432b854f122e18c404b890b1a261ca43ad8a970162098c3178c0b094235666ac868291df025c2b3856f11dd363e2508f6a91df243c01c80d70c623e4c6ab409781ae363c232809691c31914427453392b623bc32282df117d025e29988e1012e307e4a8852b8c8a22ea04bc53311c2025c29548e1970a0e3422e802713691b9e470891105be191445845338cae159c2b489530cae15bc2b38097152e035c299869114ea23ac487875705be03541c28547182a3772299c6570ade159c318853310d210c426584a110be02a40a786e68a67195c2b78567121e248c4ab8ee5128914ae16f88ea820f23a416f88b8812f119404b834f01ae0a7c08382e3183d041e08380970a562a5c29989531d1e0e3476f845d08ae29d406084d709ce1b943c4885f02b6037427c8dfb813237ea76fce8f071a041c2958a9708ba115c53a80c109ce1b944878039128a056c0704533820e195c04b8ff4820f195c04b852b152e15d42be8b85147221941c689130072117422b80c109ce25240ad80e114ea1b9204bc46501ae025c1718fe0812f119404b8a6b10c1025e32b854f069e035c14f82fb057614ac54b8b8514720e3422e84570182135c2738a750e821c343c487a9012e215c42f815b1cc1025e1ce862f0c62098c76f880f11f6247c486894700723cd40c9818b06a6370c0ef8145046e2d242998e8d101a184c3078723013a025c1eb85a1020e28aa53ac62d0c6229d27dcc7290eb63cee66f86129dbf098c316863116621d0453ac98314e91106220852f02fe146c76f4d15817611324fdc4c7086114ae1a780d7053e27ec29582e308ca307e32b8f3b0ae22b3645f864512b514ae4fd8d15159a119414f86570a56035c60f452b8aea252426589910a56111a68ac96508ca3422566c4650c62345432b8a9702b627ec06b829f0e5626343c7874306a61a6c26b8acd183f254c7478c1e959b056c2ba886504ae221427c84a1159927ee06b89fb1b1f0b8c7f949fb8c6234547dc8a97131a1d0c4fd8957029a17fc1a98f8104c6097c4c8884b0d4216ec2e7885a93f73ee44fd8a6b10d127ee4c6874313f617fc7c0826304be363c4c84fb9869e035c14f8fb905760bec7f9c4651fc13fa61958dcc9fc3195c7eec5710b0e0e3406a4fb98c623ee468a4d6d98aa35b44254fb99f72056c54b872b131a1e3c3a1835304c63f8432b886105c6161c7ee4fe188f63f641718fdd9fae22c27ecc8571faf28847304fb9952e18c47dc8d149f77112429586829f73056c395898d0d721e3c3a1835304c6097c12a8fb905c615f4461886f0cae172c0d18683088214ba7dcc15b10d221543f4884b0b9629bc34d86831da20c7426b84a1099e373427d885b065e02a408b81050b1a33ea7bfc8b90c8a30ba7a4c7d51c4b3f4438f8b309bf712843ef4a0d941a37ea6adcd5b10be37ee4348e8310b9356e3168631141a24dc64a894c941b035c14f862d0c62056c5068f911d06098c48d880b11f22d4c5988d5b0b421d044c189c51f720a92506c9651282098c5064c038c5a300a54bc39d17d520264048a96939720244e54b4390122d0a65fc809197d0a0e404828284f3202413c43cf90120f3a618c8091861330e4048cc2966b202459a499590122652036c80900d934861ce8c6099cf22b432288ec98db02c45ca4c1f817628ca1cec39d1fd1305e06e8c171cc12fbe26384cf125910c67128446873b18343208431073a218c31d8fd6886310c42358bee9837373419888ea97df3a041ce885f073a10c4232885d17de214c16f86910cb12fbe2598fdc977f097c506ca0d1a2528063178f6a8dcf339c5f7443188621836321864118d910c6320839d08620e7430686918ae2159c430460d873a3f54637443190c625441718a36873b18ec7f784310dce3f643218641073a23ac232860d1c2a22f2306c64308ca1a4463388be8bc7306c151439d886219044a884310c8622ec0e780d70dce10c460f8fd911d637ec1c78f7f0d1e3d2416f8ec1102623f44a28a01081e373430685a70b420e742508ab70fae1f643ad878f09ea178c690439d8d1e0e745df8fe09bf7190c6fd88b107163aca6fdc2df0696243a60fc6410c863f643738dfb0862307c1c78fbb1fe63fdc2328e151186132c45c4ff78c8619046fd8c1f071e3fcc232844707020fb470a88c3132222e27f9c8f311d21194772c4cb1dca111a7ddc6e70c863f643208dfb183e248e01c8922940311947c385491401248e31889229bf722f434888ec983f391c47088b10d230b7c51844318c8218ec60f84308c1b103c31686910c1937b62318972983f3f643208c1f0c82190c6f686e694eb271453a4ded94620b7c45e856708ca195a373c6430c823fa46fd8ff31f7622f449d82df12a21d646f686e712213eee46585191f763fcc7f486431bdf22ec6f789449f7702c431882a501623fcc7f486430c5e1cac5b289d117c23dac2508d110162073c06b8957121e2e0c45d813d1f753fce7ec8641189537ee7ec864118963fa432186411ff619043218fe91fee30e416f8ff3127a37ec74c89529bf7259416f846b08de252448984b100722e846fd4ff39fe63fa27fbc1cf1ff634447fc8ff7064622fc4588ee10ad2345c4f788b89ff722f44ad82df143e25427fccff7117e288c45d4ff785be357c50d8ff58ad2254a7f9c5691abd)))) (q (q (q (ReplayFast.packedGroup 6 0x133c2e486828d23035c14f8690982b025c4aa809701852f9e1be85cd0a5d2cb62348b2c964f18bc3188ee6943b02ec50e49f58b7a2652350c9910d4227d2575c5211e460022565c44d094202646134a6b90ce218431e8aea941b158c2af891291c3025c693475381522da2348c4630c8f0dec68a442b9bda133c263851b12590e266308b7c85872384431412b8d361a6427785f300d9025e1ce80970cb604ac1618be7179e251c3228e7f11710b0e095809714362f3c4a2412b82560b0c04b865b146210ac73f885307121a8a215c39d12da250c1c4c0b1096230a2095c12b0586025c32d8d591cfe3474351412b873a04ac04b865b11ea28c423789190856073c1c4442b873a250c05880d70c6221ac01c8c291802128409e8e228713025c1ce886b1d0e2562161c0970c5e18c450d8d59058624e40588c0b0962255a161c675012e19642b78d590ae2286c50685690a6204ac2a786491ab61cac3ae8691073a254c60a83890ea6191c15d82c311d50f6e21586988257025c32d812b1aca192404b865b025629ac46f8acb08ca19642a78e87143e11ac318891f126e217c7c0894901623024689803907b52b2e237846b121929ae09580970cb629ac7438d6494d7025c32d812b1aca025c32d812b08ca29ac32c854f08d618bc318893710be02c4605803909422c9c5654be788d6253a535c12b012e196c2378bcf1219283604b8659143615bc487412b8256073c04b89af0cb2161c6ac8a0d14d63a1c6ad8be712a5356e3188d13127128364858909141a244a5f3c15b0e561e3c7eb4a6b812e04ac7438106825704ac535890f17ce2182535c09703e904ae0ad80970cb218c450f857b146204ac432893d122600e4600412b8c62356c535812a9ab7215c48582631c7104ae42c87e9025621726acc0971461352e09480e0894727dc78e412b82b602c41ce862f0c6238741528c0b006e1cac4c684a316ca1e3c3a18c6d1cc22cc409584e104aa109266dc2331d190e8e28c8f4e820f0e744ac4097820e0b8c1d180968f5719144884097820e0b8c04b8d171efd0e8e2be8571183d025e3188cdb012e041c17188cb0d45041e3d583a3020e19546b347ab8f5634763188cdb9a261cac4e8862f1a811eae6ac83a38746041c32a8097152e18bc31885190d4602c46058d1709421eac42984b11403251c32288b88f571a6c27687aa87470e8c43083a305be23ac1d1810708d625146ac86311a261cac5b280b11de21b9e237890e8a6b2b244a943a3820e195404b862f0c620e8c42e8d131a2e1cac6c2885e8a67097c59843a38a320b7c0838655012e18bc31886e70746239c29980b11a26302c68b872b094223a44e88acf17c223ca1d1c655012e18bc31885350162344c605872b13a22de41b78a01096211bc23580d7053e3e444a3890d0ab600e4593887f0b82329c0c38f350746092c203862a940318c429a8d130e562d9431780b10caa192468b8d0f14023bc446f8ee7129114d632a80971a1e2f9c48543a38ab618c4151872b0e521d7435b83a30a6a0772593c18f04ae3cd2373c51905be041c32a80970c5e18c43738b2711ce02c46058d17096223a2593c10705be146437386750bfe025c2358d5a87b72fc43958729131a12ec2548157028a2d944e886b70faa39dc1ed46e78caa025c317863114d6239c47988ed0162344c6058d171a1e15543958729094223a4373875d0d6e1a0c60a80390b9614d46df81de940318bc31889171dce244a083c657020e280442786450d22218a500c0d7053e041c17d8cdb183e041c06b829f05f6336c32b854f012e2a5c31786310ade0b0c45d89390162344c703872b128a243c5b289d11706280409e84a1164d0b0e3178631121e00e449c80b11a261cac3948c0b12ae22ec5b286b70942037c34382c3064635b40ee4cdb869e025c3188b8514720e3437380390d4602c4689872b16ca332c06f485392be191446147ab8d0616e42e483ce8d4722dc322893a820f0b7c351885311d618c404b82df11ce344c3958b6501620aec54b8b8514720e343738c511706053c08346a38cae025c54b86a310ba1eac4304a0d8c62344c4c687430e562d94058862f02b638745ca82a71fa20d4c477c12904661af23d5c6311a261cac3c78575170a28e4432838d18a2217c0ad8fd88d47195c04b8a9701ae0a7c4778d1d0d461eac49c8e83141a0e346288944941b16045818f908f5719d406b862d0c6217fc1318a0d0b1625147c982a5131a1d0c3ea83530cf604f425087aa8d47153c06b829f0c6215d45c2838d0d463e4449e89130162344c27380390e5611645b28d4a8d472e141c686750c5a18c41318a0d1aea344c3958729131a2d944e886b70eb61d0c3ea8d9f1b860d4c33d8e771b36048425483db816218bc5bc8d9719b60f6c35182370e9a373c0ef4d7598a224da68ec657152e18bc3188ddd1a3a3564689872b13a2254c6848d8f0d06185c2da869709da19ba6acc0971271347632b88ef1bba025c49c86311a261cac5b280b10cae17fc2c5854f012e2a5c3178c0b094234746ac8a0d12993566394875b04c6356268ec4e71a3a143409e83ab1ae928362ff84f31419377632b8097152e18bc3188575170a377449e89130162302c01c8bf10942387409e8d1d129137766ee8be780722f9a565cacb10fd2f9e3188be69bbb) (ReplayFast.packedGroup 6 0x13e22a5c2a70c76318227dc4ef00d908762d5804f04390a9e04b84fb108a0a9c2a5895d0c8a315c460454b89f6349a166c0d108ba152c1664a7582ca057c03646a387560e3227dc2a70d4611cc27d46a3962a13ee04b8a7509f60b7c3518e7f012e29d470a84fa8d471a8c5c4839894eb2e2c36843a5880e0e92500c96d0c86230a3d5c96d0c82257a351c2f705be2cb229dc5bf0b6624b21cec4ed0d2d0a9e153839d1182191469542a7873a025c1538b6109f60be42398a37183d13ee417864510810b0e07b80fd019e00f403642a7873a0a9c29d847318622d8467382c3071a1eac27d88530d462b345128c1e8d4711cc500856104c6103c53a86a3185212c43eb87d90eb61e3c64d4a7584c611cc53a87a91e7513ee239865709f62b342ba8c1e89f711cc32b87ab071a0b0c2ff858b09f628066288a0089f7098c23986570c62103c61682a5013213ec72586a289f711cc7dd8e170942135c0aa8353142e13ea3d5c7ab11613476581894496c30e745b04ca9863a1a125b0c53b16c22b02618c39d17f6338c60f4c298c5a335a5fdc519158114ee04b882f0c8a2b7a1cec097073a211429d8b5b85c22b2e0688f27059907160e282e105991e7e170879e8a770e74478853b16b625a404b88450c5a18c44aa8acb192a24fa565c4671db62b2c1c64b5b90ce2d6c4aa4bcb8a4624b25adc95d012e21145e5893f16b6063c44385cb0d06128405a8c2896b7025c42280d116b6258c593c0b5164d2f2e76d842b07192d6e31882a30e521adc5fd8f368a77349c1cec39d05c62d6c239853b17272bac32f4b5b9d1223ba3cfc2c718610e76153839d17021e7c477846b1afe0e34628479f88d628e4477846b09ce0b9429d8f170cbd0e76153809717260e746258832873b0e7462588ee8a7711cc5cc439d8a760b941ce453b9a3a025c317862d0c6220a441e88470a76210c2ba865708ca20ec258867b0fb61f544f887730546276c21b8187195220aa29dc09710821f9441a88390c5a14ec232846f107620dc258840f142219ec0a4815d0fb61f5c4f8875b0f3e354a29dc0971082155413187e5106a20e431686310a760e3441b840f1796169c2d08b5b054a0264690883b09621e7c33d8a110fae05240ae875b1aa7354c3654d219c2e1134276848c8a77155413180970fca20d441c862d071e2b2c41d84b10cf61f3c3ed89b9133227c41a98fd10f3e04843a786cb070e08dc2f0853a959718b4318897306f62b2a68ec097189620fc6258097105220f468e8465107631744218eed164d31763188c5c9a3b025c67188370c62195c2ba8843185a0a944ed80991056172c7768ed1091a113262ec2631c952e4e5c9856711de1526239854898970b945c44b938a3223bc1728b92985b098c20785611f711e7e31882a50546005c052879e96b7098c3168729131a1d6c3a187d516b63f441a9867b047604847a64b5b84c63932153c2a716b625864b086410c8622f25adcc610c8630e2596c8490c8620ba575c5710b0e0e32153c2a712aa3fac4b5454996b615245cc4a97871a2e62470c8e11d8129061728c5c8da3025c62e42a78da20a9c4a8864112b10a9e36882a7119623be04b883e919711cc068865d11961172470cedb119715245ad46d1854e025c28c8399073b11cc06887591ec50e66424864110810a9e04b82e51092041e3208ade812f025c1cc8107073a2c0c15344538c7e30e21cccd2111c20e64083863109ce2cb436885ef0a32356422946d19482041a229c0d71f262dc21ccc10708c22baa153cb7d12d5041e0838a970c7a18fc1538399117a0b6c78e4399952e0a9c31f86d0854f2a5c31e8c2f152e18f4229839912760a9c4764399952e232c62d82a78c5e18c4689872b13a22de44c687430f1e2d940588107039e056c70e8c6d16e20d4c1538707073201d447748cb88a6232a60ac12d16912a5e22980971296347449f4453982a2a5c31e894708a618fc45e810705b618c4054814f054a1cac5b28fa6982b025c2298a97020e257432288c105b63caa54bc8e10c7e114c368cc39020e07147e64453982a18f46258c150c7a114c2a6cddf12a1123628d869088a7305431f8c39152e12342f781070ada071461d854d0a3225140ad86d1013228cc22982d0891b30542468c2c9ab7133c1e7448d82b618c428c8c3b1ab22dc455f80ad013a356408381cf073a254c119815b0ca61f1c3c787070f921aec6d2863f04ce356c09686cf0f021b7427080cb091a03845ce86bc9ab739844874d5992a634562ae890e986b0ec4535c377079d28463168a1117391b4631882a50e562d9436880dc8beb133c29ac4c70c11041e083809714d5041e29a8b03020e14d45818c348a6b18bc3188535016217d4620c4bf181517d660a863d0bea25442fa8a97182a2b246668c150a6a02c43188b708beb2a5c60a8535016218f46208947129a1a6434d85f509da0f3c2e48683094230a2620cc150a6a1464058863d0c5e257c5938d4112b6265c2af8c40986b36dc60a48738ac6243a29acc150a6a21cc49c4ac18a421e6a348c37d079d14d654b86910a691d4e0b980088a6b30544a2863d0ea62b0429a89509583157c32987c90d7602a45c3890e8ea718f43a98950924717ac1e7475388c62b245608ccd0182053c3a94691982a18f461a86910c7a14644918910984f)) (q (ReplayFast.packedGroup 6 0x5760c686a50d96057412e8abc81ef26644f8835319ce38e205fc0bf01ed28de5c98a8b1c2e117451b813913f613c2806c3371185402e1468c94a013229c3e088a4829313740a44ff5814a3fd2803c07d09fd285e50b8a029bb702946ed500585f228da782c2ed06363c12801c7cd031a0a8a758c7df089a0dec1c68e1708ba04e4758413382662aa2800c337111904ce09983371bad3ffe2ef87949ffb10bc0644ffb9ec60c6c1848f5505653fe674c88ba9fef228463388a29f87198c258867b0fb60ce44f886cd1f8602427fac42f18152bce0ce8af29f773eec4334ff18a36216a7f5c07709fd1eb658c87ac9ab7131c6ad4fe194ba00227ecca2312912f5e05a8bd7087210bc7a34fd7816a266a560cac112a13ee67dc88809f9b313c4ae855b122914b6296868496df0cdc45b407980f22dba7ddc7c110d13ee60ce879a9f4b0cdc4274f7f866e22f27b8c33711613dbe46088b70f82230a7b5c33711813d8e19b83311155067e0cf87909ebf1aa473d4eb79d7e19ec75b86ca9e9b302c21684e09e73097c544413382662faa56bc58315ad2ca618e85cf0b761a1c26383ce953f0b840688a9f165103e601280f882672dec0994401953e100279ac4bf1b623c9e3ed8b468e171c2c29f4f17898e133c7114ef1817228ca76fc9571242204c47e8ede91db0c74436413391da04cc775c2e50cb53b9e04c82aa859b0b5c1664edf9dd23b6e6d887da826704cc47680d108ba1004290c5210a3a2542767c7c90c993b2e130815d151139f618c888891d3250447487db1dd123a64f889991236202c47c8d9e826704cc474894b10be39f46ba889c9cfb203c47d891f1d861f246d8c99913e2367e6a98ce799ce0a4c7654d53867234846a98352986312e47b94b27964e2552616c25710e1307e1bd8577076122464cc8d648f4b0c6c1594133971a04cc55443a9969a112a099cf0907520b5c4528867103a240c4958133013229dc0aa87a512d23ba43ed899913e20ce419d835305560a941308e7c8f4b229404c8693110e0c7458c413381a222441d4893f11da04ca1d4c2d70f4a0ea46168c1f01323b0c3e489f1139a3732099c53102650ea606887a5112214c44768c31026711741c6845b0896113424c83a909e204cc07a47a585ae2a543d28a7096df01f427e47a59d861f243df899913e227143d280e716de14c476187c913e2266404c82ab031e05546cf82a510f20d4c43a87ed052636c23d2c0d11d861efc4e287c913e226643d28b6f82aa0d4c1308ee9125e24144108f710f1a064c7678ce68f4b23b42ac8ec30f92266438a87a513e222442988d9f10fa1fb443c887502aa11747b8838d089a0dec6b647a584ae063c6b281e1027a1e92448cb6f11e20b5c60388909c7309843664e238a360f3a5b7ce2311da0b5c06888a50c9e1ef44dc884d0ab211741c28b6f05a1388e0688531180e219c0aa80b50966152c1988bd512d237343a08d651b3e221a706c51d0801381e5ea87409bbf3e941684ddd931219ea3d0c7a10bcd373e2be89449b7f0cc44694db789f21b7e36f878a9b1f1ef432748ed96f623b24d8c8271bd626c44ac4cd78cc6335a476c8ed1aeb0b5c5c648ed9aea23b423988f091db35d44768d8e8a9712fc2a54d8f88e6252a6c2ca1f128923b66ba88ed08e622925fdca1f113d23b66ba88ed08e625aa476cd7511da11cc43348ed9aea2fec476847308ce24fa476c47302aa12cc05a83311b9a2f543a0835304ae221c06888ed1b1d2f564c1899717a9090e1218f389aeb35d444888e908ce301c4734d7581a2361444e894f123e23ec407885f1aab2cfc3e489f11936339c19c8d54830306046ba4db199ce354a6cfc31d1b1f2c646ba4d859b0a060c168418185a206041844d8588ce29cc603879c9aeb0b4418482430391359e0aa8eea9acb095c1a94d559a422a246a9c2610f1934860a081510d99339e7a38c6099370a4c05089a098d30c7452d4c619ede0a8a62ec257174d316e19888da98a316f44ac4c4d8bfe1aca618c33111a130b6198888e983f0cc44284b7189e2117a5b0c33111a905260a484f88f83198c3e042a7854e0ada597c0d11fe23832593c19f14ed17967af85e50d2923b60aa80b509660cc46e6854b12d20c74368c8870d27095c6aa454b816a198c64a86371635024633184b10cf61f6c4f882a30556024414880b71b610a9e0cd8a76838b056c31684b10d25025e0e282a70c7a152c4a38b7d012e210431f8c4d1179152e15381c50c7a18fc45e80971082034465e82a70c7a071404b88410c7e22f42a582e101a22a7c634454b854e18f40e28951054e18f40e288ed0a9624ec368895b10c618bc3188b2712be12c461487250fb61f5444189f10ee627fc15184370ca6061c1b7854f194d1b460e282a70c7a1b4449d854b12a11b460e282a70c7a3174431454b854e18f40e280971082119c27dcf231369114e27d869a838b114c36880d1038a152a594c4011db5152e637854b08a7114c153454b8da2315c2a548ef9c8a0f3a2a5c5190a960a9c31888ef08ce11c44398b71016a24e22a5cb290da20a9c31f851911762cbc2a54b2998b62d8428c86d1054e18fc45d82a70c622ca443980b516e12d8628c86d1054e18fc45d894501a20a9c3188ed510e605543298b710f8e02643c7893908b6135c2258acd8942) (ReplayFast.packedGroup 6 0x20a42588337066220bc6e68b470fb626640aa835304ae20ac757c3191f011d4e19b888d026620b43a987c185c63c4a3a9c84d114e12c45a387db0faa1aec3b98cf50ea626646e1475386720cec19b889711261fc43f9878d0d961b6c0658b950ea63aba0ffc091202240240ff83371e061f047b78f2b85aa3caa7ddc57912a93c0e78188c283ff04cc8088ff503fe3eec0ad8257203212c450c8b46a033095c0ad8a8912d1397601c856303c107fe0ff8869172f379443341ff82b61bac19c833b066e02ac25981ff1dd2379455a87d512561d0437287731aa639740538df7172a1b6c5cb41ff82b61bac0ff8968a02f1e3c1dc5015863640527c0c0bd1f01405680a8308a0233e9c78590109eab3d5415c501585b234e4163897a9fd71d0c3a386ed0f1e3fac071501386d200441318e7306e200ea4e4c3531392045a808c3311f4e373478386870936391426843c185aa2b4a0ffc15b0c9e1f1c3c784ff03fe01f454441ff82b6193c3e3878f09fe1c1c3df899719ea35843e486bb0f8a0ce419d8331066e1e3402f86cb0db61c640658b9501c22a247579013130240440e883c107a607fc21b86370da9404e0ad8d9308294046369876f130200e420c4af195e207aa7ecc51b12a91bae40e86eb1b49105619d833702b62cfc3e483390f8e1e3c3df89970d7613fc67a8b45082a1e3436d80cb01c2037400686bc9f8709142fe401581561b9437686f7132e1d0c08e843f06a60ce46e1801507be095c3624fa781222a52756cead10593e7e18d8309030a1eba7cdc31b061205f43d74127824e20aa7c0c2d905693ab619888311b7f0c6c78386850d0e391424d8f53079d23a62c38d0e8d8308dc29c409181222aa22d7c43f09fe038c03b8d9d072e106401d86c10edd036e37786ca812316bc06d8091126e0cdc45b88e915ad2fb675f8f9e95af2174144ce891271024606d85af051202440588bed123e23ec407894d12920cdc19d833911723ab40c38f8110be0b8c16580c115ae21fc0c68195181212ec7cd86e501ba055c6df8e8c9f37271475f8d9a95af0b8c16580c101622b5c016814d097e03647b986e49f03203c47d891f1e693ab65a78dbf931a1f546dcc4bf168d2fb62d780db01223a0c19b88c317da0cec19b8e83125e208405884b317aa1d043728d531f3631b25cbcd3f0006032a3e1c03101c50246099883d108e0cdc19d882f101a12c45a387db13321f9441a883910523974048428981b616bc19b833b06722e5c3e1894d11720a2440788fb123e17fc42f8f811b3f347c0c581931b3e2c943ed899913e2370c7464d9f8162169c2d08d9b0e82370c7468a2b131a12a43ea8b469b37260c7b982a5095236e268fc66301622d3c562898d02ae1f545a38d9b1cee3ab25cbc5af01b60cdc19d83390f8602c47418905104224bc4618b9717db21a47448956972f056c1318b31158a2cec3a087430316260c3768d1f1d191f0e0998839106a1f9441e8847105e12c45a387db133220344148fd101231f0c048480d9d1220fa3e1c1931f850a26744894481b716bc09982891076036c49e8f09126e056c05487c3063a21f4349885d1d262dba3e1ca231271036e1448937026620ec2d780db1e12056c18e887d1e020cdc2998f75015222dc3a1818f0dda2174105c2e31f4d036e14481330b5e3c2449b883b066e22dc3e1830b01fe0c24054815b10fa14cc349874110ba1bdc1718939022e2fa45b984a101b6082a144c5af0266367c5cb880d107a0a244a480b110fe053419b88b91d261a4c42f42898512203618e8dbe851317fc058887f04be05347ba8bbf0d260d4c19b833b0672061c0c681950526217c3a188b9128a203417186ed0afa01bc5f48bed05112e5e6cf8b971fb2251237fc6871c8a1bfa5cbc1331b3e20f42d78337066222e46e6830b061203fc0f9814d0bfe02c440788fb123e17743a086e506a603747c080c1172d177605886f713062f540898d13169e128425584bd002618d414882930d161aa42cf85dc9ecb344c7b28b4e9c73161c7ea4d9f8266367c058815b066e0cec80887410dca1e241a98e39172a038c38380750f1a3e6e36d8f9aa02302c4807c4b317a93e6e2598f9a8bbb17743b146ff98fe13422eec5dd0dfd367e2d78133066e20bc1988dcd1b3e0c744158eed02aa12cc349882905c626bc5458843106e2e7477ccbd50f11367e19b882f066237343f2883510720c2c07f8ef914fe210c77681550966045c37c86f7131a1d043c48d9f173a20a441b82e315153be61988dcd066e20bc18580ff10563bb40aa84b3022e1a4c37b88290e820b8c1a989af1df13d5e4c18f569feb21143e088468b5f16bc4a5893f096604cc2d78845129624fc058815b103a2f543a086e50f120cec1a98b95066e39ec36d8f9b81962de61498ff48b5f04cc2d7883d123e23ec40789370162193c3e487bf13e21aec4cb89a1055618dc5bc80190f9a053454480e300ea1e322d7c1330c9e1f243df89f10d76265c71c8e9b0676301c41d891b02b62a2419c85af0152268407182911e5f01d40078e8c8b5f0cdc0ad82a305563a441488293015a1e3435280750db216ba74dc36d06d223e45bc88349c73007c4058c6d0fc9376e19a8dda9c2f3cbc1594ddb9f363a6a5c9c3351d7e3e7c74d409381261ed2099c13317d527ae05289eb1bb5))) (q (q (ReplayFast.packedGroup 6 0xb9439ec33711651c2e1a88c6f06a20cdc38587e50fea0b9416481c70e791c2e19b835118720d44385814914820b240e387af173223f479a470b8e160b643d4c2e510591c2e1a882c9038e3d2c539435186a21c2c4348821120a24bc4b2895f066e230c16c82e5114e1c5c423476f8072077a38bc0b10bbe1554131833906761dbc3c687a90e521d6c307861307ae19ac38b47a999aa344a3b7c1571b8600d43a186ed0e1e2c1406c4717829213cc13185550bbe02c419c833b0e2e062c0c98c330f191c5e15589830f511c2e1a8814909e61c2c3f4885510b221944318b1f109a36cc2c8c5df0cc60cc419c833b0ede099c3c68b131a3e3ae413386cb0e2e097c73c87790f9e1f6c2c889f103f60a446894b13816212a45898cba8edf1dbc68fc4bb18111dbe058876f02ae0d4c3a08b3b1a8d1dbe19d83391a3e177c331878d0da61dbc5898dd10b4239dc50587d70aa61d6c20b8610962702c4254867b0fb61f544f887731a262c4c736c0190f9936ce41482e51f492c7e16c8fa48e170d443858819124e240458f900898673d1c3e68e8d085e30ca6cfc9f11b8636ca58fc2d91f0920ae13183390676367a385c35110562c7c172870a926315541318f3703c206d401a803912611ea638687a912de0784309803512611c2e7cf8fa68047008c00e80210e16077a415c2f105b2198c19b8cb5105d0d461a8900d06a23e941a8882b163f0cdc446833711661fd44578f3490573e147bf83370aaa177c7de886f1d3222ea1a8c14910562c7c3f4885510b221a443288631cda2134058886117ba215c60484bb09520b2c0608eaf06760d4473c8bc397860372757c5530bbe282c2d08dd102ae00dc5fb4e6d90ca177c0a483311b9a21846f88a0910ae212c2a98fbc963f20ac58f895f1f3e256a6a3c9c51cee366a58fc82b0292351c4b28eaf1146254c5ee89130072249c40c890101620b2c06080df0dca1bb44c18b1f0e860a941b98dc31cd93abe3318f0901ae10cc757888504ae254c6f889130ab600e435887db13d1351e415814904c615547cf8ff5114e02c44ab8bdd122e0b2c0608d4717353fd632484f311be1ccc69e4f9f8cc632d668089c713d120ae0a4882b1f3e3fd4414884d10d2219443184850cba15ec1c680b50cc612fc7b987e11af232d27facff5171a211a804cf3511453fd64158b8d1f4f1f9441a88391e6a20b27cfc86112ae20ac44f881311fa248479a482b82923e7c4158bed105120ae0a48b7f108e210c42082630aaa0cc42ef88311056282a7cfc65b090a20fa779c58505063bcc0e181e89de716141418ef300d907060e081e89f37212c74cca091e112e662428e988223044421c440181a210042368b989f03066c3cd4cb588da32d27a8c36b0a6d3c6e254867a905728242d4882a9e1b287c41f4e638b52398a781ca7702fa0c2273ec8311f36211a0cfc1a5033d125624a842f0211335e18d8e7c97db03445fc4ba190620c6441545af83423c3220ac24f17d905266dd81490d1e0d3c2198fa683ff056c05584b3139105261988dcd069e1a3c09981ff0292335c5d08337030e3c0c0ad86eb1e363ca418d82b9013216bc16a88b31182193c3e487bf0f8e1aec4cb878f01c6003c25984148b5f056c37581ff10ce216432787c90f7e1f1c35d89970f1e038c0078e43082b056c20a85ae9e53230c16a88689e371a3c0ff8149069e04cc66b8f03030e3d4418d82b901323c6c721818706360ae404c8f0701fe056c794888704ae2722794c31b1e513dbe3e3878f0e0d3d464b480ab1e37056c32787c90d763c6c0714f03869e04cc7cf884697430cdc1988187174237343d28f0310d12e8619b83311b9a061c3d2884712d23d445d088c29ea3193c3e486bb02b6038478dc1d31511335e19b8331030e373466b82d911860c6c15c84330179335e0c382b70566026418d8319108e230c444814d17f212cc0608b950dca1bb437b8743023a08541a94149869e1a3c2198091029212c47a881490d1e0d3c2198091066e223419d833919ae225c099882d03fe0b8c78d884c99af0d3c3478433012205242588cd71ea330944524cd78d1e0d3c2198091029207fc099882d19ae2134743889e99af0cdc19d8339112e3c6a0a4ccd7029207fc19d8339066e3d442588675086630947b7892b05aa3c6c4334f5185de0b6419b8339067622cc4278f1b82b612c45a387db0faa266435d87731b862cc467a81d30ea6038266bc4b10d1e0d3c0998cd702920d3c34781331e270b645f0c337105d05260ff818717c20524258834f0d1e04cc66bcc25108905260ff818702922f860ad84b10cc60cdc19c833b19ae0adc38384ff01322ad458d87410dca10bc5988b9500fa1d4a0a4c4b103fe061c347834f02662d1c3ea87d903ea1dcc3c7883708220cdc4178deb013235c478484b1168e1f643c781490faa1dcc3ed86fd10721f940c38303056e02645f0842f16d6042437983390d9d07fe347834f086607fc7c04a09863228223a9c01f1ea107fe347834f086607fc04890110ea604cc19b8ff51e2620bc1778f1a9feb12c4331815b19ae13fc804807d1fe94026258815b0e0e0cec19b86630cf61f6c3ea86bb0ee6369467a878d0db6032c0558b9499af1e244e28cd69feb19ec4e38b309f0340446c047c3815e1f0a789c1ff012240443a98133108e) (ReplayFast.packedGroup 6 0x31a444348d9843e207449588450662373419b88c10cc222944818db10eee02d4131833b06720d4c0a888d90cd718cc33548d98672087c40e892b0676098c1988dcd066e230433088a506a605443678781120636c43f18777016a052427984df1aee34aa330c8d905ae3c0c15943a3874625944a88661043e25a4497890510420ce419d89f6963f167c30749f78162193c3e486bb13e226640a68be313422d3c00783508cc30e8c4b2866113ee229a335c29d0cd52b2e0a680ab01b927de10f89690c9e1ef40e7833711863ca44fb895f0aa227dc4af85df1cb1254633083a3108e0cdc2c8cb7b11850e8e10f8bc312a2198c21985910746035c05889a11812193c31b84bb0f7a1f243df87dd13e21aec4cb89c519de2d3c6b58e9b087639dc00c8d9a8747164419b86610d1e2b2c58f83a311792e5e65d864c95972c7c565459192a2198410f814909e6240c40e892b172e21142c88d2a86a30a441a84b97843e2d6e19b8b5b118125464a88de5172d32ee61c89749743055c5444b978662198c10f88a51b9a053405584bf13d21f6c4cc86fd06a6045c12f80ff1616221a576cba1105925463308de512a12b2e5bd8ade92a30cdc10f88a5108a230416a8aca8cc319844a8896510d2087c4b4855f0c9a1f24410892f120a36c24a8c66112a2249c480886510323cd24a8c951043e219c5768b1f8cc615445cc49518cc6254458f8c3692a3087c481881d12563cd2330c6611a1a1984632821f172e3e7c3308aed0cc2254461b8c6b8f7e27146dc4951843e2294422895d066e2cbc4604661843e19844a8886912d225947618c638f9230ce4cc8d0092a3087c4a88bc39bca258a4a8c21f1f3e2e5a330c661043e05244a8886910422414497896912ca211c45383370aaa098c76185df11861ef43e487c505ae1f744cc875b0662184c30788db080e0f5c50488891aca05040a8813d067219ac6bb84d708da14524a8c661043e198c4a8886512c62c7c761495192a23e94331821f066e15545cc88c092a3177c10f895110ce2134414855105ae3ef47cd49518bbe198c10f85551f7a25445ccc64d163f1efc4e289e892a32294422888705ae3a62330c957043e37944aa41e583ca18aa10fc661043e25444ca89f9866e31aa4cac2e31d023c72330c1490cc23fb44a84661866e052410f895113f22654744886f0cc235fc7b849958b962652330c14912a22c7c10f8e890afa19845f088bf0bbe02c412f814d1c260d4a330c2f90cc127e610f8b9913f20b8c7c28b1f029213cc19b88c311661fd445785909733087c4fc82f905c62f824fcc14912a2087c2be89f8963f087c4a88e8913be4002042c57d05de069404249f988d619724a8c68f1e9e052410f82e3179d24462e28ca89213165429248df85f20bbc4164717890238e2336c28d1a250d463e68e8d028a19b210fc14906a21c5c4fa8f09043e05241a8871711be213448480b110ca3edc425814d04be0d4c6bf88570a32218c2ef8e12921320a45c08fa491bf3c2418d86870d0a391426285b910b51ea61928a6e8e2f087c430452d8a5a212c6b6825f1ee914b618e8ca9178616ec34384c510b5087e0a4852d1afe052410f89f90a5a12045d880d7008a3de44a9895104c6177c19b802311fa248438b88ba843f0d440a4852d13f2035c02284331e121ea43428e451222237c4848309017a087a4fcc1490a5a35fc5cc4911841e24267a985d28f530c6c44f452d82920d443d4852d13f2242447b8803163e27d428c891312220cdc38b88b0963f243c4fcc7a902920d4429680b100722c7c4fa89f91b9a0a3c6ab49f993f20c746b68e94963f30cc7848fb7007237dc74a86ed031e1d0c68088848a5b1ea40a48351163e14b444a89f51b96228a296cc63066e0cc44588dcd137a0b642964c639e161a1434384c51b961c6a58fcc6302920d4444f8b1f1e11318e48787a91867372c4a94bc3899a397a520c89f117629044a845979ec63c1c18486870d0a391424d859711691ea60a483510f5227d45e187a902920d444fa883e963f0c6c4fcc6850d0e39142da84c5079d1ea60a483510f522c7c28c8c33090a2e047c28f710ac20cdc45987f5115e22f42ef83311b9a3edc437818f06760ce413181491b6202d43d987e3158a183c309813d02a216ac203866b13f21452619c1490a32210c41b88410ac2098c41c88350fca177c4ca859f0c1e36c43d94bc397022c823d4c7a917c205245bfc33716fe2232296c7a5063614b246fc86d1952173c2dd8687098a22623d4c14906a22e04756435182920d443d4864909e6237c68447a98a961ea25ccc149163f0d3c41f8b811ef92c4e6c489bc8f530d443d48f190ad226f458947a98f52035c0a48351163e01162408d3100892c7e1a88b1f1fda052258fc7a9163e0524235838d1bf12c7e3d4889f0cc62fe40608b05829a02ac5e189e88f530d440a48337160a15d458f89bd0f52287a58fc82f111a12141788e96960b1a3c7a78149160a2e044164b0596fe0b647864145828a34920dec17503791c2e376870f1a9d0d463858d0b06a11c2e1a8870b18c520ae4cc8d9e802b053425f80151bed1c2e1a88c6f06a21c2c28c89208e171c2c1a88b050a3223f4409882a960b0d445828b13866e30e2582c519113e290616c82c9038e1e6a385c35102921c2c41c89211732)) (q (ReplayFast.packedGroup 6 0x45a24bc33b014a02ac0a68f650de21e340258113023a12ac084434b914a087c320864306950c061538115066e0c0404b8641114a0d2e4468e8111410c06010814d06720d4c10f881d1256008408a88a512060534083825f110e0c7418580ff061207cc2ee86e504ce1e3401080ab029a23643f1877706761b4c3c286bf029213cc19b866b01c6037426f87530d2a2de441884ab20250a9e01081150156053419d8339054e18ec32787c90f7e1aec4cb8da51b2e364c426885913ed0a9e368811500421d043a18983132e1bb4153821f0c5e025c3208d41109a22746fb860c854f0a9c19b8021022a02ac0a680d7069e2294180881d120624ac43388c1069639c4100878d059601bc24b46d1804204540a685ff0da2087c04b8f8306a51b466808866854f008408a80ab029a041c18e82a70e82265c1a5821f0c5e025c3208d41109a22746e5860d9bd2345a1a5c8a50da2219a153c14d1a0235141a94115822a0a9c31d80210c9e1f244cc834b020e053419888510c1a0f047b1460d971e21c208ac337020e218c3068c390229218e0838f0701fe0084153863b0c9e1f240a689990696216408d83528b3b16740c285248c1b0c6c0c0c2d5152230f208ac33703020084153863b0c9e1f2435d8acb01821efc4cb80ab1b2e05340718da506721f143ad86fd0f7a1f740a484f313fe041c2ff833b1e0e03fc2b888b312ea22f42ef811b0c2601dc08a411b867618ec010864f0f7e265c0558d970f921aec0a68da506721bf43de87dd029213cc4ff8267023515c616a82ca83030084153863b0c9e1f2435d8acb0182041c18d834b0302213a153c2a71ed60d2c010868f043e18bc3218961109e15c41778a8b1a2e0534458886311710a9e010860d0696219c16a80d7086602f41534863881e283c6a0434b820e008406b834f039e218c1a5864905fe232e19b8ffa8697218c34788cb0292190c1a548cb90c60a7c34788cb0c82190c4b088c11a2e159c52048cb90c6087c7b5486390c618ec3068fee90c7218c3068d270042318c3274863866237343068021039e041c18d8f0701fe060406088630c9e1f2435d8aca90c7041c010826312ba177c2aa814d10c602ac34584a11391218e131859f0c1e30cc3d9460d820e0e8e80a8f08820f17fc1d18097020e19045684107820e17fc30683a2869730e44b041078bfe0e8c31d86411a56041c1a58be518dd0d2e08385ff074619044ca8862820f00842ff83a30c5a041c16c834b0596030416481ad04c632d405589170ac22e6a083c0210bfe0e8c316868f196a1eaa010c021012e1904321863b020e2b84452888d11420b944654ae1820e008431d86430d1e2b844b088c108e60bc47fc4ae1820e008431d864115c62b82579cd7511812b8e5f68107820e0082570cb2f12b900862ff802082bb06540ae493187ee24c2470c2e511c125466b08bd686d30da44a8415982b23faa51bc6411ffd27ae2328a369343025c64d48ed812e2682418c29313d51eb618c8af28e13025c6034661812e30da21ec1cf1f99105e1908f94880316f47a243c588d634c21e1c55115a10ef62af8aee837700f40f34111863623b2052c0a501470a4c15240218cc20cdc19883a3004220bc45580a31e0a22345cb87c90f7e26644f889971a1602d41528637066e0cc445587f5115e22cc347878d12a231847a787cd087a06542508c6910dd028e19b87f5115e22cc19888ab109e157c088864d111a1f244cc81bb10de35940a880a283770c6c3d640a3866e22cc3fa8331115622bc4278111111a0c6c1848f0701fe157c32687bf132e1f2437e87bd0fba27fc19d8339029213cc08d80991ea900863308331014606ec01088cd11921fe40888b7b10a1008633080a303762dec05a83a308021ef43e487bf0fba26644f88715132e0a9431a8cef0042342c0404021803a00843f482630abe077a040c0b513e20a9414982910c6e0aac19d83390f1a020442a8b0d12a20654430843d1786212a040c0b51b62063c1b483bd07860f1443a8081178610f2200c64d0abe15442ae88631daa215a0ddc1bb04ce0544571835283771f9441a883902220ce419b878d15c21c2405a864d0f7a1f244f882a5052206ec7ff8ade8223157c6d88ece81470cc41d181490146044441882e1080104461988b7b02210b46307861307ae105a0deca910f35044641682d516b5028e19880a3111e0cc46ba8830814719841d18ead12f621347c1855f0c9a1f244cc8cd51d5a25ec44b87f106760ce419b878d0e1225ec426855f0c9a1f244cc814909e60d4c09e80a310da0c7418580ff109a157c32687bf132e1f2438a86fd0f7a1f744ff88970fe2224c279846d01a2060429881bd005a03d404c811a8147157c32687bf132e1f2438a86fd0f7a1f744ff88970fe2224c06882d1035a076c6d581890d52028c2178111023525ee18d82d706120b1c4bd87a4892f009c069806c822b1b3c3c0866b09be1a5424b8e73097a367408a83e30c29046e36787810cd6137c34a84971ce612f408d843e892f10b4255849696b719d473e87a48cc30e8c10f88450cc2087c5ad88669a17099c66ac15106a52f0e2508c6892a3318473682a491b327c437e8c61054a044c00987cc82370f7c08d4661843e21141988dcd066e230433088a5016a23643a0898317aa0aac250818f12aa) (q (ReplayFast.packedGroup 6 0x275c00a89310e2e4002498c0150236275c44f857b09e617fc7c1884d002a0dec45387f10046340428c88a106761d143ad87430e1e177c2aa860f0c26167c2d3852f030e24c24ebc01513ae120470582ad17b9275e4eb8f08946f0d0445d49d78632008c0a688810046035c00a89d712a6097c1a98741138a3c3c4ab4a15802a008c06b889b0042087c45186410c862f7c450888d05c63f922d0c02301ae00542d089d797be0bbc022411b802a35fc00a8bfd023500564eb80150185275e00a89548da311945e782e30da121c62be89388bbb00842ee821e8123226c04b80908bbb025c3208ff681231a3c048889a8b2f02a45de43a3898e226200ac01500460cc419b8dcd10e2165c1d189d70bb9165e011801506623734438859713ae285404b864114f9285610f885d11363edc43e814d13d702a43494871866e035c3478871074617742328ee513d60b8c06a8cfd07191776347834f0bba025c048821f179e0b8c45b45dd911a226c1718021135e228a1d1c67505de0e8c2ee48718b2e243c44f887110c1165e19b83a30636165a507c45f026a127a504c5bf0a5d27e62d685a50ed127de254842d1635005600a80c3002a25523d5c9831225005600a860d8c1a146434787ab043e25044ebc46509f527261718f10802b183427d8465002926ae23b80d48a93154c2aa8856802b1a3c1a78549002a264604b8090802b15243068023002a264444d80d705de06945554991843e190428c81c5128d00562a4860d00463c2419b80151216226c49b885d116e00e416c8bf902b62824060887d04ae2fda00ac21f038a203c48f890d002a217a4bac4b114251526306854900451686010821f0c8231922a4c5490b42025c10f83371d1222da2d0c097043e242c7f685a092b726644f88dc30f1a244e7488f47013a39c22d0c097043e217449e8561012e087c47c891b1016146477a85a08de32dbc010821f0c8622fa2a4c68f066e1bc445b888d0042087c2a488be8de33a24378885d109a008458988648de30534378818708d62894489890b113624f401c8bf91bd6340406080991f1d244e01089128de311ac51286f1127a244e493891310320052378c02104c6340448589ab12dd18364ab860d066e22ec378886111c30b8c51848639dbe2512378c8630c1a008c49088fd1026198c14f80d71b621bc2465c5c70c5521c601c892111fa204c4388193029a02a40718bf10dda1f343a18d5290e300e474a4863913e1834347873d1e9d20f67178008901b160c32b473d88ca28f2378c7db0cf6128405d87de8c1b203430686f11272255c39e80229063071445c473d838a2512306c11b0d1e1bc432085491a3222822a4c2e51a322582172c2d9179d046e378864118ca008449c40238236008c06142cd851e373208dc955004718342398863200a218c08d82cd0c1a008c4fc85491061008e166860d0236218c41880970d1e0d3c0998473004627045128fa51f0a177c13183370aaa0cc46e68fb71dc226442cf85c90b72183c45a87b31cb627c47734023859a183408d8863106211cc011900d012e1a3c1a7813305ca285479284c3099219ae28d88ce80470b34306811b10c620c423980231f4a025c347834f02660b9450a8f25098613247f84023859a183408d8863106211cc3358023144a3e12011c0970e7a177c13183370aaa008c457883d1eda1684458466b906211cc1728a25142a21c479288191202249c33548718a9e198c16481ad1e4a128433d8a370f9d20c6347834f106204cc4e08b7e90c718341a78f7d05ca0b240c1879a907b1fd4457873d0cd7198c33540e781ce1172418c6410c862284470888c8237183408d8097043e15245b7480d812e1bc610f89388a93025c347834f0a91046e166811b11351836166860c8da33f7468b460d8c1a20a44068be08c1b20b430686d1108e025c10f883b107e3c5c41f8a2510861bc441e89d7012e087c41d82630bbe20c43d98841933220e60aa83529063393441846f1812e087c41d84cb1a6a195a368c60d105a20fc28c8097043e20ec41f8a2510861b4437888319eda20da378c8410ab620e441a87e50bbe16861318a0b0b42169c6d887b30fb6184c75184131ba11b463318839106a1f94335c4a11db619ea306c82d012e087c232883a859b0b34306884505ae3daa306c2f11e251776465900c859b177430682cd01720cdc7ae82b68c1b0a7c08d82cd16dd17761668be08a932e0409942cd8bba152414f811b171224fc4ae84670599177656f8549853e046c347834f0c8229940998b81127e02e459382b689bf1e7428e89388733379468642a7971a0a9a1a5c557121d0c066f28c5a854f046c42382a71e2220a2153cc6b1d85046e153864302362294579884482370a9c321864100421a3c08d882d1146223445082e519fd046e1cc811b060233fc1a5439985e20b64417434b873211cc69e8581152d0c06421895b08e6152469e42a7843e358a08dcb2d1182258445f84731ccd00860108f08820f048c04a87528043008405582a70c76193c3df89971b2e05343e486bb1b4a0ce43de87dd0676041c4fb88ed022b18d46774107822a225c01082a7029a18ec0838a8904be044418580ff02350a9e08a82a70696008405583010e82260c37b8097043e24ac481881d029a041c1818497110e0c7418580ff1a46) (ReplayFast.packedGroup 6 0x1f7401081130f7e265c3e486bb13e2266441088a7120a02c45a78d1307320a4400c81491d1a05141a9807517c505267368b4e822b3ca477b411399de198c49740818606008400a863b0c9e1f2435d8de51596030419b88c3010215c44344081802a18ec32787c90dfa1efc4cb814d0156266419d86bb1b4a00846f2892f06720d4c07180750d9e1bcc0898acb1aca1f0c0404113897a0a7424a811681031b2436186cf0de61b1402884ab022602540844021802a18ec0a4802101020cc446b89f511a902062c883030102073c00a863b0c9e1f2437e86bb13e226640a680ab159609a41a980e3066e0ce403a8329042a045444b8106822b005431d864f0f7e265c0558d970f921aec0a68da50dfa27c43de87dd1a26045424b42158156044c08b821509422d3c6744329802a18ec32787bf132e02ac6cb87c90d7605346d286fd13e200844938497114509a600a863b0c9e1efc4cb87c90d7627c44cc8021029a02ac1a98da501c60cec19c807504d226043908369112d020600a863b0c9e1f244cc80210102169c19480150c76193c3df89970f921aec0a680ab066236946cb888f119a20ac42845a7829a0cc41a98c2d10a10ca61928331065102062d38591002a18ec32787bf132e1f2435d8999029a02ac1a98da501c601d4306884d10b20202306c0150c76193c3e486bb01560534071899906a627c412b81d3169e21b22d3c31d0b22005431d864f0f7e265c3e486bb1332053405583531b4a038c03a8a7f0042249c04088a28b230c6c00a863b0c9e1f2437e814d01563c1c07f8e43022d0ca653f88d6854f0b54779421f823600846de821f054e046a10fc5a7002a18ec2c88329125e24144108869043e3554453421f866e087c4614369816a0da41cc45df8a460f3a2c8c0150b4e0cdc6f285908b4f169c08d802110860a9e4fa82a6816f177405b81950555177680186a88b4f0ca442345a1816a23b22b7c0b509230a3c476411b8d1e3d3c198811b107e124400a863b102623f4490889f16f63554430452d96f6218227dc86d02221a32248c97b11a90e66610843a86a3128461289568653379400a42a7802a18ec347834f0266052441d421f802a0a7c16b82a7073107165f2893a823700544ab8de5127102ee05d8e5a8123098c12f88670782221a022c31b0d15008e5e58a76802b008c00a80c28047255400ac0150046035c347804508de25f40488e390da23acc1c58491066e0054022846f1c7222ea048c045002a11bc4be8587069e177468b8090808b011400a847b023630ec27d83311b9a16741844045808a00541a7846f043e07142ee8090843f005469986f0838b00542378a3c808b071408d80150046035c24080451c56338c3788a3d0bba24e20e2c60d002a0ca41a881c5187614b410f88608a5b008c19480d706a2005434781c508de124605d8eb0878b035c05d421f86520d4424841c580460d3c048821f012e07121a8c01508de008c06b8a3d078a3acc706801508de0d421e2c023002a11bc1948a3d0a5a2dba194c0150046035c2b78329078a11bc32343c5802a008c06b80450ade0f12194c56f142a025c10f885d134a025c10f88f91016246c01189391fda24f44ad82630aaa0ca22b7c01508de008c06b85a10b4e15bc1c58d3d1355169e00a85a10bbe169c59045df9bda146c4e545a785b2046c19882c91b9a090c18445a18b42005419b88b71be224e2248c863113d0f1644f886112a6169c01143298bbe1f6c1e28a0a810f0dec043411b802a23a400a8ce3002a12443ac834f023611bc2ee80911d1e190c784802302b6227c19488608c8700546718642834711ec0d147ab865622e2194c31d1ada0ca44f588848eb33c2c248c01511d21242321c11b1289124600a802301ae124432187ab08f60dec3ac47ab82360054011868f1282087c2378097140228f40e247598eb2113415680ba8c87190c24880150f1b11ec5c24643802a12442bd811b00460d3c2378643012200543ac82d916dd190e10f852d012e34f40e244918236190c24847179dd202a465c464390c62182248c89f0922005423d83508923046c347834f1322046c00a80230d1e07142488a3d17622584321821f1281190e49c852d843e190c41841c59136227445381c5043d1246237801486a328f4590411b802a35fc00a84810346046c00a802301ae01144a9411b802a35fc00a84810236068e2c386568237068c011811b1e120c742968d6d0653098c7ba41a3823600543d5878d06a21c5c2c38337065212440d18be70a363db426188b48f1b00541a887171641124619b886e86a31eac011811b002a035c02289d706a225944808819124e21947ef895b0fb50d4600a89d70af61eac08d835110d2098c00a837b004614646808f7512be1d140c385df0aaa1d6c58f852e86a30cc400a811b0f56008c4eb8fdf0fb6025c33187cf0fba33bc52088550fd21bf44f8899906760ce40a680a906a60aac152826705260d443c686cb00262364377849094832664680802286530a7c1a7820f0651275e00a802301ae01144a9811b12ae008c43085a791fa204c490895b0fb62c941e2c5a7078924c667189388f57046c04b821f002a35fc49c43c59cee340475187410f561d8a08dc015023635fc44f411b9e16046c00a848113ae227c49888a308420f1460f49318236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf72022c01f008a07e445388a5113a213431f815b0d36193c55e84d70f8e095c3c78acd09f507e600f805903f20afe783831b0d361a1c2778b4c83f3056c199801f12d221a431f8abd1d96193c12b87bd0f92335c35d8309172a038c3e181f305820afc0e98642808b007c02288a7114a22740ad869b0d3207e444f8abd09da17ac2bc8acf049630ac44c4045803e01640ad8433008a0e644ab831b0d361a1c1eec4ed09a10e660d2839907730c6c51143998af2146c00f8969119e18fc55e839d0c9e092c2f985ef0a3a1f240e686bb15e10116022895706363912022c3c901ae06942bc84010a3214bc1f58379008a245c244838d12d2257c2ab8f8908b901664a6831b0d361a6472284ed1245007e00c8059003e10dc454429d80323fb44ac427d816223b202ccb0300b23a0c6dd41d1893a2d22089c41f04fa232a02cc01f16060164089889d0962056c44b8019073204b41ee83530e82271414e80211d75044e00f8b03113a12c40ad87f30d361a6409584d709da13bc2f58899022619a45094113883e007c08986990bde228403785d90d36135c581889d05760ee43c489c50f261aec4cc8787137212c40ad801f0fe2225c3f98019166230a433f824b0466167c5a484110c5604a4426854f01c2074429c4059803e2c0c44e843301ae229402c8f9107be1a6c3e384d7202d016600f8b03113a12c40ad80590cd21d84509863d09ae2cdc4504059803e2c0c44e87f1112e044c15d80588b23002c35e454789ce11ac68b8e190d3a14342a386a2895717ec34c449d82421d9a21bc4bf18110f7e52a8ad087bb007c45188970466097c1ef41138226007c58184ab06660cd431f864f0f9227c433688970fe2224c345889c8227007c58184ab066a0ccc24e86670cca10cc06b83dd1f2210dc741866d123e23ec407898d0e861f5408944378cce199444b87f1112622740ad84b119f613fc3c9878913322714089c113086d0f7634d86990bd617cc1ee8e83102213b427783cf00da0f440378dc487bb135c3f988970fe2224c44e84b107721e244e28c4309de19fc03683dd1955127600f8b0309560cd4199849d0b223a0c336891f11f6203c4c687430faa39dc08980211cf237046e24591893a007c58184ab0666225c44e815b096219ec3ed89990a660f7a24ec01f160612742554393901e247c36987550cda1cac5b2872313720a34058809717e2037416085410a720e4c1c344ab911a3a0c45c449d803e2c0c24e80d7069e10cc7c88e830cda252c408898d0faa1a6c34c86790bd617cc2cf84ed09de0f3c036841f08220bec6c2449d893a227221bc6670cca12aa208c2830b0618aa1cac7db0faa266435d89ff06a603840eb8652810722fc4e7884e803f007c00c841101060e2400c87bf138a2ae446e408388221a34334832d065e2c0c041869b09ae0e5448f88fb101e25242c88300872b056c4ba40838bfe19a46ea864f0ca60c043178c2902b612c435687db0faa1f6450986bb0ee61e3c1fd8da5086e13fc1e9839500fa2eb202cc15b00321ab411986ab00b204b4306808318521b7a356c15b16622a243a089c518511aae258815b00322d241a68739053a1d043c4900716611a3600f8dcc8d17056c25887c70f1e13fc3df89c50f92266459880210cf6311403e86651d51191e75f84151b8228aa2c8c7c90f7e26644e280211cee044c255ca2b1cf23702208c01f1b9a0cb4197832b09560064462896b1b9a19a42c8894f02b612c433d8a130faa1f643b9878f129e12c416c8933104a07d448c84110da61e142708d71013226c22c8c019118a0b944b544ab803e37342558d63097b2fe434d8451147912ae1958b030cd222e424ec15b09622884509401f803e0fec24e891f0733056c0558398893b0064472449786161a6c1dfc49d1469007e0a6801e87130e2432743018c9e18f461742198976169a10ac59b15e9007e25f80ab042a0c0c00c8301156a0e6424b8741025a007c1a9825d04662d2425e82190b210c0625f80ab09560854181801904660c0425e849702520efa180c2150466097425f830300320c0410c85910252125a10cc233097e02ac3ed86fd022e047409282190d961bbc24a87748c8705e45ec41d9806a0d4c3a1870f06522fdc04c81d88c1b1f6c3ec86bb0f1e369460a80828b2300842c885a78b5a19fa2c8c25704ba097c75f8dc70b22105440e89cf0fd1164648189cf10a9020600c8059065200d41a6809f01022fda25ec63f066a193c3e487bf0d76265c4e28da500423afc25e8c451ac219fc1ee8414897b097400c84b1097637145818dc8842b08543a083df04660d4a10ac0ab00322ad425f86f7022e03fc585821487bf12fc05583df09570d4c3a083e3932e271466c43df892e007c25f80ab07c61f6c3ea86bb0dfa1dcc071811d087e01d400583df0d890f8e24b801f097e02ac4f4867f17b61ddc35d86fd01c6047403a800b07c61b1224bcb050c6627b21dfc4bf01560d3439c829d0dca369407180750d9d0e6655a878901050da627083bf08310ca66d78b631b850c064128b03101d0a764e28021132e19ec33f8c431ac219941ee86aa83b30b046d181d884d334744ac421591160526581887e822712ec74f408181961ab439d40218cce3c6a00cc019002a00841804019802a0cec19c80811bca005431d864f0f7a) (ReplayFast.packedGroup 6 0x1a6c1c984ed128e2b2464b8949079e2efc722831d029107662e183ce80bb0efc1884005829a07640fd803b012e1bac002864f1ede07e2002c03b0162099c481892b0076025c37580b10032127406e80e3000a08cc03a86d30ea62d240528293085e2de439184af0ce21ed2002cb3b06a61d044c180a5000a344a017c0b101c6037424e8097005e334c1478d5d0e461cac03a89d10da61d4c5e083b6805f00645a4834d1fa200bc39b805d0e8107ee0ec8b0300760cac1998335016219b43958b6501ba03144e88d71131a1d0c35c828d17e200741a983dd00ea1b2c377810902f90766581894b03b20aec581894b123e203c01d81f98162025c00c81fa83b32c0c0ec88b88103398401b817480bb1f3471b4041803e07e4020815b03fe230c01d80b1057e2594105805d0102099e80786e480bb007c4828821016201741198b3b06a61d043a189830dda029468980dd000b0a44002420b8162007c6698d5d0e56098c5b2820b10d1020600f88c3003224bc41080b1093a03745a480c104ce020479e82ca857f208c6848e9302561a6c34c845110d213b42f582cb0d26233c32a8113111107fe01d866d131a1d0c395878f13a22d9439189b9051a0cd4199832b0032007c49788210162025c020815b18da35c470e8353058201d436486d30ed61e1427084fd1fb607fc4b28bbf0003098c00041ff8d3217642ff85ef0832257c1c8839b0a7d07e600f896903f20aec00f892f104200ec058809700322c0c4a6815b03f7193c4768a890f920a3c11986bb093a3b4c5f141f9803e230c0ecc03b051a09f20e8c7ab11a506c6309869f09f905d621284e082df1a643438771012b39143428593079d024618d86fe80b7166c12285fa80a7055c69d40458802255a01dc04500760cac1968b0300a6225c44e805b012a22941e18090812b0114581803b00a6227402d832b111a1f0442684351a99016e581889d02b61fcc181834f11462b24095869b0d32228426b84ed0bd6226402d88a50c7a193c3e3878f09f21284674405b9c8a0c9c676811280a70cac196805300b6053404a4115885a10e204ac0950c922c0c6c9811110b204545778090812b17fc58188b9116632ec048c0ab02b62e9c3298b6904ce1f2408386fd02f9016e0a6832d0656014c048811116060c0c00f8433069e035c0b7805b094205d4192869b09ae025427c81b110bd02563c4878b132e27fc04a41b1860221fc44887c882eb10cc5818e4502b31dc42684111995e20f204ac0590601024658188bf11722b240ad869b096622f426b863d1b6d014e5818053012a12f4048894b12562cc40ad87410e861bdc376811110ce02ac2598acb022e052c08341118ae203045654095960622e40ad86990d3612cc26b84ed09f21e4c4cc853310de0c94041ce450d0a164c45a40539606014c65784bd129624ac481881d12c6056c564812b0d362574037806509da2ccc3428683064a128444380ab1e56219c6ef80c115961b8c37286f7135206240d8829a80a72c0c45f87f7117222cc45787f5118234cc564815b01061a6434d84b3116222f42f985eb09da13bc01c855b116a01b4722806f064a21bc0558ba304ae1b9437486f70d6e05d44d44045803e3602020cb03129900ee022803b111e007c4538b03113a1a6c26b84ed0082044450b8532808339143428ca5113100ee0208dcc8003017c38c86cf0f021b3435f80e31ae2014c27081fb1cc2000401d4041808a010458182bf012904564a58d9310bd025600f894d02b6045466b853304be1d0c05581ff0dda03fc06e831101822fe404a41158612025408a8d38812b17fc4b48d930d3221a42cd824517ca17ea020c045057e010202ccb071a81014e36787811ae2038c6cb84e109fa398435e8011087618cc30240419606007c410892f11862534199833502b6010466b853304be1d0c3a380ab096607fc376878f172a056427c80950926036c0844041803e25340ad88c3066a0ccc497882101ae0c2418580ff026a01040298869086a098c0ec891716621b34553873f0ea2214c4af89b9070e15545b6405399ba222412f81fe808317fc4a6882312d218fc6c9869b0d322af4327886909ae13b4277859b048a092c12f87c7119e01b42fd88890f1e014c0d08e6109fa08b448b840707da15cc020838b0769011600f8b03008a01644b288a3057e235a0bec4b3022d016600f8dcd00b212f4699869b0d323a4c453889d112a13b42f785eb109a00e445088990ab639142e18ad50222095c5d186e9113e1adc2ba8b230a5d01660558058822b05f43db4059803232bc15d8059112e1fc4452889d1592056c09588a100de18f43278a890f9208cc35d81d080b3007c219805903f2006415d801f12d20ca408a8868865324bc410815b06520e645a4823317562afa1cccbab1b31011600f8b03086601144b288a303f2235a022c01f160610cc1a780451b9a0e6434d869909da13bc2f985eb091202ac1ef448981ae229c3f9889900da170c20f841105f62fea1efc6990bd617bc2ec869b09da01644e7815b07be0c6c47743df9a66245c429895f10d22e0c0db855b0f2a1b8a022c3df119a01121efc01f160610cc1cc83dd008b02ac02243dd9256247c31f815b0dbe1c1a022cb031b9a007c2198399008a240c31f8a5f1b2d0e66461888d03f30c6c34d86871c8a)) (q (ReplayFast.packedGroup 6 0x2ccc2f58dd30c4613bc14141d18002358c18085ff041613cc0ad81d11282222412f85330e861d1c376878f0526229c0548f7512ae061c2be8465182e245c6f6837b145214bc1f885d4852700044a082ef12ae15f476041d18972074443784b903a221e443a87ed052621b414680a9054a3dcc4c687411e910a4e25c81d1000221f40ad834f01ae0bbc556887714222e7478a87870f2626e44cc88811662021428c86070c0606b429c8efe83a316a40e885328417000414e814d05260bbc1058e331b9e3b02105c20b000224dc1778bce8603358c000830112820e444b243019ac60004180887d07222212180cd63069a000418088b7072222fa180c38912a6273c180839188ca20321c4cdbd139e28942328300869b00041a68389127a38ec4a443898002035c56483891d1e2ff449b4389871a38647598936869b035c2c18aeb1d6624f2194c7630cce3a72193c7cd064d02b62d4825f0a662d4c3a086350cce260c4e282a5015a3afc33c867f0c6a12d43b18327854a02742ee42fb8a662cc44518901124e206417d43018002246c40588f911360bec0ad8b310e82260c4e2899d13363afc0c68195013a1aa43578e9d0cce27e44c984b51c110bee19a833304ba1c7c4e982e5933a06344ce81951d190b1e19588ba857f000419588b6853b22dc45c8e3b0afa22ea149c20b0526253444e887f0b52097c704835309421d044c1899b01321f7a149c0d71c7611dc7ee426784be3c84307420b8d1e00041a7891b101623e443e8941126e226c78085a906a638243a08745130627143ad899b133a39dc33c809d015a063449c86670bba35fc4c987a312160f5430a86110aa617a20fccdd90ea507964bf806c83a3271c33f4181959e13442de8ad507ce079429741498d062ccc06dc4ed0d35032e22f83ad0719025632887bd1372386a02cc38d00b102460038ee2807700ec0158e1881070a3414788aa80b313b4507404f8e3619bc2da8952808316541e7403b979e3af417d402f8b02196200fc57d0f35006616382d50fd500161478c0a8003001400c80010576007c4b6803b115202c4020804f18a2259c807815b003200144838933104a1d043728b31046600ba027c04102b60064002801f12da000401d88a901620aec34184a116f22f543a086e518da038c24e80cb0db61cdc027834d04662cc2027cb7901961b6c3bf8bd50f120cb41478f4d0291010600c8005003e25b4000803b115201044a78bcf053a0b8c4b3886b00b21a0c041888b031e2a6c02740838032001400f8d0312d901660028019129e128400c8005000200ec4548041179e0b8c43580b117aa1b946fb804f923235fc4ac4041800a00644b5803b1152000415d8933104a05340fc403b80320014000804f12d626f416c82c90a8a060c01d8527121100ee0028019003e25b4219803b01222374027896b000228f42378919137a0cb44a7815b057624cc34184a100821e4c5ce8f30809f0064002803b129e10cc00f896d012223740ad8001009e02544358be516fa02ac197832d02b60aec0028019120e24cc412864f15121ef43e487bf0d76265c5ca80e300ea1b4c3a98bc11b19013e00c80050866007c4b6803b01222374196894f02b6000415d89330d06128402087770f920162020c0ab0d760104071403b8002001400c82e512d6001400c801f12da0534000803b009e0c94445808316fa2f9443580959b260252041c019003e00144b68f390129013e0c086871c8a21ac26286091b2616d44b3403b800a006400f896d015600ec46e814d065e0cb400086850d060c9425084cd098a222c304858d009e020c071404f8dc61b9437b8997023a1b5c027804b1b91020e15d8005003224cc02087c907110106055814d0d761bf45658117023a01c40834001803200144628433003e25b419588dd00820244454828d0162253c0ad8335066619b470e87230e5626345b286b913a21e3c3a180830002025662889668003056c00c8933104a14cc5988fd10001020e49988250d0612846058117023a125403880da8083006400288c5065623741a7801f12da035c01d80411a2e2f3c5e682fa8083001400c88c50656237400f896d007622a414680ab11da25aa01dc31b0d0e391434284c51ea61822002c14d007600146e68cd30e561e3c5b2828f065e0cb404182bb00821a6c26b80951c3a31b4259814996f213dc1fb80770ea5025634c8b030d3613b404a8811123e13bc6e68cd30e561ae45b282bb0162037407181d1079e082c0a485cf0d0612845bc811d00e21d4a105c29f069e07ee107832683a3164c2fb868300da12840378b790ea5001601d80b1029a1a6c26b800509662f543c484f8800b0014020803b0162020c0a68b0302de0c740a481d11292097c562818f128a3a2442f41d19d2634cc42f890d031e1882041c03b0082001434d86990162020c6e6832d0656334c45988af0fea1cac58184ed09de2d940e8815b03f600bc45f41fb8fee17cc2f58d3300da0f3c458841f0b862e0c105408380760104002869b09ae1a64058814d03f61fdc58184ed09de22e4041831d10de12cc5ea87410dca1e2429984f7117e101c2f58d33116a22c42e18b870417104442741ff994a0f3a0fdc03b0cda1cac3c7869b09ae280c581803b0cda26343a1835301620a345f88075066a0ccc02086990bb2) (ReplayFast.packedGroup 6 0x8cc25c8c2502b6055c12e80190c9e18c4316863f1806359c3e787db07f604b439a86bb0dfa36943678b490f02138424983070422046200cc1491662055c12e815b1aca08cc25c8c250cea1f243df87c70d7627143c78da5180a3a8c33f8ebf1cde1c1c2d6812d1692191c6e482bb003221520abc149166208cc25c815b0fda21d443c81570f7e1f1c4e2878f1d4619fc33d8e6f09fe0f5c332812d1f5d055e76c886d10f2052459884b902b6193c329863d0c7e300c441886f0fb61f6435d878f17ca13fc425807d03ae0e540fc809b01c505263a08743138a27fc601864e81f3009c07c414586562352056cebf1101024e0908d4a81030ff43d385e680f30f3c1f5844c80b302647054019803200ec58180591112230c4a6815b00f2056c31f8821120a24bc453828d0c9e2a2447687c9049e02744f8833502ba267203cc63f1e72259419588db0d321a6c2f584ed00ba0f3c2cc85ef0a4a06942bc815880b300ec581805910de22e40408079117d02060ad825f0b523ce43168b5280f301e43a189ff0c9e18f464740799662092c03c864f0ca618f42a788bd0bde325c1ce8f67116901e6598824f04ba056c45987f5115e1efc3e389c50f1e01e44558e21010101e645987f50d1e0c0c5a4812d13b90166581809300b200ec03c83330c7e193c3e489f113320bec0a4889d11f6247c40780ac80b3016403c40ad8256051202cc03b0c7e193c3e4833313e217fc19a86990d3617642f784d700b2055c0ad889d11f6247c40782e480b30cd431f864f0f920ccc3e3878f0f7e271435d87bd1372369455e805904ba02b43838fdb09fa1c7c3648f510ed6155c20c40ad8c7e193c3e486bb1b4a227447d891f0159024e581809300f200ec0a681498c7e193c3df89c50f921aec79c8da5157a24044938fa11291024e5818019012601e643f887910ea1fb401d863f0c9e1f1c3c787bf138a1f244cc8b310e3e288403c4093829a00ec31f864f0f920ccc3df89c50d761ef44dc8abd1b4a0974195833502921a6434d85d90bde17ac27683cf07a201640c080e101ba00340b789e31ea214dc15e81b907f21b2c20a86a50cce024a0c0c6990bb20b040b7853880b3251c47f892500b105be34c85eb0d3613b41e785ef0a9e017429281a502b101760c2805c82b31234504414991a62324466805882570c9c0ca8e90815b193c55e87c904ba093c4f8833505c902061978eb68033020401d8001128221f447c880b1236006444d8097160624dc0ad80ad151224f412589390af21a6c34c8caf09da17ac09581d5083e16fc3154019810200ec000894110fa0b5400c8be9197e018c0a488d10cd205bc33c85a902b224f20b7c0010faa27fc327863d038905662cf89b31271052634d8699059213b410a8e1e810300ec000894110fa23e4405891b116e0164000814880b318fc0ad8abd0c9e09743df89c50e3d00ee04088610102016401d800110ba172c6138ed11fe102066b1803b00b202040ac8181069a0b8c7448e811c6605340b78dcd051e251405481a109420a945f88d5d0e5601d412a86b90f1e04740808707173a16420d0c2e30bfe1a1c341822104462fc401681e70386352434c416f863a05ba0c0c081034206046e687c1053a068617781a1064a196c2218a8e83030c7466e8ca91c8a1a1c2dd83a282b300ec02c8d63030205621a6c0591ac600ec0acc34d01031a3c00080d71236202c0a6815907120e4c6e6839111363bb4235893711d235744858255065e02021c8c3251c8a0e44342439380020c746548e4507231a1c2dd877103a90e2600088710cad0566000893d0b8a160c406868315b60f9c2838158807729c46b189c900750df614f83c48077358c01d834d81ae3fca180c4b917390a76195888c8513146c44f403b8512000401d885d1ac6016400088b701ae3bb4000889b19ba3fa201dc03b0513358c0008ad6807700044a080591ac6000442e8289116e266c4c687d50e8623e4405891b01ae00ec598871f1c4a01bc49e869b0d3213bc2f98a5280770a7c1a7803b126d0a26000889b19ba37341958289116d0206147815b139a2fc4395878f173a129c040420b8152266a0c0c2e316e63a4c53c40599ac6082c02c80d71462119417182d90cae212c2a7829d10d2287442f830110ca097c299874510c21d6c5c2818110ad0c0651882e308ca3a3c5128431099e131c658885a853b358c02c820b14620b8c16c884d029a212c3f4885510b211946c5886504be16a40568e0910be12842a3420b8002358c56b805883a32adc4e989cc80b30164433884b0002217406b84651e7e195c432854f04be2c0c42f85330e8a1d6c0c08ce510ad06062078f3a80b301640c0868f0002035c4748ff31216246c405887d116e074444d80a9041624dc68b8aeb1c31074600089df127106060e8818100b10a4e61385bd159e3b44220418181ae3fcc06b8001052613cc49e85830cb224e4567877103010a4e0a484650da220344a44149960624da02cc1d1110e01640a4420b8a661d0c37687470f1e05345ce84a7052501661058955000224fc2158001127e252c29987470f1e1d0c376814d118224ac40e868f01ae24545ce84a1094e0a4c04c844f06fa146c28c805912590a4e73080e31b220ccc040420b800224fc35089548293000449f89631f76207c0a484c717de))) (q (q (ReplayFast.packedGroup 6 0xbd40f7827503da001c74389bb035508a62be8814827f015440f82f7079601a450d84aa8123205409f8091079601a428c84aa838b15ec40a413f879200ac013845d00aa207c033802b004e11ac5b840ed80aa207c033802b004a009c52284f11f91024601580250122153c07687eb01f208a440240ed80aa001c076813f14a2005441340f98ab6110a048c06900ce018404880f914a6015441380150ffe207c5dd81c481f3110c02a881f0122209c00a87ff079601a429885fd04621fcc1bc809901621f9c17b80f886f303b43f58431036e015440f8379145e2052118c055103e024441380150ffe0bac21a40f980aa207c23980f88123015440f819f01220bdc21a4091800e02440cf8231100a04fc3f5843100aa207c15d8ac90a9a06dc03087af1e7e1e7440a8a1f05d61fcc14680b106f23da40c38c7b09f50de6218828d049609ec3f7818f18f908c60158055103e00942c0822988360ed41bc8814833f001c5288055103e10c415d806900ce018440a8a25033e0154239881e838b015440f8431057600ac759419f8f5e000479f8a52827f015440f8029004a001c0e789cf0b0603b4528803b0fce0be450f81c481db015440f85830052009417a8a48811b0a346424055846210c400383370f321a64030808d079601542188231027e1fcc003828d11da02a43f38025004e0264076806900ce18fc32787c913e23f5c529847901ea04f455e824b066e1e6415181870b36164c2f58229091102360768431027e1fcc1468231000e23b404c863f0c9e0cdc3cc806100d2019c3e489f11fae294c05487e708f2067c046877d0992112a1b9c4a9022908c63ff8431027e1fcc14680ed11da0264034806700c2009401380b50152294c3f384791501067e03383a8827f01840348067027e294c07684611e4504fe076802b004e10cc09f80010fce11b422c84e7085a209a09fc7ff01da12bc218800709fa1ebc033806100d213bc3fd8433017a02ac7918469100a1f2435d813f06261f1c3ae8715056a0ae41738187033e1fac0a587bb018a00e42188801100e08c40ee83a106e6269a27ec025004e11b40b482e901f513be21880ed0682001c3cc809189ce0242257cafb086103b600384fd0f3a10c431f864f0f9227c40768fd70fe503b600387b9086218fc32787bf138a149c25784ef05d23c8c15a80ed06c1149e00384fd0f3a1ee4218863f14a2193c3e3878f1406135c0484507958601d40ee44fd9e46119c277c06700c201a421884ef052a1fec003828d0fe618fc3d7864f0f8e1e3c3dc802b004e117c26b814f13ba13e441184a11e5913be00387af09de11043f944ef89de10c400387af0f7201a403380610a0e294429984310c7e001c3d7864f0f8e1e3c3dc802b004e13f4293453386561fec18d80191045141e27784310c7e001c3d7864f0f8e1e3c3df89c50f7212bc28380070f7200ac013852788be135c3438e6f1045141e00387b9086218fc32787c70f1e13f6015802709422f4c27c44fb8072333a0cfc563033e2052118c0391cba2d5411881dc89df001c3d7814f0f7112be00383130642293c60288228913206c79c87ee8887205c28c8814888302a4476443b8b9629a221aca1f102910c665787f6885b001c10f879c885715447d1442585e6350a136c26d1e81106625f8bd488233dcc3df440788c6116a1ffcb9d1c0639521fec3231e650fee3c48b9c8603055418043f98646296a1fbc26310710fbe0c78bb487bf199c4fb43dd8b522f221eac31d0d0d0f4e179835e878b15d46af43c388ce112a1dbc28f060d0eb61918a22874700e42cb439b9302244c3664399854a0a44155809702b603740718a89025201d40078cda85f71efc4e287c913320bea1cac4b118910e4e17889be872316a467843898c9e27843df4377867a1b34354828b82060a2a09fc0c7027e03721bac4b9184508c6118887a80ef28ec32c84870b150046259863f0156193c3e487bf0f8e1aec4cb878f01c603745338d7109f20ce41cb8077018e00441e983750e9a1d2c364834709c10cee31f898a867312cc5e3421f8002087a0ddc1bb0f3d086638083fe826705340548097167e23b454487c906760ce414889f10d760aac79780e28147053c2cb409d813a028a010cebf043200843b140f1812e115c59e84ed0265039e07880e686d30fbc1c1426584a60994367434d89723a12193c47308b90c9653c851d12a50326162812901910bee199833505df39dc7518fc7145639e466a40e581ca3842172c32515310b8e22383770bbd0b5600080d70076250c4b5818110d50af600b8e8c853b17840da853e852709940ef4277831e076a110cccb0e5d08562ba8293144902be0578cf28423156c3b741e5959e23aa09bc1e50d3604dc18542098aea329a0fcc30900b61a620ebc499079d07160f681ef04ee06aa0e1c0650809068675f867f096a1d8a0c0c8e11fe505d62be8c9882e30824184416f802a250c000884882b30f241e685d282af1194223414987920f342eb412d937205c208cc4b91bb900660ad84b902923094598823300321f243df87c70d7627143c78da51d4639bc27f8707025a01f40ba40198032083c0a48b31046612e4612815b0c9e194c3168c031ace1f6c3ec83fb025a1aec3c78da509fe01f430589810d9e1b2458e87810ed60da200cc1491662) (ReplayFast.packedGroup 6 0x1dec1e3469f8ef61de234bc77b0ed11a363bd86d28d171dec367405f8ef6017a344c77b0ff919de3bd87628ce31dec36642a18ef60a82337c77b17b1191e3bd8b488c871dec35e41c98ef626a20bdc17b039118de20e85168c6305a428842a9816238d41544339816a103c2598ef9067118be1908db48c5b02d445b462184b6063c71a8fb089e713cc65b461182c601b2306c469008605a407d8365019e0c9a305c38b08d20ec2303c42108ea138c1c581c51869181626183ce8bfb0e2c764408b8a22022c28645fb899a179a2fcc2eb0bef11ac32d45f1899a1a222f7c4850cb517a6210862a8bcf13141e745e189ce1a5a2eac4cb0d0d173603681ef086a18a22b3c48302d2145a008c14f002101de178807689f7156c27d44f385ba154a14ec555053909fe2c2856682cb059413f44d389e6134a268c4f309a110a627984288a2b14546dd450f8a1e36ea289c5131b7514462888dba8a1b14346dd45178a2e36ea0b3c1671b7505ae0b58dba82c305846dd416382c636ea271c4e31b7513162628dba8987130c6dd416982d236ea230c4611b7511b62368dba88d311a46dd4483890636ea284c5091b75142e2858dba884f109c6dd45058a0a36ea211c4231b7510862108dba8a07140c6dd44e989d236ea275c4eb1b7513962728dba89cf139c6dd441d883a36ea264c4c91b7513362668dba8a0314046dd447988f236ea265c4cb1b7512162428dba88d711ac6dd447788ee36ea23ac4751b7512062408dba8b931c4413b45678502159a2e2caa90b3b00545f545359c8a1a1c2dd85348a47148c0044453862a114a2cdc4671465165e118835e8b23167c1b781748b17276448e458992fe001a2b9c2f9135d073612381cc8ae327144cb84bf0ced15b64bf837e8ad7338432e44a385b6128a2b4c0b51881159e1798c10809303340244565839e00ea0d4c3211f320bac6d681a88aa70d7c0af81ee8a9b0e3434b45478a860c222a2cbb30c990af628d8af4847b08f415e43d3862e0f4a13bc25b04ed147e1798cad064d137617b8bae826302e41e1408986c208fc098808900d911762ad81b700720a3404b8e3f1335114e1b0835f02be08c213fc27f188d10ee58c800888630ba45034007800e114a201c0071fc104de0038136854f001c15343db800e147a1cec00707b50dfe0038a748587001c1614327800e202215ec00716850a0e0038cbe84f3001c1414231800e09e210cc007198507be0038b348357001c2014121800e26d2036c00700d902163e487bf13e227144ce899b0f96065405085dc80d312e462440678e2a1aec0a580390432037a030c09700c209745d04061851e025c32787c913e20a8c0c688ed065e0cb415e405589ba048427c402b88f61132014c0a91c59009e12d860e8013001c004401f897e02d400d82a90e56263477e401b8c6a18dc5e84007800e006c02a801f003606ac00d81cf000e294411881ef0f5d00962bd879a8037006c02a802b004e119422e401b800e006c3d780550056009c193401b80c201a40338a53000e1e4401487b900aa10c42a28ce30f0600e400d8a73051a053c600401b800e1e4402a801b0a8a338c3c18039010a156c21881b70052287c53c806100d2019c529800114a21ee45308a6904b6077c3898b651745006e003879b000e0154030806900ce294c0008a5105d629cc3c8802b004e378400d865508b9006e003805519c61e0c01c802506fe0184034806714a602c40008a5108620e743db801b06463804534439d800e0154671878300c201a40338a5300521ee421884b10876061c0c7839d14d110ee5aa8f570e190e76030806900ce294c00380290f7212c4012805519c60dfc3c1802b004e14bc104851b0b3e14fc53c877d08be103c1ce84d71cd2198c3cc401b800e0154671878300521ee4218801b144629e45ae8187031e10ec2974545800e1e6a02ac055103d14c62988fc280ef14c403b45438a62167202dc53100b507e629881f88a7f14c46a440cb8a62032a29ccbb10a9914ce29889088a4f2f942a645259d9a153221ec5310879147e59c854c8a3333fc2a642438a62090a27ec5311ef10906298824089e3391c2a644ef9c9e1532257cac90a9912ae633854c895334442a644898a62313a221ca390a99071e0e3854c87170e2c2a644358be21532216c5f90a990f26298858a876b159c2a643b38ada15321d4c5730a990e862b5854c839714c40e541c98a6207221c8c5310bf5073629881cc871b17bc2a643798a861532114c5310a49071628f854c833f14c42fe413f8a62162207cc531071903b62b2854c812315a42a6408594361532012c0250053015440f846b1e45009604883e907da015440f802b004a00a440281c5076900a604883ed07e2015440f806900ce0184014815714a500a604883b3102a001c3dc840f01da0e3c06b809100aa207c21880290b92173441187ef096230243f980850fd6146407c825b072215343d981b70e2a0842076c0070f720f243f382290fd60de43ce83a1100a067c1d48815027e03b21d4c3a901210ece40d83a98b7e20521d0c09107d20fb402a881f0056009424383b2833f001c52880910b3e03e40cf881b04c61ec21bcc09107da0fc402a8157103d08a602a881f045208c602a881f05f219620f7c00700aa005401d8798835700a40128055103e)) (q (ReplayFast.packedGroup 6 0x1b1e18a8a988d8312e4728465d8d8e1a5a2b2cca91531150e32485870aca237c32e411382262a621fcc2f306c20dfc137835e873b0c8417487a286170c8c54c42bd88ee196a151c91d11a904be16d839d17d5043e16d8309059204bc08782bc825f0c242a184a2821f0fe413a82db061631fc1ae812f021d08ee11d86c08343068433c85dd0c6a0654151476f88f63852212c76f084904b631f812d1b1d1ec60a78b448eef029c15043758cd20dd2388c2b90a22145c2758776894b199c2528c228717132c1c587748c2b11d4388457f85da010c2bf44db8842189a08dc0010235051e0a384da891f1ed42478c22853319943338676801b003400b81dc811f0a6404742658496077a03dc2650d161854745807b01c5025631f8559012916c621084830a2912ee25d85b08f5707bc1b147a78ac636a23cec3610f3a0d7a3d1c16906c11e8605a8cc8811302241af479d82c607ba11ec30b047a0c223cccfc70f2b3a8c6738e770ced113e04b844f0132268a3c9c4cf0d051af66e186bc888f11842234791884214323c5c55519211d860db87608f0f05545ce4785890a2c523c1c0c101951df624085388aff15fc0f8477b88c2115a308c77b0c220d923bdc16b06c9147e2428eea837700240bf81ba81f7010c24180fa83772a94170851f03750f8e25f83e28ef3127432341d588c207520b3cebf032a1b4a052c16702c201b2010c64f0f921efc4f889c5014a00823bbc42300d91b1635486c48eeb11d43b9c4210a2d1dc62418cb28edf09bc1bf476b862e1a1c7d48c7f009d1da6523883305ce20a23b1c76309f10736311804315f207323b3c04308fa03f23b1c07b09e9031e0638cf90ce114d629a86848ec3025c5fa4293806a0a4a3acc28d088117d62fa83f885072fa4141475588422a823a9c46108951d2e4ac800111ea20941908685149639142dc8609002213123a4c58508420eea17dc69f0f4102de17d8afa814b029405b473b89961a0a37fc4e708d6115a37dc9ff16551536272854c892f0c4c24b466f82c613a428a45978e9235922c5c4cd0d0515b62c384810cbd0f9652a83da8207040c08286d2875f058c2cb43ad8cd2157c19d434788d2143217ec57513e50ae60b1816b00d90a166608694845b1b24767407f9272089c49f85590c7a01fc5d441d589ce115a03fc9b71216089c49f81b70c7a01fc162828d052a226c4688313075e20ec5ba87bb0f92026438a82b9030e13ea03fc90b05fa226c4858227127e06dc2ac88f9068e1f2435d8715050a20ec27d82110a62061c125887d075a0c7c2e08941045a01fc4688bff0132321c5c1407f844e24fc2ac863d0682250c1b1807f0e420752142c227127e156431e83af11a20d044a183e5000f0a14139800687cb0ba41b2835f07ca0c844a04531836e00e427d82110e02064412682590cdd0ebe18982e91c621e721a3c2271d8624fa17ec227127e156431e82fd10fa276462942fd844e24fc14f82bb0ab2073c31e827b068e250c5418941075e20ec17e8b7500720d943e4813d0d763bb407143af844e24fc1a783af11a21c840ea86ff0b150f963908168875f09ec2b68c88868f0a7c49f82bb039e0d0446883151f6e0d7c1b1894105fa3eac0b442278e76250c37d8d1b05ee0b7c17a883b116e217414689a5075e1c8c39489b70d6e0d04468834707ca21f413d83151a66242c27d8187127215d42e0851b0c4614c411343e591f21ab43a543af9a360bd442e82df116e269437d828d0e761d4c32a83e50546061c0c7887d1272146c65385c1075e09021f2cd1b0ea619543aa89a505ea217437d873b0eb2061c0c7887d127209ec28d8ca70b82394c31183e5033e019421447599a361bec16f899d116d1d562358753944a24e23a8c46b0cad1d3628583648df71bec5d2889a8e77346c257873b0e9724c4485473b85be22dc17a885d05ee20ec175889b0e3e23e4054845c8e73139434d41d583aa01b4275869a83ab09ec2f98c8309ca1ce4313841d1c0a075239cc5c70b6e075237fc32b11ce18fc32887c913e201bc40588f90d561ce437f885d063e339c44d4739955e0bcc44d891d1075162e31f88e704f61ce441d835f063e162c44d473991ce09ec39bc16906c91c864c48c048bd316142f4471f89ce1a6a38dc4b90bc51c4e18a835e8c4b0f842c783c68c1710d4312404980c601221c5c4210b990e0e21083a108d20e2c2e6860b0a2e31641c145cd82d6058c2e64711898625ca171c2e30011181e1c58ec90742181a383c967000223d43838a7b11151c1e00088f50e0e22a41908c510d091c1e5f980b1031e025c72046218152188237fc16b050a0d8a37bc0b915c901462738dd28017002c1ec80508de3121451d46ef88ee195a194c77b065111763bd845c87371dec1cd41338ef604ca17dc77b05f5019e3bd806680231dec00843778ef60dda030c77b00c102163bd808487331dec1cc41a18ef60682132c77b04c900863bd80208dd71dec68342ef8ef60bba36fc77b13f11b4e3bd8992820f1dec083415d8ef6057220ac77b08291b463bd89808d9f1dec6ed46cd8ef62e4a365c77b0ea503de3bd80f68d931dec6d846c58ef63482361c77b1cf11afe3bd8e9c8d7b1dec74646af8ef61c7a356c77b1bf910363bd840c8d571dec6f346a38ef634fa1a4c77b06911a863bd8a2a878f) (q (ReplayFast.packedGroup 6 0x2b610780ac8a5f2b9454c452394f62a62283cfd315310f061e08a9889b32c6454c4287841e0a1a253cc0d153110e65698a98884b37cc54c423184622a621e9cd2f1531086610c8a98840b081454c439d97fe2a62100c20115310dae5738a98863f2b6454c431d841e2a4a135c26b1531015e1078056863316ec54c4307841e175a17dc20f0ba5080e1018a9884eb09d454c422b84562a62162c5cf15310b0e2db8a988563171c54c42998b962a62111c22315310a5e18e8a9884730c6454c419d833a2a6210bc31f153108465308a9883231ba439786b70a61062601a8928818f18fc0db85590c961ef44db8f970f921c5435d89b9012a024c0c481dd0a0e08e401880c7058a0a5c1084189831206dc7cb81910d4a08463a78c92812706dc01c84fb04221c040c88259049a1aa4049867083bf00e43d381df042e19e204fc09f181d0216042864c852716b42ee8298844b1eb454c42138cd2402a0f3cc3f1561066661f8b2482bf198c805413f94de2a62079c4c7099e0c5c0048171079d01ae179806b02be0b0a047c42507a501ee0f381e9008604fa016c2251531003627487aa8007156431f864d033201ec1a087c913e21364149896d0006250c006899f031e2a644ac851b0be900361a0894301e61362001c1b70f7a26dc1a0829312da0a5426c807b01ae000c19f863f05762d5c162833d0f8e1e3c3df89970ab212cc3d088a905d20c8470b8a99001a35c421c8ffd0dba1b6c345877f09c21d8a006c07b05d218fc2ac81b70f7a26e41098003052a26dc16280c105762d5c3e3878f0f921c5404c800d011e00b4158813d030e2b0c14d8f5e852718fc2ac87210005084e1b5853c80f702542ec8293033218fc2ac80030e420a543de89b7067e0aec5ab8341067a1f143ad87c70f1e1f2435d89f1109225b448e88a90642053c34386850942167c27c82130916131c27084df0f0202ac03d870684270c8472286850c1216e44ac400386821f244f880950bb2000c10982fb0bc221244b6891d11520c842ea874b09bd0bee38f84d885271a6426c421380060d0419587c913e202542ec821315523f5c5af8a99052a05a4149869d09d608c41b184a71b010a4e4b68943094e14d2109c0030682066426c896d073a22a20ccccdf0129040e10985ab02060c1a001c2950c7e0aec3de89b716ae06dc1a0833d0f7e27143e4871513e202542ac86691b4e0a4c06b8ea305f619e473b8fc51f8e180c3ca869f0d2e076c6d586d90e0a066400180c8852718fc15d86690f7a369c19f81b706820cf43df89c50f921c5404a85590a46212475182fb1cee0a4c7e38dc885f719a475186790cf6163c26082fa8a4717642f044d986562bf2191c323094e172454c436782d20ba41aec367153109963b588d481e710c4454402d81e60d740168264894f0c8c4ed8a9889270dfc1b241b183622b3a21dc9c50f310f6620784d90d41043e18b810e876f10ec54c43a19cae2a621cbc4e30a21058e271849f0a22058c086430184ee1c344c18c5285df10841d085cc8413146c41f41fd8bf61a0a0d8c4c5099a388a0d3c72d16ed05de2918d5a82eb297454c40718992177a02cc05900e102362e08a98810f11945124071906612e441d8175106e01c4414808d1086021c3c3840f04be1e243e88a990b22310a046c4b9139e3a4c0468a95105e18cc8054071907605d441b8833097205543f2883500e2210c0bb8eed1ee63bbc73887410f1239ec1a941778aea192400a8849152a26f4417832b1b9a05dc54c8aed034e27cc09b41778972055412b88390e821d0c3a38c430e1e1e3c257836f09fe0e5c1044175906605d441480711a66210a0bac46f0af620ec25c8649002a21243f288351faa28942a1882f10863bb47eb83331ee6263419a8741020b1f54177405988ca0162038c4b91066055413180871076016423d8070810f05541a98741138a0d3454c84b90cfe167c58b87470f1e265c7258ab913d22e7454a8dcd0c6620dc0d38fad0af631c4297405980b2041442140599066055432480151092021c3ed87d9133227c43c78301106e0d4c13188291c72150c417899b00b220fa043c833097219fc41f834d1532167c7e38c0302aa1f9441a8087105215f40ba8fd50a360dec348882f106e122c19a86c3144d021e32480151092073c1318a2706a620dc39f87450e8e37842bd808713721d6c3c78555070a06c43008536820b289441f408d9d12277c417808d152901c6513883680bf017c3508719094e041433981170dea1be439a898d076e0aac0bb81fc8017053c5b286b90f1e038c08e811709f213fc038800b07b2124c32e46cf88421b3a142c2850c951dae3b5895684f709ec64447e9893214523f3c22712791f364ac801511d51f2e75a8514862b0d041af83151b991f0e21085668e370a3438d46e38b5237fa322c5a9126a26722a4c001107d10fe00084de86e3191464e41158162025c0e78e5509661b8c37289b91306265c7ab8115087e25440c3836f06e219dc2978de11fc615242ed89788f83096c73147b782b61eda3ddc03b10511ee618c843a8f6f098c51346cf814a14521cac63f072a193c2d685a50f9212944cc86ce8d9b0ccc2d3c6cd096a169a3dacca715311ece6c38a98841306dc2ad8b5503be061c12b820915311e8e13d8a98873f0dbc1a48413073d) (ReplayFast.packedGroup 6 0x150c1668a9481cf196c073846a835304f41b240e7943e039c4d7886081cf28c46c18a1f0bfe03c455480db107e1f9c09f81cf005e243c1068c4d03c22a5407381a9146d083606d820d107d084606d883f0d762e8a106c5230d0a0c8454a81e1831e27ba0d4c0251abe06a4399413f800e287c4ac40f1800e167206dc12101b50176189805c81b72e2c06d40e78cea099206dc0070c921f3203cc649000e171202ec55306c1001e02e8007055a2a52003c121000e03c4430400780ba001c1468c4b1175001e2ff800715521c7c03c80e71a66243c09f8c9512ae14dc4ed80db09421cac35c872313720c0c409809702aa02d408b811d03c204940258495095e1bcc2ad823b0d15036e34180db009d04fe31a8633027e078603c871f0966302a09fc0b500f1039e02e847301cd03c62b9805c81cf37340038aa900ba3bac163407989be017423f84ab07262a5469980f9137e001c658847f01ce03c403c87de80bb017426f8007155201740008a6303f1044e16183ce80bb3cfc39e8a65010e28840898a950e3e17fc0038aa91d2619243dd805d1b9a34cc0ad828f08ca3f9c334890f0072284c6fd8bf080bb12bc658869b010e0172089c13f1b9a044c10a81e1079a12bc02e869a83c3044c65881d90419044e00381f9000e2aa46998113027e373429b871f0d1e19241dc8a9514c60b540ad818f074504fe0038aa914ca10fc0f084bd03c23a4c0038aa90c9229943dd8a95196208340038aa9095e0854699813e841b3b443c983ce827f3134487855b007204fa0f0cf3f000e2aa4195820c833b1d040c8c0a9186105ee4238001128104fe0c782570c3a0782089c8370002242a02ec05d0451039632b848514c901fe2ba858310c101962408afe800f001c032857500fe16fc315841f0b1101fe34c85eb01b60f3a032c8fd027e20fc4ea886100ca2a5401282eb19d6125c28c8659005e37342a7890f0072039445d852b036e0a5479f807f08d602ac0c88ba281cb27f4175851914621a642f9817b155501964ea8861027e01944ab84af0a4631540ce80e51a66243a072c8bb04220a3441f8c7b09f5019603280e51c2a22ea072c13f13aa21840328113044e025c65880db079e03940db82210b02106c5508f670c5617642f9859f05620fb43888c55076212c473283850f2e1502110c9d510c232c409f883f00ca044c06d83cf01ca06dc1468f93012e243c07c80390441044e70a8f3e80cb1194032858881cb0e340488f6680cb32c44ea813f107e019407282df0caa22ec06d83cf02263d9c1c68861051a31544ed87290d6e13ec37340e5827e3e4c4ea8861107e23f41a7868f0a321844072846f08ba243a09fc97f027d084615d8f3f1f2504fe17b849281cb2aa4072813f12b2067616f8e7f0cb504fe45d80e595520f146eb40598a7206dc1b8402b888a2ba2012c02b05d6196410b8531004a0ed43cd402580560bac10b85310cb20164012821107921e8c1af40598b2200ae55480e509be000402c82ad10860e8407284df00020ab4115802a80b3016409f8d8105e2100a09fc05901ca137c000884705ca04fc41f40598cea00ac07284df0002067404c826d00b20ab61788b8884db05542588001107e28ec24383e307f6243a115c059107d083645688b7000220ba0eac5310f3506760ce82eb056906760ea819d0a5e1e6a0cecaa903aa067445d8fb91bd507560ea82f11b2a0ada0eac0e503f236540ea41f9884a24e20eac57d073a37346f58aa901ca00ac15f805980b2211a0cec2391fd103960ce80e51552085c7cc40e581ca16720c2c5310011060e1b5800883030c641e740e587b603940c085ab0afa0dac299418187b600ac072839303021f7c2328a3d089a195c79f83eb0a520f2426983a718bd049e297800881cb00240c182ad01ca0b640c2802b0d36135c1df830f024e3732072c5ab01ca1a1a0c1c009030600ac298817504720b246e6869b09ae049e7a186691acd039618c8d5a805700ac07282bd08ee0ab409384f1088628ca093c5bb01ca0af41d7802b0472373455482d9058e11dc5c2813681cb0ebc55486f1005608e46e685f709be000416c832b105d00ae2dd812709be08ac1ed82d9026e11dc32b86ff09ce0eac1d3851508b60394015413781f20752093c3af024e00045544127886608ac17883af024e15242408655084a08ac17882d9105e0ebc41985bb1bc2146c0fc8325011a1ed428e82fd04da3b1c09b820c83f317fc0fc454984560bc416c882f075e20cc2dd883f144a110c0fcc32b03f23732093c22b05e2049a115c3af057a196c29884df090a1ebc0008a50841b083411544258a9223aa1d7c2eb042e0ebc21242b5842e0ad22ddc5bb0b822aa42dd821706c216ec10b83ae8b8f09ac1af45c18c920af432d848502dd16ee32482d905e20bac2dd816f08ee170406a84430f99035607c80d48b8319242dd82f102de11dc1758b850f9916ee1758aa88b732aa42cec6490b3906760ce80088b6f2a0c54c43158f722a6213dc27b1531083e18a8a9882b3083c0ac43af875e2a622d5cd73153116465578a988b1f397c54c457d8f522a622a1c713153114f637b8a988a6f244454c42fd85fa2a6229acb291531114e2298a988353083c0d445319a0a2a621fec3fd15310f561ea8a9884db09b454c440388062a620a4c20f0291))))) (q (q (q (ReplayFast.packedGroup 6 0x8c262808b159e138c24f803502da187c05f813508b6142c0f2831706c502fe01184c5011600d421384e3093e02fc18b810b061201b41038008817f00d4045816d0c3e008c26280bf00a22fac0958a6503fa18ec52583d3159e058c3a682db043a089a01ac23b0456022c01184c5017e04ac01a813d09c601445f5863b14ca292c1e98acf044e0ecc52581fb0ca21f2435d878301b908ee115808b03fa008c26280bf025600d415c84e3093e01445f58a65149618ec1e98acf0b9a03e41138a9d1f9d08ae0fe8023098a00d40458acf0a9e0d2c2e6422783f619443e489f1044e226c7d8885c844f227c62a8b4e83fb008c262842109c60d1a0fdc0ab0152226a095c46d0046022c0b4812a817f022c01184c5159e02fc3e1847913f502fe01184c5000a2b3c05f895483cb28dc46a40bf80461314567808b149601445f5863b14ca175418b80bf0c9d022e0288beb03ca008c04584c5159e2c820f2c023098a07920b6c02301a31314341408b8046138c0458a6501a211b422d408b81ae008c26284e3093e07f40288acf0d061a1c62681fb0216089c288808b02d9089e5f58461023507f601184c51e5a01445678c1b17d5076631d8a8883631b243e48ec2804706c401181d9079e170c0fe41d980a22fac2da873b023723ac01fc11b1271008e002803f0a9e07645998227050218ac20e8022844f00140ec8b33007e219c695854f00a2001421e89550842394a0ecc03f0a9e01442ff81d9044e1224106804f0842146c12042279bc2076401f822710c20e0c43942278a9e132c567820d071608764398860841b156443041d987b60a0401f854f0bfe155c02782210c56243c20e8e22807f01445f581d90b6a087431d8ec5062e00fc532851b041a263c44f40bf8f9227c4151889e807f07640e2816903b20874762830b062e16d439d83cb00a22fac23680bf084219bc0f786270bda01b402b803e817f16d44c780bf044e08ac446862d010616d44c788ed111908ae31d85b5131e08ac44a80b518e908ae14480b5133626145bb40bf85ba034405f42278a3624e2110c2810bd108760ec80051fb1076600281d9125a13346b4421581561b5a0ecc1d900a22fac31d83cf099a17c45678317042a29941068acf19ed0856266816908da18da108c2f30e6d08364ec82a280a308342c58050841b170c028c0510e720f3a0fbc24b09b5077612f895512e22aea0e1c01511e106e62ca82fa836b16b44c341af8da6117c0dc8c80835307bc39b41a18a9a2faa0c9c2f708a5062e18583fd01b6179c3434185830a0bdc52c8ce10af615b4430854f0cc61bc454a87c108a637341478c9483132e3445d418585ee0014536895282f306dc180416f88e62c542dc415f800a0c9209fc20b131a041619a83330e860412095c4c5072d04a62848628824b010c2c2831c8247098c5988741130627144898e771d420ca208fc25b0b5235f208ac9830875041e0aa86928203096c0c7821c81e302646fa40e788ea0bbc3b940db899a163a06cc46305c5035611280088147267c0c9818b065a0cbc35e409f825619c2049c18b05222d42048c2dd06161ecc2e3837e810f00e404f809280f306dc191406585ce10e201bc461088e145c1b783a4806b138c289403185fe0612017c09b01b9007e0d08ebf0bba0a4c35f401d84662e0c071849d006e1b42003c129024a03645b581d31601001603c800501b6007c16f8f3e800b17fc3f3801f05d62a5416f802f01b6001c002801d006a0a34003801f005e0b7c1758a950bfe1f9c00280db003a00d4018836d0ad2241201ace83118500c6017800701b6007c16f82eb152a17fc3f38005003a3a0c2ff87e7000e036c00f802f05be0bac54a8005003a1ccc410806512ae338c48b81e102290076424882f02be211a002c01f01b60b7c0038005109220bc41f85bd06823ea46e64005803e0bac54a80db1dda17fc3f38087000a021c017814f0bfe1f9c06d801f05d62a5477684b300ca0bd41818537062e1a1c7d48c551f620fc47ab80a316f21cac26886e5003a00c435c89d10916037408b8e9b0012048c08481730d4d0016017814f0966019400f82eb152a0bd416f8dcd0106334c0028c0117aa1c8c395801d006200d437286b901ba045c08080910a4631540fb8179035e08dc083409186da0ddc6a84087805e053c2ff87e7003e0bac54a80db1dda12cc03280070aea16dc2de8a2303c2063c7d88fa906aa3d5c05187230e56373431186e5003a00c401a84050d72274406e822f022e040474d86a3020e1a2414d4065803e0bd401780071a6601942ba808710d216f4511868306aa18ac31183e7038610a2043c065003e0bac54a82f505be213c146800710d6198c64a8087044d01fe1a08dcc80cb007c17a8860805f019400f802f05be11ac06d80d5095500be0038649155200544ac80db000e19240b785750ddd007e00f80db1e19007e00f807f0cb1007e09f80e7003e00bc2ff80f1155228c450f87e709620844793401f81e22aa410a8659005e039c0788aa90a9e15d42c1809110c2204c47e80390352007c2fc8a94803f02c462a8bbd169e1cac3948b6513a21adc06f837303ba062408f81b50d1a1b7c00f41a9805e160c2ba8861007203c455480250f46083454a80b103522fc2017c02f1385085615e8226841b03c455480250f46) (ReplayFast.packedGroup 6 0x27e1ac823c811706942bf4075898a292a030c0050a75017e0128d62807721cc103400f843e137a005c2f90bdd001e090800f12aa01841a7800700be022c007801517d6000426f873b0016056401d84cb031e11dc03a87290d6e389c171890e80eb0d3c007801517d600ec02f80070002137c23b808b0e76002c0ac84cb1f6202642248ad503fd0186003805f069e022c4a9405f801e00545f5803b000e002c0548106800f04840308007001e00545f5803b12aa204c47e80050246254a003c00109be003c00a8beb00c201d423b86570076073c02f809f000e1ce40518a6b07920de434c40a3801e00547148bea813f003c00a8beb00c2000426f8739091a001a02fc007001e00545f5800109be00144aa805f19621a4202fc0bf026e1532003c05f000e0a3c1be800f002a2fac01d800109be02a40a681d10942112423b84751ade2fc202fc007180a003c00a8beb00761f3c3ed8237133227c45c880a3103a001440c40078152003c00a8beb0e3e003c02f809f000a34ac0078005103a001a04fc05f1032001c632405f801e00545f5803b033a2e42003c15b001e017c00a8beb0076025c0c887410e622cc46e18251000e03dc04f86470d161f6c39581b70de63a9435c8f9702122daa003c1910e822cc4372815b001e00545f58007007501d60078d6280c3255c0078969000a259400a800109be2fac01d806106de0dec48b8075007215845c8840f173d01d623b85290cad0186030800f12d2000426f80750f1a245a03ac00109be12840078969000a259400a8beb00761edc26484c30cd5018600789690002055c26f400f8242003a029c4e517d5007606984e908b5003e03088fd1026053405480970016255c544864f00a61f2411989f10d760aac071801d093a074c00780750c85018647e8813026605340548097151223b4327806104ba093c14680bb0f9104ce47e8813026504fe787825f1431002e00084df01ae002a029c13f029a02a404b8a8900a6193c09988ed04aa1f2414780bb8d761de2005c0bb0016131c53282090532025c32787c913e214d415142098a0e0b5439d40bb80163b4414c8a65002a2fac01d800b053e1acc4aa8d010e861bb439c8e55121e11ec05d400b80160f3c162879280170b34104800b1b99098642280051085002e53283190e7600545f5803b015205542c68ac7139a098c13082510e560cbc005805f92060014480400b96ca3694054800b096e017a104c319059a1cec10482d5812e02a432788ed0f920a3c4f886bb11921fe41cc42cd852e0b2c1e783190ac90b2e267858e857f02cc05086d281130b4c0444101896602d412d818f16121c8c39587291a5a1e3c38e875b068a0d0c20681530202168c1ec411d8156053c08e42bb89be1c2454a42b58c7a15642cb42ad8e6226dc4e2873f1d4a1b320dec017031a0ccc05086c48283098c2ae8097031e193455d87c9133227c438a81db1a16050467381bc85370fdc08a874084df0f1c333848e813f027c1cd40bf8c2a11d428d80bf079d08de04b8669051e238a0dec2370ce105be2738bea81fb254c44f8c3f01fa25540b78bbb151a24e448784b1081e19fc3ec878f144213d207ec1bb117630fc04b881311fa03f4042413585e606f2079c0430cc606ec45d889f051a1a3c64a893905e60d3c2ff80f3026a29341bf871b04de279a09ac043037622ec14682f30ece02643cd82a515f2263413a87d5033103f63cd89710a4103ce2c38955113e06ec45d83a900860bcc14d809914aa1efc4e28beb0682235423880fd026a02d44ab80f312710a6e44f858712aa153c0dd8c7711750a4e144837481130b2c04489fc8513025c31f889f1aea22ea141c4170f3503ce07983c2836b02a47d840c39272008c6668c79113d02b603988eb064206d2040c12d07b501ce0618073065623541f78dbf113d01ce4ab80ad04ae204c47e86b50e861f546b283331d7e0cd4082868f039e204c4a984af012a06dc1068ec301021f240398f8a84db0d0446a41b58046062c3428e4505f6164c0da81f78bc22faa0dac02303161a1472282fb12a604b40e240ad97d618ec06180ad0b52261a056c26d036a030c5f58b2b0f7e271405681f684db030c5f58b2b0f7e271475141b581862fac31d81b483ef254c0618beb11fa204c595833711d61efc4e287bd0fba198c33a863b04da19dc34f8987168e3ba42cf84a103ee179412084d7050620fc23c863085071f2438a86bb17d6030c69b809b02960d220fbc0c317d623f44098b2b066e23ac3e489f118a6227c3df89c50e2a1ef44db86630c760d0404a81b711aa176402e883f03be3e5c48781f71a6d090634f824084db255c49c80c317d631ac595424184b20d220b1c02312ae198c49c863b17310176174805c8187058c061824112a9099601483430d9509060618163000a073c27e84a9040d030e6f0855502be058c061423b88d2138c28a422b85a61e72113c2170a610876331818f0dc5081e7bb81fd800a25520fdc04f080225920f2c0b5083105ee0e78c550cc6005431d86c90fb61f8c7e080ad0cf22d1c75183e10cee179463084d7131a143c3a1813d1ac905b62b18a0d0046245a0b1c55907b504d67748168825702a42088b2a82170b6c14140bf89922d02028c17b11e500d6261844a8047001401184c5159e25540288beb0256)) (q (ReplayFast.packedGroup 6 0x11e0038b7b14c9011616585651c920602007c00f001100fe4ab803f07b60cc42a388d4808308341ed403f86362d82010c59f01a9003e0cd81c080030104010805f0b3e128466380010042130c007849900462504479803f02d216c201fc02100be167c2508cc70002130c0108023001e23cc02f8023122e008431d84a1008a229c05a872d198a21a400dc28104210006261805f0042167c25080230bfe006c01f8001198e01144ab80511bc1006e261802100be167c2508023003600fe66389408037008402f859f0942008c0008073108e322c416801b007e07c4023820d194101ce210802100be167c250807f010e18a41398072810f331c011857712ad01fe02f80210b3e1284663849b0c76008c00d88a700fe09147d989f1123a0c4446d407f884201ce15c823a8043008424c81dc804301cc30d86170eaa0082039c2d5008100f645d807311d500861f8803d0b660f3c16a803d00be008c2ff801b0266014401085b307e20f3c26184de80a3245c0fd8051114d008602f81330c7a006c01e808d00fe23dc401802080ff017c2cf85570c7a31ca01ec05f004600f44ab890f1272076400d8133113e2ddc0f287be8043008444a406182de1dea02fc0051ac5014625084c3128202d40d340478b660fc400d8047008a075c0e9404780360fc40118421008e15dc3148273057208ec26a4047817e130c1f8805102250116022836707e2008c0a484d5053216cc30240458b3e1284002804709be130c0228cc700c22552022c023008e137c2618044808f00fc320801b0b3e128401180050bfe017c046807f008e02ec4b48903103a098448a88670cc600e40558f5917a219f43cb86e50e1a10bc3ea808701be08240a588c10d960b4c11a870a817719042cf84a10ca20a143de87c90f7e211c4108905122e26e435d8715132e33d405588690072021c104814b01be230c36582d3046a1ac2023c2e70502011a03fc05f0b6600fc2cf84a1004600142a7843d00fe331c2ab891680ff006c1f8800510ce0b9c14081290599017e01f800500be0d2c4aa405f807e19042cf84a1004607f41428956807f017c076802300fe167c2508005007d01fe1f881c503420f3a02fcde10036017c314850900fe085c1b1407f87e20146011805080bf008c3d183f100a31654183403f92ae331c4aa403d8b2a00fa00dc3f10b26181405d803d00a20b9c16985930bb20fc4002801b125a22d442d809500bd006e26f859307e2008c00280eb0036095404689548037137c2ff803d00a20ba4075826101560b9c002886705a6230424d84990176186430d85930b3e12840ee819f045e091400d8357061a01fa00dc90304760d8c48a82171eb2006c398870d0d5903ae05d803d00a20ba417382d3069e17642cf805f0c7a03ac05580ef109e156432585710f7d03be04a8a7081d71da404a882e817700f402882e905ce0b4c30c85930c2e17641f884a1004600144238969120a233c461813910d2130c31f85cd09be02ac11d891702da33143e487bf132e02bc4ab80670119014601e85930bb20fc4011800500a20b5c1768605017623cc4b48139001e04ca05dc0510c32164c1f88005017624b40e1849902b6029423685148177014402f863d007a0bb41f8859f0942008c26a849901d6056c05d848915ed03ae76b800f0ab2291a02fc59f0942072a028c59307e2167c2508023079e130c26f81a500020144099863d0b3e0e22000ca65000203aa01fc3f10c0900f61f8859300460b8c01e80ef007e017a077c217045500fe01e808d01de00fc05c8bb704463ed201fc13b011a008c2cf803f0266255c31e83888277023447540ef8b260fc40f1403d811a186c2c9861707e2008c01e80ef0276091c17740ef807a02342c983f10b3e128407782ef85de078e1e784c303f1072e6638132834b00142ff8261000223c2077c5d90046001421a815b01de070c10b879c807b023430d85930c2e17641f8859f0942008c0028d63007a091c21a815b027603be1068ca1027100f630d85930c2e0fc401180a5007a03bc09dc1a503d103be1b380051ac6023430c861b0c2e167c25087cb0046176423c80ef0266218404a88ba827321a404a88c2807b0d9c0028d63011a164c1f8859f0942008c01e81cb079e04cc26180ef807e03ae66388f2807b029430c861707e2008c18f803d00da03bc07585010272078a075c0230c320fc428a80eb027503be05c80ef0fd21352177c2b906b90b8e0908306834b069418385ae85ab12640e942cd83e20a04011835d060e011e2bc81a5008d0a66011829908f2135214ccef109a907c62c28421147d00ae24180430ee200ac3a440478c5207c42138046850b198c65142559bc20c1a0a4c0230242052209dc515027611e424d84d480830fc402040bd817a2812128ca870c9d08f63ed89f1041508de3248a57137d08ce2ec81d8843f11ac22c84d71cea05ba104c03918262e0a0dcce4503721a12103c15b03b107fe0ad806c833f1a3c0cf41dd8d362faa0ecc69917d5074e34e8bea836313ac5f5419d89da2faa0c7c42d17d5056e2f98bea826f17ac5f54133871a2faa091c5ff03b9040e2d1810280630094018411d83620052084c63b050901de0028076820f076400a40278abe009a07bc2f30c19038e259811c81a7181c1c140bb89061b3a051c6410f15) (ReplayFast.packedGroup 6 0x34dc04d8776801b02bc006801d12aa002400c88eb05a622ec1738861005a025459587bf138a1f2438a80570b4a16b418988fd10260ae41b1824b0eca34a46128ea309421b4c289809b0842019c487400d803a2554004801911d60b4c45d82e710c200b404a8b2b0f7a1f7402b859f0cc60c4c00680af803223ac00482d311760b9c430802d017e0252006c01d12aa006447582d3117618fc26b86950bb202bc1ad800c815f0d8c2828626812b00744aa808183b201862ec80950265015e00e8ed712a900b6030801911d600241738861003a255416988bb0c7e254c61b87c70f1e204c01684b900221ec47378939121e135c0ee812d0bf900b600c88eb0012015c1ad82b9003223ac10b801d12aa0024173886105a622ec016820111aa000c057402d803223ac10b800905a622ec33a802c80af0064475821700120b9c430801d12aa0b4c45d895306c608c40408056815f063c0ec406192a60064475800905ce218412d801d12aa0b4c45d863f186e1f143ad8c3f0c1e176403081d8805b049c157879b04da08941018171005a0fd42e840618cc600644758009003a255416988bb187e0cea012c01d12aa25c4293800f999a2182004c01d12aa00644758021042e0c4c46a80d5001e002401280af0b3e034c030826d026607da069c42108d2034c337809503de2f12057c8d5003a255431f801d15622552004c01911d6008418988d5001e00744aa863f042e21840f3800f003223ac0108313001209b402f4009803223ac140800f01aa00841898217003a255403081f10b0a00240cd81e9048e1842030c8d501f202bc49c834100c102be4878b770f7e27144cb87bd136e03e446a82950c7e19a447e881304da12fc05580af0516085433e84bb0b4a05bc0d7403792a630fc215400f9176035400c88eb00420c4c46a8669042e00744aa80d90c76003c59f8c251bca2ac43e487bf0f8e128449c859f187e1aec38a89c50eba039c075890f0072077c0d68037027a0b3c07040eb884211d43ba850d06b2135c31385d90211039e2ac80e710e5003e45d80d901aa008400e8955003223ac43080eb0a9e149c4b88281001d03ae00e89550c760064475831311aa085c32587bf138a3f144a9801911d6218414088bb01bf0d940b5810a81b303540b781dc81ab006447580210626235433484b9029e284c26b81dd017f007405dcfab12a900d61af836104d60ae2012c953187e0eb2010c0210565007600c88eb0bf200744ab800512a6009401a8861003223ac175834d0fae1d6c08f808d83ea243a03bc005187e254c78a8071955a243a01ac01d12ae00644758005004a30fc1758071006a20fc1758b8880e300642fc88ea806b00144a98f151516243a010c17f0f35007600c88eb064200140dc80248033006400a802112aa00d441f801d11760cac6e6834f03f236fc0a6800512a6097c1a987450eb61d044e28957069a11dc32b854f0466099a01ac01d1176008400c895505e217bc018832b1b7e3732018c00512a6097c4ab834d10821f6a00ec01912aa0b64010800512a6097c1a7801d107e07e40a683530e821d144e2875b057a0534010801912aa00144a9825f069a255c51e89bd08f6153c4878c1915ba289a00ec79b003a00644aa82d9059201dc0e3401d8032255416c8f1e803300c44ab8019069e046c26f802111fa204c00e88bb072a09a2018c34f003207e4010803111aa00d4430897b007900d61768f810f4900c6163801d869e02fc00cc035107e0074018802100e205bc0ce801912ae03640468d15118d0236027868280e300740ee4035806204c200ec031003a04c441f401d807e00640a680350062008447e881308c21d4c0048099033600747078c25020e2cfc1e884ad0f921efc35d89c5093a105200ec021007e053409f89531642007415340358c7600844308257006a3e7441f403580420d3c430803d01723ed416b8a2c806300c426184c9079e00d40384087826e0762038c59903ed00d601884cb06a100c6018883f003205dc4ab4031806a218417680b9006100d62508021069e00f401a8d75107d00d60aa8d650e8e1e3c0e78019007e317427c8ccd041a135c04340319f020ada010c31511aa008408882c6804302341a78021058e235411c80310a7a1e6a010c03511aa08e406a883f004a255405d814d10c201c43e487bf13322714680835312a6092c10280210cc61364114805e8043008433c403581aa20fc012895501760064046846110c2002401a80df094201c43e489990d76340419880f112a605bc3c8890e81bf02ec430802512aa2adc3ea89ff00e33b0c560403588c21d4c01a807081ab023405c8fb91f69023604688d5058e0d3c05fcd7503f1023611c808c81770d3c4ab82e5017607e43cd853105ae22ec19584d911a902ee05d89570742254c01280b9017e21841e088bb028a255c17283b6817f20fc0a68d9312a902ee0c1895680fb01f426b86c0811b13643cd407b8faa153c37d405783620772023c46d02d20bb4324804301f614840678047064e01ec0df806d0846059402b836907e61154287408b814e2d9c32940878266074a03fc33d0d563aac0e440739ab2255202fc13303b1011e0dd808b0ebe08fc753403f807e227c47e8813002a18ec023864e80a32dec45d4045852e0112023c3370f9222ec02386c910c1))) (q (q (ReplayFast.packedGroup 6 0xe000889f012e000c0048fa907fa235400c886116be260c3df80410c990066000889f1f52235414780090032110441f40198002227c00c8fa911aa000c1fe800903760bcc45d801712a60f6c1408027024a2d643e489f1133602642cd4017837622ec17980d70002227c147809711fa204c23383e50f7a1f244db89f1133e266c0c38017031a026405086a51f9601ac36c83271dba0322013c54f041a0d2c14081bb05e6073413f40199272002400183cd0796000444f8fa90d062354268828f016a006413e883e8033008c4a98001113e025c15289830f7e327c4878c571176030c07b88608013000c1e683cb12aa1a0c0048bbb05ee13442f740098002227c4aa8fa911aa0a3c00186830d0a0ff40028953079a0f2c41f800909a20064487862110c2009617a85f68033000444f800512a61df42408e1511761d44474854f00f22182004c83f12aa000c1fe80090023243c23d8e15117613c400289530002227c32b81a30a9e05e443040098002227c002895307fa188443082f51461000e00483cf00061e4c49c400380120f3c000889f016a3ea446a828f00220064012800312a900967d488d50b16008600289530966000444f80b516f22f5437287891716054c02a8265107d006600888bb0002227c00483cf1f52235405a81dd0d06135c25084cd0032255400282df12a62f543c48b8b03ea20fc487814f081e13da00ec45115450066000856f113d0046000889f00120f3c7d488d5051e02d4722868306161284266800f11da2552007c001113e0a3c05a88fd10263f5c395872917162d9435c883f029e00a4071817d009a012c160807f060a063436a4009801222ec0078685062e09b2004c009001f2acc0ee40098d0a0344000889f06160c5c46a828f0d06131c49c80b50006255400282df1c2a357c4a9854f001220fc19c808c801300144a98001113e23f440981bb090e2184080890e80070004476889e80030004004801110c100060008957003223ac001807506420ff406d83ce8013002445d800112ae000c00e80ad12a900260008957003223ac1908088800700044ab80030742000c7dc801d12aa000c000895712a6003c1de8861004220fc0a7801911d623f4409862f117600243e486bb0e2a1e6c053829f02e60dac04c877716d2094c0d980c50e06076a010c01911d600044ab82e902ea1e6a007c01911d60004032895680130074007895480070064475800907b600744aa88fd1026004443080211176000c46a805d018e20fa010c00112ae006447585ff064213cc16980bd1c92013c4c740118002255c00c828311d5003e6668b588013002400e8955003223ac0008957064200441598f81001d004600e8955003223ac173800f801e194a004c01d12aa0064475800112ae204c0048939004220fc00888bb05a602f2010c01911d600044ab832105d20082004c0090f8a1d6c3e3878f0f921c5435d87bd137200744aa8953003223ac00089570642009c1598f8110c233340128431107d009600c88eb0002255c19082b31f02218412d8187003a25540a78e5d03b606b401288bb1b42026416780dc804b053c045825b11fa18fc69481b3004a026c150402780121f143ad87c70f1e1f2438a86bb0f7a26e44a9801d12aa006447582e905a60b9c41f88bb10c2053c3d8863f199a096c0538d29004a03140174025829e13e426b890f12ee054c47e88130d521a943a78025028e19c41c3829d0bf9009626b88fd10261b4c2d180270bb617f2004c4a1003223ac0008a4b12ad000600c88eb0012254c01280470f7e2714000834d042d000600c88eb000220fc02b82e903a9015e00480470f7e2714012834d12a5011e00e8955001200b61f28952804b00943df802c804b000441f8025017224e425f879b0012254c00c88eb05d227147428226805b000441f800912a600744aa801911d60a2464f890f186e218409a8217000220fc01280b9003a2554004879b003223ac7c08046804b00644758001107e05a400e89550012254c1748289005a085c1898c3f11aa3f143ea89ff004a22ec1d688610ee2327c4874025803223ac01682170012254c00e8955062623547e287d513fe000441f8289004a192a016c001107e00647b088ea801b11e4241803b02c5002600c88eb000220fc004805d11aa000441f8d75146d002600c88eb001a22ec00488610502000441f805d11aa0ba400e895505261cda006c01911d6000441f805d11aa0ba400e8955051232f406683750351002600e8955003223ac000883f00ba2354001805e800300744aa801911d600241738041015e0064475802d001a1e8c10b801d12aa002416988bb0c7e0d8c32887c90d760064475813d00120b9c4308001121e00e45c180e1013202ac060893908c2112c281845a8003006447582e710c20b4c45d801d12aa108423480d300020b0c158850d09c60f3a006c01911d600b400e895500120b4c45d82e710c2003446a80570682018452140578cd218fc47e881315f6378c2528ab10f7a1f2425a85a5136e1aec38a833f0c7e19dc02b824d03663e5c69b40578c7e015c3b28d290d421b4c0628f5a80af096425286a0801b00744aa8009003223ac16988bb05ce2184016809516561efc4e280570b4a16b43e4831311fa204c006822f04e60d8c09e8ea30cee090438a86bb1a52) (ReplayFast.packedGroup 6 0x1f545a38fc71cee3a8c75984a10d3e0e141cf8156809b2fa415c404b8502037a023c001113e001c022cb7b107d0106000889f12aa000c4ab809711fa204c61f8073010900fe000889f015223f40018957102600a44a98097121e33143e489f10d760a8c5c1813d04f500f604b820b13061efc662402d8006255c000889f1776064c49c821311a900a633081150f7d009e106805e804b000c0cc89568047000444f88bb051a000c4ab886118aa314c10e898312a61efc0028955007a178c6468b2b0942039c49c4021855a0a3404b87d301ea033c13c833303d6061c4ce898d0e861f5475285a6803b1e14475401798aa1912007c27519a1000e00188eb0002007400b800f0cea00fc44f8007107e00844a98023117605540ec8133056a14b2011c017001e000c4758001003a227c47e88130046093c04b864f13421f244f8833502ba2672011c01d000623ac000801702aa227c04b8a888043005c007800311d6000444f801d0c92025c0aa812307b5005e01088bb12aa007400188eb0002227c003883f1382005c26f402192aa000444f828d000623ac00e800512a6003c12f8001113e001c41f88391c961d0449c89831772276c430401d8002227c00188eb000e20fc0118953003a009445d8021199a15442928860804319d400188eb007e009445d8001113e008446a828f003a003c011895304be001c41f809711fa204c55d864d199204f43de87c90f8a026439a89f10eb6276c4cf832d065e21840ca818d03b20b842ec87710c26183c487840b0826168c08186730d41008633a800311d600fc0118001113e001c41f802110c2009445d81d90f3e14940ee806300b6014c70f40258042218400188eb00020074007802312a6097c44f8007107e23f440980250a9e34542a884830086071401389390e76056417d8a6b07d20eea013c001113e3f5c4c187bf0059009604b8abb18ee06f45da4021800623ac000801d001e008c4a9825f0cea00fc44f809711fa204c61b8ccd028207643e487c5157617644f8875b02a20b44673876c803b000444f8675000623ac01f8007107e255428f88bb051a03942a7800f00163154011828710c212144a9825f13b63e3439486b70e3a09dc0d681c50bf61a0c2cf82fb04360fa40f98517014a063c124400f8cea000c475803f0042254c000800f003a0aec3598ed10d06133c04383ce8043000444f802111aa000c475801d001e001c41f802510c20cac0284025812e0fdc4d68c3680430004007801d008a0aea00ec675000623ac01f8001113e001c41f801d1272132c23c85d50e760a5c18c82c5079e014c24f851102c2043200ec02312a60004007889f016a007446a8cc90aa20f6a00ec01d10c219d400188eb007e008c000889f000e20fc14b802111760764100820507221492010c001113e02d4370800e803b000444f80b50046254c33a800311d600fc0078097186e333413187c519921d6c46a81d9052e08142ec85fb161e183a007c00311d6000444f8007107e255400780171272270445d814512aa003c00b80451271005e00188eb0002227c003883f002e218417c8b88802f12cc000889f016a00144a98e0707ed003e4aa800311d6000444f8007107e147c45d8145052e15941ea8e450632179a004c1730f35000e000800f0012227c001883f002e22ec08780198032235200bc00f000620fc0008759113d000e000800f0012000c44f81bb05e6023c04188d507f20c2c340801d1272005c1ed82810b8604941a58381089d005e00b8952803b0004004808f113e06ec04185a1001d00660548490801f00244aa82f5001e00465188938801f009400c800912aa0bd427780050006004418b88d5001e22ec0108e1503ba076400e853e80230094008883f0012255417a84ef02be000c2cf8001113e009c45d810f1abe04bc46a8587051e243c6898d7b1621009e0128011107e000444f800312aa001400c815900120bd4277815f0b3e19b44748729121e1d6c5888e45079e164c0ec4025801200944aa40198012255417a84a6802300244aa834f046e002c0dd808f127222ec46a8027001f12cc00740098002227c04b88610052006441f8009008219443e489f1036900264308001113e006441f802918aa2554002895304b6002445d8e15002224e423d890f12de02a431c40119abe153c00289530002227c5a787290d6e09dc0d68f8680130044014895500320024017c00510c213f4254803a80132184002895304b6000444f883f18aa00bc49c800512a6000444f81b503c21ca448786b7001213c2017c001113e0a34002895310c220fc05882a918fa243c0db84a8802325546f7886100522554002895304b6006441f8001113e31540178621002100be000889f051a00144a98861107e24e47c982a9121e1df427e8e3c8033000444f802910c2025c00c8041005e0c5c2a288d4805f218400c80410002227c0148097005e22ec16e8cb70c9a0d7c3e489f116be027c46a402f80020fbc44f40298006000444f809706160c6416283cf1c9224e40138f93005201043258e430e5900a64308001113e009c41f830b00060c6416283cf1c923e4c49c89550d0e062c250849917aa1b940148e550182243c25480cb1a1d009e000830b00060c6416283cf1c9224e444f809111760a342d0801997162552004c1b704ed)) (q (ReplayFast.packedGroup 6 0x2794103806c801f00040018957113e00340058ed9107e0fe404b86c706ea2352002c009001a002c00189570002227c17a8005107e3a0c0084005800a0034005800312ae000407e802c80130034000889f11d6001c41f8b7b0002227c4758007107e002c00789550576204c47e800312ae0054487847d001a010c0e788bb002e254c2c28009055a006c4c6899b133a026405080b30032008200dc7430faa20e412e86ae80330a3404b8187031a1a9436c80c9035a07b40f580e904e206ac22d40099176000444f8019133600244ce40198016000444f8003001e25544758957002e254c40988fd002a243c15d8007107e00340e7872b131a1e3c3a187d510721abc037807d080e074c06781fe8013000444f80b30142003440988fd039e00240cb401792aa000c4ab88fd102602da00ac1550972025c5a2864f094a26846118c1d04a21ef43e487bf0c6a1994059840913e2271400f826f0cfd003e0068001113e23ac003883f00a2000444f800d02be073c005800312ae23f44098105131a266c4ce80a1016600240188196801b000c4ab800b001e02ec00a890f0006255c000889f0016003c77487db0dfa27c400688610972005c41f814f0152082c0da811703a222ec23780ff11aa0b7c36382c90ad6090c18640178006255c000889f001e198c00682f7177624e48058188802b000c4ab8001113e002c0078ee90fb61aec00688611caa20fc5dd854b1271003e430800312ae002c25c8001113e003c4aa8725001a000c4ab800b0002227c00789551db220fc00a88bb05ba23f443088130052254c04b845311aa009c390401591fa000444f800312ae21840078955102600a40408952801f0034005800312ae000444f800f002a137441f8e830ede24e200ac00512a60034430800312ae002c000889f11760a3400a802d107e00bc1058e830e4624e42328058802b000445d800312ae002c25c8017113d003e002895310c2000c4ab800b0972000444f890f001e20fc0a783fe801f002c002895310c200ec00189570972000444f890f081e0f7400688fd10262eec0c9893911aa02d433483e307be2c6c77d8789085e3d1c27f84f50efe050c270400d91fa000444f80970006255c005886111d6204c14d8953000a2554006838f02aa12e40348ecb094a308c128866507ae1baa006c81311fa000444f800312ae002c14d8953000a25540aa84b9012e243c01d8119094a024c60e82510cca102415f400b8006255c13486630016006c006801505b60064251800f009600da007c2db0d8e013400740198002227c005801b002a06ec41f80190019005600d800b04d2000444f88eb0236001c54f883e801b006c006826912aa005401e88ea803709a400189570002227c47e881310c2006c00e89550052254c011883f0a9624e401281b5131a260c3ea87bf168e2cac25080e6804b0034000889f0006255c1348861003a2554011883f0a9624e423a88fd102600a44a984210036198c04b87a3009e143407384d716563b5c09587bd095a1894735402390c2006c62b800a803b006c006800b04d2000c4ab8001113e001416f848112a60af432f893919c212fc0c28fbf107e00d439386c711a9006e006800312ae09a43318001113e025c47e881311d6046c0038015023a1b2400d8475107e00a43ed87e30a9e33345928b471f823a8c210859f02f6189434a84d70a1e058405282190c15003600582690006255c000889f11fa204c487800d003a23ac0dd883f0152008c4aa8c25167e268447684c1095a1f243df828f052227c435d89c511aa0aac0b381cf0d8e065c007813d0065008e000889f0016003400e88eb037620fc05482db0006255c134866302be0af44ca893901f20f8c23584570fc235e200ec00d008e002a006c2690002227c47e881310c200ec00d88eb0046003441f81b5130600943df8b2b12a9003640988fd0002227c001895704d2218401d801b11d6002c16e8a4d003a25540148953001a01240d44023902623f4000889f04d2218401d801b11d6008c41f8025007e2552012c00b0006255c000889f05be0af421b89388047204c47e8001113e000c4ab826910c200ec00d88eb00160b7400e89550052254c3d18736803b204c47e8001113e09a4430803b003a006e04b822d0029002e134800312ae000444f88bb1ef600e4011800b003620fc105898d0faa0094592859f0441006e005802304d222ec7bd834f0006255c00082f3149a03cc4a9802b0f85002e45d8001113e002c4aa8055001622ec1348f7b0072010400d80228017008c01c82691176000444f80050016009411e883e804700e40118268807b0bd42b64039807222ec000889f007a014c02ac759107d014e45d803904d23dec1fc86c704d900f61348f7b04ea255417a820e807309a445d8f7b0006255c000889f11fa204c4308039007a255464680291272254c3d18421009e039c2b38c77015220fa027c4210942130c5a3807b154100f6134800312ae198c000889f012e23f4409800512a6402c08a89390e621e5c3f084f10ec2028c0608385043d00e6000886104d222ec7bd834f0006255c44f88fd1026243c01c8955005200f44a9883f149a0d0413d88d48073218401d890f000209a445d8f7b0006255c331889f11fa204c00289532016045401689390eae20fc1058039131a) (q (ReplayFast.packedGroup 2 0x65a004c0070006255c000889f00160014331800d037622ec8058939177602ea003c001113e001400688eb1ef6001c02288ba800b0024006800312ae002c25c8001113e003c4aa815f05ea001445d81bb107e053c0c88e830f1224e45ce8070801f0024006800b0006255c000889f1db220fc00780fd1696) (ReplayFast.packedGroup 1 0x484003800312ae000444f800b000a3ba43ed86fd13e200340e788fd1026002441f87171db2053c0548e83013a255454282a512720bd4009829100ee)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h28 h30 h31 h44 h50 h58 h64 h66 h73 h107 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1051,(R u101 (R u71 Z1997 71) 101),Z2862⟩,⟨⟨(R u71 Z364 71),(R Z4011 u50 50),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1226,Z2266,Z3204⟩,⟨⟨(R u14 Z602 14),Z4095,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1446,Z2462,Z3483⟩,⟨(R u65 Z849 65),(R (R Z1761 u66 66) u97 97),Z2690,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1117,Z2054,(R Z2906 u128 128)⟩,⟨⟨(R u14 Z446 14),Z4029,(R u14 Z446 14),(R u14 Z446 14)⟩,(R (R Z1309 u28 28) u30 30),Z2329,Z3317⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4120 u50 50),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,Z1539,(R u121 (R u113 Z2529 113) 121),Z3547⟩,⟨Z901,(R Z1842 u44 44),Z2755,Z3820⟩⟩,⟨⟨⟨Z186,Z3955,Z186,Z186⟩,(R u71 Z1165 71),Z2154,(R u57 Z3010 57)⟩,⟨⟨Z493,Z4047,Z493,Z493⟩,(R u31 Z1358 31),(R u14 Z2349 14),Z3359⟩,⟨⟨(R u14 Z761 14),Z4138,(R u14 Z761 14),(R u14 Z761 14)⟩,(R u31 Z1566 31),(R Z2620 u49 49),Z3615⟩,⟨Z945,(R u37 Z1876 37),Z2792,Z3860⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3993 u50 50),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1199,(R u107 Z2250 107),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4067,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1428,(R Z2408 u43 43),Z3430⟩,⟨⟨Z791,Z4161,Z791,Z791⟩,(R (R Z1655 u95 95) u128 128),Z2666,Z3663⟩,⟨(R Z996 u28 28),(R u37 Z1913 37),Z2813,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3920,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1067,Z2022,Z2875⟩,⟨⟨(R u71 Z368 71),Z4015,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1232,Z2275,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z625 u5 5),Z4103,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2476,Z3501⟩,⟨Z865,(R Z1791 u43 43),Z2694,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3940,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1125,Z2059,(R Z2910 u128 128)⟩,⟨⟨(R u14 Z452 14),Z4033,(R u14 Z452 14),(R u14 Z452 14)⟩,(R (R Z1313 u30 30) u58 58),Z2335,Z3322⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4125,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R Z1552 u78 78),(R u113 Z2570 113),Z3568⟩,⟨(R Z913 u66 66),Z1848,Z2768,Z3827⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3959,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1177 u95 95),(R Z2165 u105 105),Z3052⟩,⟨⟨(R Z515 u43 43),Z4051,(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2366,Z3382⟩,⟨⟨Z768,Z4149,Z768,Z768⟩,(R u31 Z1572 31),Z2630,Z3619⟩,⟨Z966,(R u101 Z1891 101),Z2796,Z3864⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3997,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1205,(R u107 Z2254 107),(R u57 Z3112 57)⟩,⟨⟨Z578,Z4072,Z578,Z578⟩,Z1432,(R u107 Z2415 107),Z3436⟩,⟨⟨Z803,Z4165,Z803,Z803⟩,(R u37 (R u1 Z1666 1) 37),Z2678,Z3670⟩,⟨Z1018,(R u101 Z1934 101),Z2832,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3926,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1079,Z2029,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z395 1),Z4019,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1244 57),(R u37 Z2285 37),(R u31 Z3229 31)⟩,⟨⟨(R u14 Z656 14),Z4109,(R u14 Z656 14),(R u14 Z656 14)⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),(R Z2484 u128 128),Z3512⟩,⟨Z876,Z1825,(R Z2722 u49 49),Z3763⟩⟩,⟨⟨⟨Z155,Z3944,Z155,Z155⟩,(R u7 Z1135 7),(R u57 Z2083 57),(R u57 Z2922 57)⟩,⟨⟨Z456,Z4038,Z456,Z456⟩,(R Z1335 u89 89),Z2341,Z3328⟩,⟨⟨(R u71 Z736 71),Z4129,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u31 Z1557 31),Z2594,Z3574⟩,⟨Z921,Z1865,(R Z2778 u50 50),Z3831⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3983,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1187,(R u107 Z2203 107),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨(R u107 Z529 107),Z4056,(R u107 Z529 107),(R u107 Z529 107)⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),(R Z2377 u78 78),Z3388⟩,⟨⟨(R u14 Z772 14),(R Z4153 u50 50),(R u14 Z772 14),(R u14 Z772 14)⟩,(R u31 Z1614 31),Z2652,Z3645⟩,⟨Z976,Z1905,Z2800,Z3874⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4001,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1215,(R u107 Z2258 107),(R u57 Z3123 57)⟩,⟨⟨Z588,Z4076,Z588,Z588⟩,Z1436,Z2432,Z3445⟩,⟨(R Z810 u78 78),Z1723,Z2682,Z3708⟩,⟨Z1022,(R u101 Z1939 101),Z2839,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3931,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1092,Z2034,Z2888⟩,⟨⟨Z440,Z4024,Z440,Z440⟩,(R u57 Z1251 57),(R u101 Z2304 101),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4113,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z1531,(R u121 (R u113 Z2516 113) 121),Z3524⟩,⟨(R Z889 u50 50),Z1834,(R u113 (R u101 Z2738 101) 113),Z3801⟩⟩,⟨⟨⟨Z161,Z3949,Z161,Z161⟩,(R u7 Z1148 7),(R (R Z2140 u44 44) u58 58),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z482,Z4043,Z482,Z482⟩,(R (R Z1339 u89 89) u122 122),(R u14 Z2345 14),Z3337⟩,⟨⟨(R u71 Z749 71),(R Z4134 u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u31 Z1562 31),(R Z2616 u49 49),Z3610⟩,⟨Z932,Z1869,Z2784,Z3854⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3988,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1194,(R u107 (R Z2218 u105 105) 107),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z567 u28 28),Z4062,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1424,Z2385,Z3424⟩,⟨⟨Z776,(R Z4157 u50 50),Z776,Z776⟩,Z1646,Z2656,Z3654⟩,⟨(R Z991 u28 28),(R u37 Z1909 37),Z2806,Z3878⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4006,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1222,Z2262,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z596,Z4085,Z596,Z596⟩,Z1440,(R (R Z2458 u44 44) u64 64),Z3454⟩,⟨(R Z833 u49 49),Z1750,Z2686,Z3733⟩,⟨Z1032,(R u37 (R u7 Z1971 7) 37),Z2850,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3915,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1054,(R u101 (R u71 Z1999 71) 101),Z2863⟩,⟨⟨(R u71 Z365 71),Z4012,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1227,Z2267,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u14 Z605 14),Z4097,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1447,Z2465,Z3488⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z1763 u66 66) u97 97),Z2691,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3936,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1120,Z2055,(R Z2907 u128 128)⟩,⟨⟨(R u14 Z447 14),Z4030,(R u14 Z447 14),(R u14 Z447 14)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2330,Z3318⟩,⟨⟨(R u7 Z716 7),(R Z4121 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1541,(R u121 (R u113 Z2532 113) 121),Z3563⟩,⟨Z903,(R Z1843 u44 44),Z2757,Z3821⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,(R u71 Z1167 71),Z2156,(R u57 Z3012 57)⟩,⟨⟨Z494,Z4048,Z494,Z494⟩,Z1361,Z2356,Z3372⟩,⟨⟨(R u14 Z762 14),Z4139,(R u14 Z762 14),(R u14 Z762 14)⟩,(R u31 Z1568 31),(R u113 Z2621 113),Z3616⟩,⟨Z948,(R u37 Z1882 37),Z2793,Z3861⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3994,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1200,(R u107 Z2251 107),(R u57 Z3106 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4068,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1429,(R u107 Z2409 107),Z3432⟩,⟨⟨Z794,Z4162,Z794,Z794⟩,(R (R Z1656 u95 95) u128 128),Z2667,Z3665⟩,⟨Z1004,(R u37 Z1915 37),Z2815,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3921,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1072 u69 69),Z2023,Z2878⟩,⟨⟨(R u71 Z369 71),Z4016,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1234,Z2276,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z641,Z4105,Z641,Z641⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2479,Z3508⟩,⟨Z866,(R u107 Z1799 107),Z2696,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3941,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1127,Z2060,(R Z2911 u128 128)⟩,⟨⟨(R u14 Z453 14),Z4034,(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u14 Z2336 14),Z3324⟩,⟨⟨(R u7 Z723 7),Z4126,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u31 Z1554 31),Z2579,Z3569⟩,⟨(R Z915 u66 66),Z1850,Z2769,Z3828⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3980,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1182,(R (R Z2166 u105 105) u122 122),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z519 u43 43),Z4053,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2367,Z3384⟩,⟨⟨(R u14 Z769 14),Z4150,(R u14 Z769 14),(R u14 Z769 14)⟩,(R u31 Z1577 31),(R u113 Z2636 113),Z3620⟩,⟨Z968,(R u101 Z1892 101),Z2797,Z3866⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3998,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,(R u107 Z2255 107),(R u57 Z3116 57)⟩,⟨⟨Z581,(R Z4073 u50 50),Z581,Z581⟩,Z1433,Z2418,Z3437⟩,⟨⟨Z804,Z4166,Z804,Z804⟩,(R u37 (R u1 Z1672 1) 37),Z2679,Z3689⟩,⟨Z1019,(R u101 Z1936 101),Z2834,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3927 u50 50),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1083,Z2030,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z396 1),Z4020,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1245 57),(R u37 Z2291 37),(R u31 Z3230 31)⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4110,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,Z1527,(R Z2485 u128 128),Z3514⟩,⟨Z878,Z1828,(R u101 Z2729 101),Z3764⟩⟩,⟨⟨⟨Z156,Z3945,Z156,Z156⟩,(R u31 (R u7 Z1137 7) 31),Z2117,(R u57 Z2924 57)⟩,⟨⟨(R u14 Z457 14),Z4039,(R u14 Z457 14),(R u14 Z457 14)⟩,(R (R Z1336 u89 89) u122 122),(R u14 Z2342 14),Z3331⟩,⟨⟨(R u71 Z740 71),Z4130,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u31 Z1558 31),Z2612,Z3578⟩,⟨Z922,Z1866,Z2780,Z3832⟩⟩,⟨⟨⟨Z289,Z3984,Z289,Z289⟩,Z1189,(R u107 Z2205 107),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u107 Z538 107),Z4058,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1421,(R Z2379 u78 78),Z3390⟩,⟨⟨(R u14 Z773 14),(R Z4154 u50 50),(R u14 Z773 14),(R u14 Z773 14)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2653,Z3647⟩,⟨Z982,(R u37 Z1906 37),Z2802,Z3875⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4002,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1217,(R u107 Z2259 107),(R u57 Z3124 57)⟩,⟨⟨Z593,Z4077,Z593,Z593⟩,Z1437,Z2435,Z3446⟩,⟨Z811,Z1727,Z2683,Z3710⟩,⟨Z1023,(R u101 Z1940 101),Z2841,Z3904⟩⟩⟩,⟨⟨⟨⟨Z88,Z3932,Z88,Z88⟩,(R Z1098 u30 30),Z2049,Z2889⟩,⟨⟨(R u14 Z441 14),Z4025,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u57 Z1253 57),(R u101 Z2311 101),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4114,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,Z1533,(R u121 (R u113 Z2519 113) 121),Z3528⟩,⟨Z892,Z1837,(R u101 Z2742 101),Z3803⟩⟩,⟨⟨⟨Z164,Z3951,Z164,Z164⟩,(R u31 (R u7 Z1149 7) 31),(R (R Z2141 u44 44) u58 58),(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),(R Z4044 u50 50),(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,Z1341,Z2346,Z3339⟩,⟨⟨(R Z754 u95 95),Z4135,(R Z754 u95 95),(R Z754 u95 95)⟩,(R u31 Z1563 31),(R Z2617 u49 49),Z3611⟩,⟨Z938,Z1870,Z2788,Z3855⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3989,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1195,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z568 u44 44),Z4063,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1425,Z2386,Z3425⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,Z1649,Z2657,Z3656⟩,⟨(R Z992 u28 28),(R u37 Z1910 37),Z2807,Z3879⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4007,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1223,Z2263,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z597,Z4089,Z597,Z597⟩,Z1441,(R Z2459 u64 64),Z3456⟩,⟨(R u65 Z840 65),Z1752,Z2687,Z3737⟩,⟨(R Z1044 u5 5),(R u37 (R u7 Z1973 7) 37),Z2855,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,(R u101 (R u71 Z2000 71) 101),Z2869⟩,⟨⟨(R u71 Z366 71),Z4013,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1228,Z2268,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u14 Z609 14),Z4099,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u31 Z1461 31),Z2470,Z3496⟩,⟨(R u113 (R u65 Z856 65) 113),Z1765,Z2692,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1123,Z2056,Z2908⟩,⟨⟨Z450,Z4031,Z450,Z450⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2332,Z3319⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4122,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,Z1544,(R u113 (R Z2537 u97 97) 113),Z3564⟩,⟨Z905,(R Z1844 u44 44),Z2762,Z3823⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3957,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1171 71),Z2161,(R u57 Z3014 57)⟩,⟨⟨Z496,Z4049,Z496,Z496⟩,(R Z1365 u28 28),Z2358,Z3373⟩,⟨⟨Z764,(R Z4147 u50 50),Z764,Z764⟩,(R u31 Z1569 31),(R u113 Z2624 113),Z3617⟩,⟨Z952,(R u37 Z1883 37),Z2794,Z3862⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3995,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1201,(R u107 Z2252 107),(R u57 Z3110 57)⟩,⟨⟨Z573,Z4069,Z573,Z573⟩,Z1430,Z2411,Z3433⟩,⟨⟨Z801,Z4163,Z801,Z801⟩,(R (R Z1657 u95 95) u128 128),Z2674,Z3666⟩,⟨Z1007,(R u101 Z1932 101),Z2829,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3922,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1075 u69 69),Z2025,(R Z2880 u64 64)⟩,⟨⟨Z386,Z4017,Z386,Z386⟩,(R u57 Z1239 57),(R u37 Z2278 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z4107,(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z646 u69 69) u73 73) u78 78)⟩,(R (R Z1497 u95 95) u125 125),(R Z2482 u128 128),Z3509⟩,⟨Z869,(R Z1814 u97 97),Z2700,Z3761⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z1128,(R u57 Z2070 57),(R u57 Z2919 57)⟩,⟨⟨Z454,Z4035,Z454,Z454⟩,Z1326,(R u14 Z2339 14),Z3326⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4127,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R u31 Z1555 31),Z2580,Z3570⟩,⟨Z917,Z1852,Z2773,Z3829⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3981,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1183,(R (R Z2167 u105 105) u122 122),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z525,Z4054,Z525,Z525⟩,(R (R Z1391 u89 89) u123 123),Z2369,Z3385⟩,⟨⟨(R u14 Z770 14),Z4151,(R u14 Z770 14),(R u14 Z770 14)⟩,(R u31 Z1579 31),(R Z2645 u123 123),Z3632⟩,⟨Z969,(R u101 Z1901 101),Z2798,Z3868⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3999,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,(R u107 Z2256 107),(R u57 Z3117 57)⟩,⟨⟨Z585,Z4074,Z585,Z585⟩,Z1434,(R u107 Z2420 107),Z3439⟩,⟨⟨(R Z805 u78 78),Z4167,(R Z805 u78 78),(R Z805 u78 78)⟩,(R u37 (R u1 Z1677 1) 37),Z2680,Z3691⟩,⟨Z1020,(R u101 Z1937 101),Z2836,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3928 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1088,Z2031,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z398 1),Z4022,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1248 57),(R u37 Z2294 37),(R Z3232 u64 64)⟩,⟨⟨(R u14 Z674 14),Z4111,(R u14 Z674 14),(R u14 Z674 14)⟩,Z1528,(R Z2486 u128 128),Z3515⟩,⟨Z881,Z1830,(R u113 (R u101 Z2732 101) 113),Z3784⟩⟩,⟨⟨⟨Z158,Z3946,Z158,Z158⟩,(R u7 Z1139 7),Z2135,(R u57 Z2925 57)⟩,⟨⟨(R u14 Z459 14),Z4040,(R u14 Z459 14),(R u14 Z459 14)⟩,(R (R Z1337 u89 89) u122 122),Z2343,Z3333⟩,⟨⟨(R u71 Z742 71),Z4131,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u31 Z1559 31),Z2614,Z3589⟩,⟨Z924,Z1867,Z2781,Z3833⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3985,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1191,(R u107 Z2214 107),Z3098⟩,⟨⟨(R Z540 u73 73),(R Z4059 u50 50),(R Z540 u73 73),(R Z540 u73 73)⟩,Z1422,(R Z2380 u78 78),Z3401⟩,⟨⟨(R u14 Z774 14),(R Z4155 u50 50),(R u14 Z774 14),(R u14 Z774 14)⟩,Z1643,Z2654,Z3651⟩,⟨Z986,(R u37 Z1907 37),Z2803,Z3876⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4003,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1219,Z2260,Z3158⟩,⟨⟨Z594,Z4078,Z594,Z594⟩,Z1438,(R (R Z2456 u44 44) u64 64),Z3451⟩,⟨(R u1 Z814 1),(R Z1735 u50 50),Z2684,Z3713⟩,⟨Z1025,(R u101 Z1941 101),Z2843,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3933,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1102 u30 30),Z2051,Z2897⟩,⟨⟨Z443,Z4027,Z443,Z443⟩,(R u57 Z1254 57),(R u101 Z2317 101),(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4115,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,Z1535,(R u121 (R u113 Z2523 113) 121),Z3531⟩,⟨Z895,(R Z1839 u44 44),(R u113 (R u101 Z2745 101) 113),Z3811⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,(R u71 Z1158 71),(R Z2142 u58 58),(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z4045,(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,(R u31 Z1352 31),(R u14 Z2347 14),Z3351⟩,⟨⟨Z758,Z4136,Z758,Z758⟩,(R u31 Z1564 31),(R Z2618 u49 49),Z3613⟩,⟨Z943,(R u37 Z1874 37),Z2790,Z3858⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3990,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1196,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4064,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1426,Z2392,Z3427⟩,⟨⟨Z778,Z4159,Z778,Z778⟩,(R Z1653 u95 95),Z2664,Z3658⟩,⟨(R Z994 u28 28),(R u37 Z1911 37),Z2808,Z3880⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4008,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1224,Z2264,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z598,(R Z4091 u50 50),Z598,Z598⟩,Z1444,(R (R Z2460 u44 44) u64 64),Z3458⟩,⟨(R u65 Z843 65),Z1755,Z2688,Z3750⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z2858,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1060,Z2011,Z2872⟩,⟨⟨(R u71 Z367 71),Z4014,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1230,Z2269,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,(R Z1472 u30 30),Z2472,Z3500⟩,⟨Z864,(R Z1787 u43 43),Z2693,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1124,Z2057,(R Z2909 u128 128)⟩,⟨⟨(R u14 Z451 14),Z4032,(R u14 Z451 14),(R u14 Z451 14)⟩,(R (R Z1312 u28 28) u58 58),(R u14 Z2333 14),Z3321⟩,⟨⟨(R u7 Z720 7),Z4124,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1547 u78 78),(R u113 Z2568 113),Z3566⟩,⟨Z908,Z1847,Z2767,Z3824⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3958,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1174 71),(R (R Z2164 u105 105) u122 122),(R Z3024 u43 43)⟩,⟨⟨Z499,Z4050,Z499,Z499⟩,(R (R Z1388 u89 89) u95 95),Z2361,Z3380⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,(R u31 Z1571 31),Z2626,Z3618⟩,⟨Z958,(R u37 (R Z1888 u5 5) 37),Z2795,Z3863⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3996,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1202,(R u107 Z2253 107),(R u57 Z3111 57)⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,Z1431,(R u107 Z2414 107),Z3434⟩,⟨⟨Z802,Z4164,Z802,Z802⟩,(R Z1658 u128 128),Z2675,Z3668⟩,⟨Z1017,(R u101 Z1933 101),Z2830,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3925,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,Z2028,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4018,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1242 57),(R u37 Z2281 37),Z3211⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R Z4108 u50 50),(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,(R (R Z1498 u89 89) u125 125),Z2483,Z3510⟩,⟨Z875,Z1818,(R u37 Z2703 37),Z3762⟩⟩,⟨⟨⟨Z152,Z3943,Z152,Z152⟩,Z1129,(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,Z1328,Z2340,Z3327⟩,⟨⟨(R u71 Z733 71),Z4128,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u31 Z1556 31),(R Z2593 u122 122),Z3572⟩,⟨Z919,Z1855,(R Z2776 u50 50),Z3830⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3982,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1184,(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u107 Z526 107),Z4055,(R u107 Z526 107),(R u107 Z526 107)⟩,(R (R Z1392 u95 95) u123 123),Z2372,Z3386⟩,⟨⟨(R u14 Z771 14),Z4152,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1606,Z2647,Z3644⟩,⟨Z970,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2799,Z3873⟩⟩,⟨⟨⟨Z334,Z4000,Z334,Z334⟩,Z1213,(R u107 Z2257 107),(R u57 Z3118 57)⟩,⟨⟨Z587,Z4075,Z587,Z587⟩,Z1435,(R u107 Z2427 107),Z3443⟩,⟨(R Z807 u78 78),Z1712,Z2681,Z3696⟩,⟨Z1021,(R u101 Z1938 101),Z2837,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3930,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1089,Z2033,Z2886⟩,⟨⟨Z410,Z4023,Z410,Z410⟩,(R u57 Z1250 57),Z2299,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4112,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z1530,(R Z2487 u128 128),Z3519⟩,⟨(R Z887 u50 50),Z1831,(R u101 Z2736 101),Z3786⟩⟩,⟨⟨⟨Z159,Z3948,Z159,Z159⟩,(R u31 (R u7 Z1146 7) 31),(R (R Z2138 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z460,Z4041,Z460,Z460⟩,(R (R Z1338 u89 89) u122 122),(R u14 Z2344 14),Z3335⟩,⟨⟨(R u71 Z746 71),Z4133,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u31 Z1560 31),(R Z2615 u49 49),Z3609⟩,⟨Z926,Z1868,Z2783,Z3841⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z3987,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z1193,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z546,Z4061,Z546,Z546⟩,Z1423,Z2382,Z3408⟩,⟨⟨Z775,(R Z4156 u50 50),Z775,Z775⟩,Z1644,Z2655,Z3653⟩,⟨Z989,(R u37 Z1908 37),Z2804,Z3877⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4005,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1221,Z2261,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z595,Z4079,Z595,Z595⟩,Z1439,(R Z2457 u44 44),Z3452⟩,⟨(R u1 Z817 1),Z1749,Z2685,Z3715⟩,⟨Z1028,(R u37 (R u7 Z1962 7) 37),Z2847,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3934,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1109,Z2053,Z2901⟩,⟨⟨Z444,(R Z4028 u50 50),Z444,Z444⟩,Z1288,(R (R Z2325 u105 105) u125 125),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨(R u7 Z710 7),Z4118,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1537,(R u121 (R u113 Z2525 113) 121),Z3545⟩,⟨Z899,Z1841,Z2753,Z3816⟩⟩,⟨⟨⟨Z185,(R Z3954 u50 50),Z185,Z185⟩,(R u71 Z1161 71),(R (R Z2143 u44 44) u58 58),(R u57 Z3003 57)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z4046,(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,(R u31 Z1353 31),(R u14 Z2348 14),Z3353⟩,⟨⟨(R u14 Z759 14),Z4137,(R u14 Z759 14),(R u14 Z759 14)⟩,(R u31 Z1565 31),Z2619,Z3614⟩,⟨Z944,(R u37 Z1875 37),Z2791,Z3859⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3992,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1197,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4065,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1427,(R Z2404 u43 43),Z3428⟩,⟨⟨Z790,Z4160,Z790,Z790⟩,(R (R Z1654 u95 95) u128 128),Z2665,Z3661⟩,⟨(R Z995 u28 28),(R u37 Z1912 37),Z2811,Z3881⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4010,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1225,Z2265,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z599,Z4093,Z599,Z599⟩,Z1445,(R (R Z2461 u44 44) u64 64),Z3477⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z1760 u66 66) u97 97),Z2689,Z3753⟩,⟨(R Z1047 u5 5),(R u101 (R u71 Z1988 71) 101),Z2859,Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
