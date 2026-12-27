import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2292223 : Store4 := (node (node (node (node (node (lf 286725) (lf 1400875) (lf 105785658223678075989245982) (lf 13087637548)) (node (lf 2214731785) (lf 3691397158) (lf 16040960235) (lf 13422788680)) (node (lf 13745371906056) (lf 1468229559387799623) (lf 141304358904033) (lf 13745371906056)) (node (lf 88521357631641) (lf 6107619411) (lf 3342685) (lf 88521357631641))) (node (node (lf 4630683653) (lf 1062946280693858444) (lf 123710025212113) (lf 13893025846)) (node (lf 5570207763) (lf 12550758555) (lf 1957999) (lf 14362116182)) (node (lf 87421711769747) (lf 8560262142083443769480) (lf 3178761) (lf 87421711769747)) (node (lf 8265006124671624773776) (lf 118761685827734) (lf 10201653272) (lf 8265006124671624773776))) (node (node (lf 84122371432581) (lf 1369121227842879504) (lf 486445941139456068) (lf 126456320278586)) (node (lf 10537312403) (lf 17114259631) (lf 9445818464106941382832) (lf 139653412798566)) (node (lf 990878240020267148) (lf 7315497029) (lf 3326235) (lf 990878240020267148)) (node (lf 3020201989) (lf 6241869851) (lf 85772107743256) (lf 3020201989))) (node (node (lf 95118293049477) (lf 132504104607889) (lf 7047274597) (lf 1597519)) (node (lf 87421443301523) (lf 1153027619828400288) (lf 8255266875) (lf 87421443301523)) (node (lf 14966579351) (lf 1695943) (lf 3342663) (lf 14966579351)) (node (lf 15503581351) (lf 14832853149) (lf 102265050841116) (lf 15503581351)))) (node (node (node (lf 1204357) (lf 129205167038635) (lf 140202833862871) (lf 117659287601196)) (node (lf 2951695242168969035784) (lf 12282290327) (lf 68726792478821) (lf 15034081376)) (node (lf 119307280507029) (lf 8486466157489704943750) (lf 141304291786976) (lf 119307280507029)) (node (lf 123705863954585) (lf 1777813) (lf 3318163) (lf 123705863954585))) (node (node (lf 10000375941) (lf 7449485359) (lf 9445746397716005191840) (lf 126456051843126)) (node (lf 10403094675) (lf 12953542815) (lf 13503584176538449985582) (lf 139652339056726)) (node (lf 120409073885339) (lf 1695949) (lf 3162383) (lf 120409073885339)) (node (lf 2885984291) (lf 14564384921) (lf 12483354682) (lf 2885984291))) (node (node (lf 13490004101) (lf 12953460911) (lf 61029808365607) (lf 13087801408)) (node (lf 10537312389) (lf 1144016572148727966) (lf 1007667) (lf 10537312389)) (node (lf 6375612447) (lf 14832771277) (lf 3227943) (lf 6375612447)) (node (lf 10773348923200854310916) (lf 122060556427418) (lf 105563317338136) (lf 10773348923200854310916))) (node (node (lf 1187975) (lf 417811) (lf 132506789404873) (lf 1597540)) (node (lf 118208171548823) (lf 55530505183301) (lf 8389607532) (lf 118208171548823)) (node (lf 35736342749209) (lf 53331750395977) (lf 3260747) (lf 35736342749209)) (node (lf 15637733541) (lf 14832738461) (lf 10469629980) (lf 15637733541)))) (node (node (node (lf 1335431) (lf 59926403964965) (lf 9371954918371161129118) (lf 16107536428)) (node (lf 11879587985) (lf 12953526425) (lf 68726792429613) (lf 15436734566)) (node (lf 6789122479188201341064) (lf 468418346611163204) (lf 3195139) (lf 6789122479188201341064)) (node (lf 123705863938201) (lf 52232641470487) (lf 3211631) (lf 123705863938201))) (node (node (lf 7231862348606289805445) (lf 11745452199) (lf 6913040483) (lf 105565599039546)) (node (lf 1677893651) (lf 17114341559) (lf 132507192058031) (lf 15033401440)) (node (lf 981886983952629915) (lf 1925327) (lf 3293455) (lf 981886983952629915)) (node (lf 11208532131) (lf 15101272265) (lf 1695879) (lf 11208532131))) (node (node (lf 7379382255801213173892) (lf 11879686289) (lf 468430992672604198) (lf 117660629778496)) (node (lf 47830433718291) (lf 4362469408) (lf 67076786634802) (lf 47830433718291)) (node (lf 423355959239458838) (lf 15906611405) (lf 3178801) (lf 423355959239458838)) (node (lf 1368103) (lf 68725987057741) (lf 123155503644696) (lf 1368103))) (node (node (lf 1302663) (lf 3422855189) (lf 131957033582792) (lf 17047249022)) (node (lf 118209782210711) (lf 13758963909) (lf 2089087) (lf 118209782210711)) (node (lf 53328528777241) (lf 132506252353741) (lf 3211601) (lf 53328528777241)) (node (lf 15637880997) (lf 69825498701911) (lf 10469802012) (lf 15637880997)))) (node (node (node (lf 873787397950718084) (lf 792728653582860428) (lf 53332622934096) (lf 105565330604086)) (node (lf 1204243) (lf 67074169126954) (lf 13429788191944845393964) (lf 1695868)) (node (lf 7969822190145161576584) (lf 119310502125765) (lf 3285391) (lf 7969822190145161576584)) (node (lf 106113677861009) (lf 51682885550102) (lf 3342703) (lf 106113677861009))) (node (node (lf 1630343) (lf 1958063) (lf 6913024035) (lf 13893058618)) (node (lf 1946329093) (lf 12550856863) (lf 141303419314385) (lf 1015908)) (node (lf 51129237069845) (lf 5436448837) (lf 3211543) (lf 51129237069845)) (node (lf 1351717) (lf 1794139) (lf 15436144742) (lf 1351717))) (node (node (lf 95117487743109) (lf 132503030833297) (lf 1071984270166769830) (lf 16107700288)) (node (lf 47832446984211) (lf 17248559281) (lf 8389615675) (lf 47832446984211)) (node (lf 10671579287) (lf 647239) (lf 3178821) (lf 10671579287)) (node (lf 1324114368627269666) (lf 12839366271999406604316) (lf 10201563160) (lf 1324114368627269666))) (node (node (lf 927837191354318982) (lf 3355738132) (lf 7315742763) (lf 123158724870216)) (node (lf 18143619768341) (lf 1630279) (lf 8523726942) (lf 18143619768341)) (node (lf 53328528744465) (lf 123709085524113) (lf 3178845) (lf 53328528744465)) (node (lf 1044931881714614408) (lf 52232909938719) (lf 139648446742556) (lf 1044931881714614408))))) (node (node (node (node (lf 286739) (lf 10994736874783114616866) (lf 123710025195735) (lf 109962706092076)) (node (lf 5435957257) (lf 3691397142) (lf 15906726059) (lf 139651399532616)) (node (lf 17593863946248) (lf 127008023060679) (lf 141304358904001) (lf 17593863946248)) (node (lf 106113677910173) (lf 5839151123) (lf 3211615) (lf 106113677910173))) (node (node (lf 4630814725) (lf 1433647) (lf 123710025179345) (lf 117659958689846)) (node (lf 3422740499) (lf 12550750362) (lf 69826438324327) (lf 126458199326806)) (node (lf 102815008792731) (lf 8560262142083443753096) (lf 3211529) (lf 102815008792731)) (node (lf 8265006124671624741008) (lf 122060220711062) (lf 10470088732) (lf 8265006124671624741008))) (node (node (lf 9731907717) (lf 11879702701) (lf 486445941139456036) (lf 16107651130)) (node (lf 86321931657349) (lf 17114259615) (lf 9445818463007429755056) (lf 1966204)) (node (lf 990879889489035404) (lf 7315628109) (lf 3178785) (lf 990879889489035404)) (node (lf 6778363941) (lf 6376087635) (lf 94568200896536) (lf 6778363941))) (node (node (lf 112711552966797) (lf 450611) (lf 57731273498697) (lf 1695939)) (node (lf 100615582834835) (lf 1614019) (lf 8255135803) (lf 100615582834835)) (node (lf 1826975) (lf 1827023) (lf 3162443) (lf 1826975)) (node (lf 15503646887) (lf 15101305037) (lf 105563585773596) (lf 15503646887)))) (node (node (node (lf 1335429) (lf 1053944579064422562) (lf 140202833862815) (lf 123156845821996)) (node (lf 10805715085) (lf 101167352037526) (lf 59930565189677) (lf 819279)) (node (lf 119307817394327) (lf 1646665) (lf 141304291655872) (lf 119307817394327)) (node (lf 123708011454623) (lf 14832672917) (lf 3342687) (lf 123708011454623))) (node (node (lf 13221601413) (lf 7449468971) (lf 9445746397716005126304) (lf 16107618358)) (node (lf 10403111059) (lf 17114341563) (lf 132507192090855) (lf 15033204832)) (node (lf 102815008776339) (lf 1794253) (lf 3211535) (lf 102815008776339)) (node (lf 6644080675) (lf 123709622509769) (lf 12886007872) (lf 6644080675))) (node (node (lf 10268844169) (lf 16174686383) (lf 61029808136231) (lf 109964048269376)) (node (lf 702645114753925252) (lf 1581121) (lf 811091) (lf 702645114753925252)) (node (lf 2080595991) (lf 15906513101) (lf 3309863) (lf 2080595991)) (node (lf 11611185315) (lf 1810525) (lf 13087473688) (lf 11611185315))) (node (node (lf 1302673) (lf 3959873587) (lf 16175145191) (lf 15436636262)) (node (lf 118209782161559) (lf 55530236715013) (lf 8389607516) (lf 118209782161559)) (node (lf 53328528793625) (lf 53331750395921) (lf 3293515) (lf 53328528793625)) (node (lf 12416508041) (lf 1826911) (lf 13892812828) (lf 12416508041)))) (node (node (node (lf 1335443) (lf 59926672416805) (lf 9371950412022486253726) (lf 11543740460)) (node (lf 14027071633) (lf 105565532897432) (lf 59930162339885) (lf 1966159)) (node (lf 7969714099905612644488) (lf 468414498119122952) (lf 3227907) (lf 7969714099905612644488)) (node (lf 106113677893777) (lf 51682885648454) (lf 3244399) (lf 106113677893777))) (node (node (lf 1122439) (lf 1433771) (lf 7181475939) (lf 13087752250)) (node (lf 1946329107) (lf 17114341551) (lf 140203907735727) (lf 139653010145376)) (node (lf 981886983952621714) (lf 1794243) (lf 3326223) (lf 981886983952621714)) (node (lf 11476967587) (lf 15101272217) (lf 14362402902) (lf 11476967587))) (node (node (lf 42334217805837) (lf 16174686381) (lf 131407277777095) (lf 123158187999296)) (node (lf 30238650343447) (lf 4362469408) (lf 8523849851) (lf 30238650343447)) (node (lf 10805829783) (lf 14832738445) (lf 3244337) (lf 10805829783)) (node (lf 56628540137507) (lf 53332555702301) (lf 10201366552) (lf 56628540137507))) (node (node (lf 1433735) (lf 409636) (lf 1925227) (lf 13422420040)) (node (lf 6715326495144419672198) (lf 13490495621) (lf 69827176546398) (lf 6715326495144419672198)) (node (lf 35736342732817) (lf 123709085556881) (lf 3227987) (lf 35736342732817)) (node (lf 15637880969) (lf 53332690001951) (lf 126454307012636) (lf 15637880969)))) (node (node (node (lf 1089541) (lf 1062946280693907620) (lf 53332622934048) (lf 13087719478)) (node (lf 1543675923) (lf 67074169126938) (lf 132507057873069) (lf 17046683727)) (node (lf 7969822190145161560200) (lf 8560262142083443769540) (lf 3293443) (lf 7969822190145161560200)) (node (lf 123705863905425) (lf 122060287959238) (lf 3252619) (lf 123705863905425))) (node (node (lf 1122313) (lf 1450033) (lf 59930162520101) (lf 117660227125306)) (node (lf 10182728842672787832836) (lf 17114292407) (lf 9445818464107210014896) (lf 17046683748)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 3227927) (lf 8117288054694580748428)) (node (lf 3020202019) (lf 6376104027) (lf 1966215) (lf 3020202019))) (node (node (lf 95118293082253) (lf 12953460881) (lf 127558852591782) (lf 12885917760)) (node (lf 47832447049751) (lf 17248559265) (lf 8523833451) (lf 47832447049751)) (node (lf 1302683) (lf 778319) (lf 3227973) (lf 1302683)) (node (lf 12282290339) (lf 12839492372788972978204) (lf 139648178307096) (lf 12282290339))) (node (node (lf 1187857) (lf 294932) (lf 7449960547) (lf 13422592072)) (node (lf 13745439023113) (lf 56630687899719) (lf 17249067231) (lf 13745439023113)) (node (lf 53330676293657) (lf 132505178546321) (lf 3195229) (lf 53330676293657)) (node (lf 1044936279761125512) (lf 69825364418591) (lf 100067101294636) (lf 1044936279761125512))))) (node (node (node (node (lf 141839281831940) (lf 102816082665643) (lf 140202833862875) (lf 11543371820)) (node (lf 3288604689) (lf 30239925518358) (lf 130857723322538) (lf 14362001487)) (node (lf 17593863929864) (lf 7896134315035445444742) (lf 141304358772929) (lf 17593863929864)) (node (lf 123705863954589) (lf 1522266157846519826) (lf 3244383) (lf 123705863954589))) (node (node (lf 10000343173) (lf 3288719403) (lf 9445746397716005191888) (lf 123157516910646)) (node (lf 5570224147) (lf 12953542839) (lf 69826438291503) (lf 16107880534)) (node (lf 120407194837147) (lf 876635) (lf 3227913) (lf 120407194837147)) (node (lf 1335331) (lf 15101272279) (lf 11543830572) (lf 1335331))) (node (node (lf 10268778629) (lf 106114751783085) (lf 468429893160960036) (lf 12483264570)) (node (lf 10537345173) (lf 1144019870952046750) (lf 1007715) (lf 17047617662)) (node (lf 2214846491) (lf 3984911095072614285324) (lf 3178789) (lf 2214846491)) (node (lf 55528357404677) (lf 8255168603) (lf 100065759117336) (lf 55528357404677))) (node (node (lf 918828892453707908) (lf 483379) (lf 7047274569) (lf 14362894422)) (node (lf 118207768879251) (lf 1630403) (lf 68727732019293) (lf 118207768879251)) (node (lf 1318945) (lf 1958095) (lf 3195211) (lf 1318945)) (node (lf 127005875298467) (lf 15101304989) (lf 13087506460) (lf 127005875298467)))) (node (node (node (lf 1597573) (lf 1417261) (lf 140202699612375) (lf 11543543852)) (node (lf 10805715081) (lf 12953526455) (lf 68726792478765) (lf 1695844)) (node (lf 119307280507017) (lf 44535120453701) (lf 3162371) (lf 119307280507017)) (node (lf 88521223381137) (lf 120960776175764) (lf 3178861) (lf 88521223381137))) (node (node (lf 11074183301) (lf 7449468967) (lf 9445746397715736690848) (lf 12214829110)) (node (lf 84672462880915) (lf 12953510063) (lf 140203907735787) (lf 126458870415456)) (node (lf 120407194820755) (lf 1925325) (lf 3244303) (lf 120407194820755)) (node (lf 2886000675) (lf 123709622509721) (lf 13422878792) (lf 2886000675))) (node (node (lf 13490069641) (lf 132504104607919) (lf 495453140528414790) (lf 12885549120)) (node (lf 1237015) (lf 532528) (lf 811059) (lf 1237015)) (node (lf 6375596059) (lf 15906480325) (lf 3326247) (lf 6375596059)) (node (lf 11611185285) (lf 68725987057755) (lf 109961363914776) (lf 11611185285))) (node (node (lf 1433745) (lf 3691405347) (lf 15638257865) (lf 1966275)) (node (lf 100615985488019) (lf 1459208065542299652) (lf 68727664902236) (lf 100615985488019)) (node (lf 53330676293663) (lf 53331750363153) (lf 3342667) (lf 53330676293663)) (node (lf 15637733513) (lf 53332690034775) (lf 117658213859356) (lf 15637733513)))) (node (node (node (lf 1597587) (lf 486415151055323148) (lf 1843297) (lf 139649520484396)) (node (lf 14027202705) (lf 1531963) (lf 68726792233005) (lf 1966287)) (node (lf 7969822190145161576596) (lf 468418346611163144) (lf 3252619) (lf 7969822190145161576596)) (node (lf 123705863938193) (lf 51682885648406) (lf 3285391) (lf 123705863938193))) (node (node (lf 1237127) (lf 16040452267) (lf 6778806307) (lf 109963645616186)) (node (lf 1946361877) (lf 17114341535) (lf 132507192107241) (lf 15435874404)) (node (lf 1286173) (lf 1925339) (lf 3178773) (lf 1286173)) (node (lf 11476983971) (lf 14564270233) (lf 15033491552) (lf 11476983971))) (node (node (lf 9887797112474236461060) (lf 106114751766673) (lf 130857454854342) (lf 12885721152)) (node (lf 47830836387863) (lf 12953526449) (lf 8389615723) (lf 47830836387863)) (node (lf 1319071) (lf 1695823) (lf 3326257) (lf 1319071)) (node (lf 56628540203047) (lf 68725987057693) (lf 126454038577176) (lf 56628540203047))) (node (node (lf 1433759) (lf 409620) (lf 7449976939) (lf 13893173320)) (node (lf 7896026205551422750854) (lf 13758931077) (lf 8523825262) (lf 7896026205551422750854)) (node (lf 53330676293661) (lf 132505178579089) (lf 3277139) (lf 53330676293661)) (node (lf 828759099600830600) (lf 69825498701855) (lf 16107405340) (lf 828759099600830600)))) (node (node (node (lf 2483101701) (lf 8707655931444491223180) (lf 53332622835744) (lf 109963377180726)) (node (lf 1812111379) (lf 67074169061402) (lf 132507057627309) (lf 17047347326)) (node (lf 1269787) (lf 8560226109437932765320) (lf 3326211) (lf 1269787)) (node (lf 123708011454617) (lf 999917878962077846) (lf 3187075) (lf 123708011454617))) (node (node (lf 40133852274697) (lf 35737416622125) (lf 59930430971941) (lf 123157785346106)) (node (lf 86321931657363) (lf 17114292399) (lf 8892402629997261095088) (lf 16108011622)) (node (lf 990879889489084564) (lf 7315529805) (lf 3326231) (lf 990879889489084564)) (node (lf 55528357404707) (lf 6241869907) (lf 1106044) (lf 55528357404707))) (node (node (lf 112710479126669) (lf 16174817457) (lf 130857387475110) (lf 139650862661696)) (node (lf 10256632915856673923090) (lf 141300197695649) (lf 8523833435) (lf 10256632915856673923090)) (node (lf 14966579355) (lf 909391) (lf 3211591) (lf 14966579355)) (node (lf 15503515811) (lf 15101305051) (lf 94568469331996) (lf 15503515811))) (node (node (lf 2214731789) (lf 1499191) (lf 8255299691) (lf 126457259802696)) (node (lf 18143619768329) (lf 1468220762757857351) (lf 17114718431) (lf 18143619768329)) (node (lf 53330676293649) (lf 132506252353681) (lf 3244381) (lf 53330676293649)) (node (lf 1044936280432230536) (lf 105784551419033653416149022) (lf 102266124582956) (lf 1044936280432230536))))) (node (node (node (node (lf 1106053) (lf 102815948431523) (lf 123710025195679) (lf 13892943916)) (node (lf 5436088337) (lf 3691298838) (lf 1941613) (lf 15033172047)) (node (lf 84122774184073) (lf 8486430125394151096454) (lf 141303419248833) (lf 84122774184073)) (node (lf 106113677910169) (lf 14832836805) (lf 3277151) (lf 106113677910169))) (node (node (lf 13221568645) (lf 3288719399) (lf 8302034753247350751392) (lf 12214632502)) (node (lf 10134659219) (lf 12953542831) (lf 13503516619794991923246) (lf 14362312790)) (node (lf 102814874558611) (lf 1486246157188972620) (lf 3178765) (lf 102814874558611)) (node (lf 2617548835) (lf 14564384969) (lf 12214919222) (lf 2617548835))) (node (node (lf 110511187370117) (lf 132503030849709) (lf 1892455) (lf 139650460008506)) (node (lf 10268876933) (lf 1144019870683611294) (lf 1007699) (lf 17046683772)) (node (lf 2214846487) (lf 14027432133) (lf 3211559) (lf 2214846487)) (node (lf 6778298373) (lf 14967070875) (lf 102264782405656) (lf 6778298373))) (node (node (lf 1216014783430770704) (lf 417827) (lf 7047258185) (lf 15033983072)) (node (lf 100615985504407) (lf 1613893) (lf 68727664902236) (lf 100615985504407)) (node (lf 35736342749213) (lf 1712209) (lf 3244363) (lf 35736342749213)) (node (lf 8486322024707295297670) (lf 123709890863261) (lf 109961632350236) (lf 8486322024707295297670)))) (node (node (node (lf 1204359) (lf 59926672416811) (lf 140202699579551) (lf 126455380754476)) (node (lf 14026940553) (lf 12416639129) (lf 68726792429645) (lf 15435874383)) (node (lf 119307280490633) (lf 40136939708425) (lf 3187075) (lf 119307280490633)) (node (lf 106113677893785) (lf 1761367) (lf 3162479) (lf 106113677893785))) (node (node (lf 13221798021) (lf 1450159) (lf 9445746396616225063072) (lf 139650191573046)) (node (lf 1220629) (lf 12953510047) (lf 140203907735783) (lf 16107962464)) (node (lf 981871590655615122) (lf 1794255) (lf 3260687) (lf 981871590655615122)) (node (lf 3422871587) (lf 119311441666201) (lf 1105999) (lf 3422871587))) (node (node (lf 13490135177) (lf 12953460909) (lf 495453140528414758) (lf 13893107776)) (node (lf 30238247673875) (lf 532512) (lf 679987) (lf 30238247673875)) (node (lf 6375596055) (lf 13758931085) (lf 3309867) (lf 6375596055)) (node (lf 94569074278532) (lf 68725718605853) (lf 10201194520) (lf 94569074278532))) (node (node (lf 1695889) (lf 3691405331) (lf 16175145161) (lf 1597564)) (node (lf 118209782145171) (lf 1459221259950268420) (lf 8389492828) (lf 118209782145171)) (node (lf 35736342732825) (lf 12396644407632502292496) (lf 3178833) (lf 35736342732825)) (node (lf 15637815461) (lf 69825498701915) (lf 123155772080156) (lf 15637815461)))) (node (node (node (lf 1597603) (lf 130303739076749) (lf 53332690051105) (lf 102266795671606)) (node (lf 7674638256168252833928) (lf 32438948806682) (lf 13429720636300764741676) (lf 1015887)) (node (lf 7969822186296669536392) (lf 468418346611146760) (lf 3260675) (lf 7969822186296669536392)) (node (lf 123708011454621) (lf 47834259308566) (lf 3309935) (lf 123708011454621))) (node (node (lf 1368199) (lf 1433767) (lf 7181492323) (lf 12482895930)) (node (lf 1677893637) (lf 12550856879) (lf 132507192107185) (lf 1966180)) (node (lf 18143888236565) (lf 1053962173398220994) (lf 3227925) (lf 18143888236565)) (node (lf 93469629776035) (lf 123709622395033) (lf 1106020) (lf 93469629776035))) (node (node (lf 86321394720901) (lf 132504104607917) (lf 130857454854310) (lf 126456722931776)) (node (lf 47832447000599) (lf 12953526433) (lf 8389615707) (lf 47832447000599)) (node (lf 14966595743) (lf 663631) (lf 3350935) (lf 14966595743)) (node (lf 1324087980348203042) (lf 68725718491165) (lf 16107372568) (lf 1324087980348203042))) (node (node (lf 1695903) (lf 3355738132) (lf 7315742819) (lf 117661166649416)) (node (lf 1253401) (lf 918844288368394372) (lf 8523825246) (lf 1253401)) (node (lf 35736342700049) (lf 132506252353737) (lf 3293523) (lf 35736342700049)) (node (lf 1044936280432230564) (lf 69825364451415) (lf 10469998620) (lf 1044936280432230564)))) (node (node (node (lf 2483200005) (lf 1062946280693907596) (lf 53332488618016) (lf 12214460470)) (node (lf 3422724115) (lf 549471593488007194) (lf 130307833036972) (lf 123159664394326)) (node (lf 10404368998033204142098) (lf 8560262138234951729288) (lf 3350935) (lf 10404368998033204142098)) (node (lf 123708011454609) (lf 122060287959190) (lf 3219847) (lf 123708011454609))) (node (node (lf 1188963496839159812) (lf 35737416605713) (lf 59930162274341) (lf 12483067962)) (node (lf 10268876947) (lf 17114292383) (lf 9445818464107209818288) (lf 15436054630)) (node (lf 990879889489084556) (lf 6241755205) (lf 3244315) (lf 990879889489084556)) (node (lf 6778298403) (lf 8255152219) (lf 17046757502) (lf 6778298403))) (node (node (lf 112711552868493) (lf 16174686353) (lf 1908841) (lf 13423370312)) (node (lf 10256777044239291965458) (lf 141300197630113) (lf 8523833403) (lf 10256777044239291965458)) (node (lf 1302679) (lf 1712335) (lf 3227975) (lf 1302679)) (node (lf 12282355879) (lf 123709890977949) (lf 100066027552796) (lf 12282355879))) (node (node (lf 5435957261) (lf 30239992635415) (lf 7449960491) (lf 16107765832)) (node (lf 17593863946260) (lf 1468229558850879559) (lf 140754603065566) (lf 17593863946260)) (node (lf 87046200935750735069642768) (lf 8265082710607389065360) (lf 3277149) (lf 87046200935750735069642768)) (node (lf 1044936280432214152) (lf 105785658228184424664121374) (lf 105564659515436) (lf 1044936280432214152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b2635b84610d79 0x1b2e1ca84cf0505 0x7f2366c0db07e6 0x1e2367c46b03c6) (w 0x87a368c195030a 0x16742a846d38542 0x154603382410a52 0x13a236ac2530975)) (q (w 0x147c28e46d789b2 0x8ec166451d800a 0x1b6e0cc82e08db3 0xc9c289859b0acd) (w 0x98c13b46dd800a 0x1b8606682828dbf 0x9ca371c26304e9 0x145428946e584ca))) (q (q (w 0x187228ac0050a27 0x99413186350576 0x14442cf852a8dcf 0xb3a374c00500ce) (w 0x5ec16746eb82ea 0x87c0d9820a8ddb 0x99413a41b38442 0x97c02581fc8ddf)) (q (w 0x79e0da81e68de3 0x14ca379c1c304e5 0x13ba299c0670a3e 0x1bde24386f58796) (w 0x3ca37cc15b0791 0xa6a37dc1590156 0x167c2b246fd823a 0x1bfe03383270a56)))) (q (q (q (w 0x12ea380c25d0981 0x16a400c470384ba 0x118422246338c66 0xddc19047058862) (w 0xed405f81168e0f 0x17fc12e86108e13 0x93c12986588e17 0x674089470b8e16)) (q (w 0x7f40d881ce8e1b 0x92403c41cf83fe 0x1c4623786108e1f 0x92612481df03f9) (w 0x8bc389c15500f1 0x1c5e15480788e2b 0xc7a38cc2630501 0x1c6e00c82e305ca))) (q (q (w 0xa2a38ec70b03fd 0x1364275471f83b6 0x134c24884e88e43 0x1c9618183a08e47) (w 0x1e2393c1e303f5 0x6c40ff47298466 0xad403c41b183fa 0x554394472b8566)) (q (w 0xfc427b47298546 0x1c5e15387168e5b 0x14f4193851f0ad9 0x1cbe0c881128a3f) (w 0x1e2398c2070545 0xc9a399c2bd057e 0x49c05647358aca 0x1ce618183a28e6f))))) (q (q (q (q (w 0x1cee15b82b900f1 0x13da39ec4c909d5 0x137c14c473f8992 0xc4c04183108e83) (w 0x1d1613282788e87 0xc123a3c4d309d1 0x14423a4c30908da 0x10c4221474b8b3e)) (q (w 0x143c2b183268e9b 0x1d3e1be842c8a1f 0x936130824d00f1 0x1d4625781e308ad) (w 0x11e02382f3063d 0x9ca125c24b00f1 0x59416747538372 0x141c0ce842e8eab))) (q (q (w 0x1d66201839a8eaf 0x2ec286859d0a69 0x13142744535800a 0xa2a3aec4430eb7) (w 0x564099475f81d6 0x8c40da820a8ec3 0x1d8e0318220836b 0x15a23b2c1d108a1)) (q (w 0x15fc28cc3270a32 0x1d9e0c781428ad3 0xe823b0c0ab0ec1 0x10c4220476981d6) (w 0x1db60b782ce8ed7 0xa2a2b3c567064d 0x9ac140476f81de 0x4ce0ae81328ee3)))) (q (q (q (w 0x11323b9c0af04e9 0x99437947758862 0x14ae29580668eef 0x91612a824500f1) (w 0xa0a3bcc2fb08a1 0xfac1d1477b81ae 0x34c06786e88efb 0x1e0613182728eff)) (q (w 0x1b723c1c30308a9 0xa2a3c2c4370872 0xc52389c71303be 0x2d413a478786da) (w 0x15b62b683268f13 0x13643c5c3d509d5 0x115625784548f1b 0x7f2292c59b0a49))) (q (q (w 0x166c2ad478f809e 0x167428680048ab7 0x16c0c681428f23 0x1e5626984f68f27) (w 0x1e5e1c083ed0725 0x7f23ccc28903f9 0x115a3cdc25f009a 0x6da3cec1e10962)) (q (w 0x81c10c479f840e 0xfac1cf47a18396 0x1cf413a47a3819a 0x16a62d480788f4b) (w 0x9ca3d3c4d309d5 0x124435b47a98e7a 0x1ea60e187a88f57 0x1eb61b2835f0981)))))) (q (q (q (q (q (w 0x25a3d7c29105c1 0x96c17047b18096 0xb0416180788f67 0x1c3e12d870e8f6b) (w 0x1ede17182e50635 0x1ee615782ad00f1 0x13d23ddc0cd0729 0x120419b47bd8942)) (q (w 0x1efe26084c306a2 0x12fa3e0c3cb0f4d 0x25a3e1c4ad0936 0x98439547c5809a) (w 0x11a425784c084c3 0x1ede3db87be8f8f 0x18ea3dfc49d097d 0x1f2631e864707e2))) (q (q (w 0x14ba3e5c4870441 0x33408a452f8b2a 0x1b403582c88f9b 0x95612a87168593) (w 0x19c294859d0a85 0x140c25784ba8a87 0xfec1fb86fe8f9f 0x1f363e682828fa3)) (q (w 0x185a3b0c7610225 0x12c08847d38e42 0xd241a884be8fab 0x1f5e027811a8693) (w 0xe722d4c6390b51 0xf2c390439d81d6 0xd441a9821e8fb3 0xd4c01480648fb7)))) (q (q (q (w 0x19602587b10236 0x129c2b2859f0b21 0x144c29f4565864e 0x1e2289c11f000a) (w 0x38405647dd84a2 0x96412380788fbf 0xddc1d58424848f 0x163424b43ab8812)) (q (w 0x125e19385630b3a 0x724286859d0a89 0x134c273450d800a 0x1f8626684428ac7) (w 0x190a048c0910e29 0x2bc09e47158dde 0x1f96243821a8fc7 0x14e2288c5110009))) (q (q (w 0x19a29cc0050e96 0x1024214452f8a5e 0x1bee01a86fa8e97 0xc12183c2e5060d) (w 0xb94184430585ca 0x104e1b184128613 0x104217bc2e305ed 0x8c40f3436386c6)) (q (w 0x3ce01a80f283cf 0xdfa07ac03501e9 0xcc028423186be 0xdfe235879c80a3) (w 0xffa1b7c35706dd 0xd6c1fe43ff86b6 0x10061ad840087fb 0x12a2208c35d094d))))) (q (q (q (q (w 0xa3412444a786ba 0x12a613582828493 0x1d323a4c2e50e91 0xed4023474d88c2) (w 0x1e6e237879a808f 0x1eda2b2c35d0ac9 0x145c002479d8f5a 0x1628d80048a2f)) (q (w 0x19a28dc52d00cd 0x14c403345298a52 0xc9e2b5832680cf 0xe12296c5750709) (w 0x15dc1c245318ae6 0x15ae2ce858e870b 0x15ea294c59d0a51 0x167c28845738b3e))) (q (q (w 0x15d62cf87348a23 0x14da2afc59b0abd 0x166c29d45378b36 0x15262cd85488a77) (w 0x145a298c59b0a61 0x162400245178b2a 0x19e2c48066800b 0xe12193c589064d)) (q (w 0x155c29e43858b12 0x15062ab85408a7b 0x15522a6c5570a99 0xb8c00c45558aae) (w 0xb96172801885c7 0x62199c3330031 0x198c00c45578cc2 0x15ee32f80188aef)))) (q (q (q (w 0x622c4c6010031 0x19a400c458f8ce2 0x166e2f280188b2b 0x622cec66b0031) (w 0x192400c459f8cca 0x180630d80188bcb 0x622e5c5cb0031 0x199c00c461b8cde)) (q (w 0x6633680188c93 0xcda00ac015066d 0x5c19b400d801a 0xbf61ac82fc802f) (w 0xc0217fc35905fd 0x16c42bb430186b2 0xc1e1b08306866f 0xc22182c3610609))) (q (q (w 0xdc0f3430986c2 0xb9601c82e483cf 0x1d222abc5af0aad 0x16b42bd457786c2) (w 0x16262d285888af7 0x16522c7c5bf0b1d 0x168c2cd45958b6e 0x16762dc859c8b37)) (q (w 0x17922cfc5b30b3d 0x169c30045a38b56 0x16b62d085ca8b4b 0x19222e5c5bd0c35) (w 0x16ec00c45e58b6a 0x82400a85a28033 0x824006864f040e 0x123c0e446018c9e))))))) (q (q (q (q (q (q (w 0x1e4428a85450ace 0x81c19b80788393 0x98c1414337840a 0x4441d480f48a8b) (w 0x13542b3461b8236 0x13bc27483cf07ae 0x38409580ac8c93 0x147421a84d081c3)) (q (w 0xfc42b685190a5a 0x9a428a465f87de 0x12c03c466184ce 0x38c0708111056e) (w 0x76c0db40e1817e 0x109a331c2070396 0x162a27dc42f09f6 0xeec1fe80850a66))) (q (q (w 0xb3c16684eb0292 0x4521fec4d30f2a 0xa14066811303d6 0x140421741eb83a2) (w 0x1a1c374466586fa 0x19a602d82188ccf 0x2ae0ac80ab01e9 0x3d600b80150b35)) (q (w 0x56600b80150c65 0x16002854f0405 0x165c208420388fe 0x1f8a2a7c47f00ce) (w 0x138414c466b823a 0x5400685a289c3 0x340ac466d802e 0x146c2af82fe82b3)))) (q (q (q (w 0x19c626f872c8cdf 0x5c00680150b49 0x5bc2f747358c42 0x334080474982f6) (w 0x3d600680f48f5b 0x912336c64f0cd9 0x13da3dbc2e1055e 0x1f9e26f87e387ea)) (q (w 0x1fa61ae835b09e5 0x37a3f5c14909ed 0x5a416740df8a72 0x1fb628885468a73) (w 0x1fbe1ab835b0839 0x13da3f8c2650535 0x542e547f387d6 0x1fd634c8017001a))) (q (q (w 0x10623fbc1770a35 0xf623fcc35706b6 0x140435d45698ad2 0x115a3fdc6b70d56) (w 0x14523fec46903ca 0x13fa3ffc567086a 0x8a42b24801895a 0x5160a2829a9007)) (q (w 0xb3a402c3bb0f29 0xfac3ca4145828a 0x11ee23d84d0900f 0xe6a404c3f109e5) (w 0xdd43df480b8812 0x9bc28847bf84b2 0xfe428d426d84da 0xd9c25e480d8ace))))) (q (q (q (q (w 0xe041c186dc901f 0x204e26484f49023 0x205617e855f0acd 0x9da125c25f0495) (w 0x59408d4817838e 0x5b41674819815e 0x185c26c862c9037 0x207e0b880fe903b)) (q (w 0x1132410c1930f65 0x133c1ca482385f6 0x1132412c0d70ef6 0x8ec0fa48278996) (w 0x20ae26e86fe9053 0x20aa416c2eb0cc1 0x149c02a482b89b6 0x29c07940558a52))) (q (q (w 0x29e1d0839b02c2 0x139a079c4af08b9 0x26c06e4161898a 0x864241820a8a4f) (w 0x20be0e680610442 0x20c60dc80af04f5 0x1102419c4890acd 0x64c3dc483582c2)) (q (w 0x1f863f08272906f 0x144433080b104e9 0x198241cc52b0a36 0x9ec139883b816e) (w 0x20fe2628440907b 0xfb61f983ed0dfd 0x13a41a183cd0acd 0x135c27543f389d6)))) (q (q (q (w 0x1c62421c3cd1083 0x133c1cb484583a2 0x21262c183fe908f 0x1452425c2fb0731) (w 0x13a2426c567034e 0x9ca427c4d5091a 0x13418e4851834e 0x214e23784c0863b)) (q (w 0x20604180810839 0x20e257816309fd 0x2156204850109fd 0x1eba41fc83f09d1) (w 0xe9c1cd4857831e 0x216e0c1807890b3 0x115a3b1c2530ec5 0x12ac3c1485d8956))) (q (q (w 0x216e0c9885a90bf 0x1452120c1c30481 0x13342224861837e 0x9d2432c27310c7) (w 0x11ac22a48678166 0x8a4113844e90d3 0x21b62a4851a90d7 0x46c08b81530495)) (q (w 0x21be14781e303fa 0x21c608d8153022d 0x462439c28f0d9d 0x1c9a43ac28f01ce) (w 0x15641764727851e 0x132427445598f22 0x21de0e1849104e6 0x13a41e783d71065)))))) (q (q (q (q (q (w 0x99c39e85151067 0x9cc05980b90992 0x1984419487984f6 0x2102419c4c90e7a) (w 0x12242b38841879e 0x2cc28a8649091e 0x6fc0e3883304ea 0x192631b864510f2)) (q (w 0x20ce1ea80b50f49 0x6fc0e380b30391 0xea41d0487b8f4a 0x38c384487d81d6) (w 0x96e12d87b890ff 0x107a3ffc4330ffd 0x136c26848818796 0x1bca296c5670a5a))) (q (q (w 0x70c3f0488384c6 0x13a2443c491110b 0x6da444c4d50912 0x3d211bc233046e) (w 0x134c3c540f58bd6 0x8be11787dc8bd7 0x1e2e08a80250231 0x1f7606283b50719)) (q (w 0xa640d482250dd1 0x1340ff488b82fa 0x223e02781fe911b 0x7fa448c4a509e9) (w 0x9440218893839a 0xd401b828a912b 0x20a60dc8828912f 0xa2a44cc4d309e5)))) (q (q (q (w 0xbac36e415f82be 0xdb418b489b85d2 0x227e44483f2913b 0x1de623184310ef1) (w 0x1072450c1270281 0x5f420f48a386da 0x3bc1d148a586da 0x229e0ee845681df)) (q (w 0x2052182c0390609 0xe5a40ac3f107de 0x118c2214827904e 0x7c05d44638862) (w 0x5c00a858e9153 0x71c22248ab8d3a 0xf8c00b48ad85d6 0x82415148af87ba))) (q (q (w 0x1a7400688aa9163 0x184093858e9157 0xc1a459c143027a 0xe418443078072) (w 0x15de01c85768613 0x217a0acc63902b1 0x9943c4463988d2 0x1d8e24e876290bf)) (q (w 0x20ba389c8970e25 0xd6c40a400b8016 0x38614780e0902b 0x20323e8c35b0fa1) (w 0xd6c1f6480d86b6 0x20be235886e87db 0x116232fc35b0cbd 0x3821b0c36106ca))))) (q (q (q (q (w 0xa443ea40e1801e 0x126c25584848fab 0x4a40a0486f8412 0x127424d87f4916b) (w 0x1e7e0e5879e916f 0xb120bfc54302fd 0x6de0af81b70466 0x9ec139883b113d)) (q (w 0x123c1e686fe8a87 0x134c444874709d6 0x123c1e884ee9077 0x64c02b81429173) (w 0x81610282189177 0x1f0631687c10c5d 0xf2c3e082ab0fa5 0x98417047c18c5a))) (q (q (w 0x165e033859684c3 0x159a3e9c0610441 0x1fc245ec515092a 0x18bc30b87f189be) (w 0x169c310872b0e2e 0x22fe3e0813d023a 0x9ea460c0af0ddd 0x188438b48c38386)) (q (w 0x230445f48c58b4e 0x189a45fc8c50c2e 0x23162fd80af1186 0x13a424387bd0909) (w 0x4a4150873509a6 0x13a2164c4f10592 0x99414f82730422 0x50c02e82c88f7b)))) (q (q (q (w 0x22fc3e088c5027a 0x1ef42fd405d8c5a 0x185c316881d023a 0x1f04462813d0556) (w 0x185a02ec05d0c5e 0x6e43f242c99182 0xa7c13984e90402 0x18b4132881d04ae)) (q (w 0x4f408e805d0c2e 0x1cd2164c7c10592 0x1b4c094849d0936 0x188438b805b027e) (w 0x17412b87c10b4e 0x6fc313405d8592 0xa7c08f853f0a2a 0xfca164c2650402))) (q (q (w 0x17ec42781bb0a2a 0x6e424382c90436 0xf343f382730e8e 0x9d43d380b70162) (w 0x137c2e2861f04ca 0x1b4e24386d68593 0x93409a82c90c59 0x65c312818f0306)) (q (w 0x1cac31787170c2e 0x188402e81930b4e 0x4a4398405d8c56 0x1cd605c86608593) (w 0xa8c11b815b00f1 0x81c00881cb0cd2 0x8e410b84848cd3 0x56c39d82c7046e)))))))) (q (q (q (q (q (q (q (w 0x5c38b87330546 0x44164806300b6 0x98c3bd4217840e 0xb26269872c846f) (w 0x56c00882470cd1 0x1e82334c2070546 0x44398815b045e 0x7743cf4217842e)) (q (w 0x1cc63c88520845f 0x1e23c8c7a309ed 0x1c5a3cfc15f056e 0x11ac1b047a19042) (w 0xb1e27882c686c3 0x15d411e823f0a55 0xcc4194849e8f83 0x207624387468fcb))) (q (q (w 0x1882410c23f0dfd 0x13640ac82bb0502 0x1d1c274869d0992 0x121c19783310652) (w 0xa1245fc1d10d32 0xaec34e48c18136 0xca426c84d302b2 0x13a4462c32f0662)) (q (w 0x26c2a248c7890e 0x6fc37185151193 0x13bc19f85670046 0x13a426b84d50882) (w 0x10c424383550e9a 0x1a341b0869108c2 0x22dc45f88c70c42 0xd8634a87e5065e)))) (q (q (q (w 0x7223f2c8ad0a69 0x9cc26881bf0142 0x227c44484e90cc2 0x10c41aa8887115a) (w 0x134c3d388bf879a 0x227c3308274918f 0x7343e948cb86aa 0x231c45688ca8fa7)) (q (w 0x1a2434c84d30862 0x12fc28185070d3a 0x97434686910cea 0xd94327846b08de) (w 0x117c1b0869506be 0x23360be8532918f 0xd9428086d9097d 0x233e1b0869506be))) (q (q (w 0xeec3f580850dfd 0xb3c23a82290686 0x13dc27a87470f4e 0x233c34e84d3059a) (w 0x26c0e4469d86aa 0xd5438c8545034e 0x23141398621003e 0x13ac39e84d709aa)) (q (w 0x232a310c7a509de 0x19d421888ad117e 0x11ac237868d0d22 0x117c34a86890c42) (w 0x26437680ba8ceb 0x86c1108061066e 0x7c29b82cd0476 0x9d40ac85670372))))) (q (q (q (q (w 0x132426c84d504e6 0xf441ea80f50cea 0xcc41948689079a 0xd54197807700de) (w 0x83431083610b62 0x6fc36e406f918e 0x231c34e806e80ef 0x181c43b868c80df)) (q (w 0xfbc27b406f80de 0xb3c04e888a81eb 0x137c14d801f059a 0x9943f386e50dde) (w 0x1be03786988653 0x193a197c0e30515 0x1bc25e86d904ba 0xd941af83610d2a))) (q (q (w 0xcc639a827a80df 0x1ba219bc3d709dd 0xbec1c94355834e 0x14602881f486bf) (w 0xd8605880b70a39 0x1fd2187c30f0201 0xd962fb83e907c2 0x1afc309886f0d85)) (q (w 0x16c619a836487df 0x7f2303c0b10a39 0xe3204ac08f012a 0x7340fc8027004a) (w 0x18860df81c8804b 0xbd606482f50719 0x8643ed802d0285 0x1bc368464f80c6)))) (q (q (q (w 0x1e603780788ceb 0x1cea344c06f0e2d 0x1bc394468d80de 0x936037824c8d23) (w 0x91a34ac06f0e25 0x1bc395424780de 0x1a7603787328d33 0x242368c06f0f69)) (q (w 0x1bc3dc409180de 0x5e03780168e27 0x91212ac06f04a9 0x1bc070424580de) (w 0x56037801481c3 0x1eda006c06f0019 0x1bc125471780de 0x1ca6037885a8497))) (q (q (w 0x20da395c06f105d 0x1bc12d473380de 0x85e037821684b7 0x98239ac06f115d) (w 0x1bc334426180de 0x1c3e037870e8cd3 0x1e8239dc06f0f3d 0xeec200406f80de)) (q (w 0x162c200479f883e 0x1ed625784568f43 0x1ede01a80390741 0x21523dcc0170af5) (w 0xfa417a47e7895e 0x1fae05a85dc85eb 0x5400b800d0b39 0x5400b82e2905f)))))) (q (q (q (q (q (w 0x3400b85e4906f 0x5c2cf4855802a 0xe6a42dc00d002a 0x1cd4006801505ca) (w 0x68a39ac3e3074a 0x4f40a081530116 0x222e19f831082a7 0x22be35b84670cfd)) (q (w 0x177a45fc03b0625 0xf7439a405d80ba 0x11742bb84568e6b 0x200e23a88028aef) (w 0x45c048802d03e9 0x46a3c5c0450f16 0x225c36840418082 0x231e12586ce918b))) (q (q (w 0x3400a80170b29 0x233e04e85349197 0x1e2468c18d00f1 0x45408d80e90096) (w 0x235600a85ac91a7 0x1e236ac46b0da9 0x235246bc199030e 0x182a46ac00d002e)) (q (w 0x231c32c48d98386 0xc4c3a1803e91b7 0x31c38f859c91bb 0xc1c0278709022e) (w 0xa3c07583a910fa 0x238628086bc91bf 0x167a471c0e30e6d 0x116a472c0bd0186)))) (q (q (q (w 0x106a473c1e308d6 0x19c432248e982da 0xcc413948eb8d4e 0x19be1ac866e8663) (w 0x149c06e80a304e9 0x219e13488668a4f 0x59e0b381730a35 0x23b614781e30ebd)) (q (w 0x13c23686d903f9 0x1a82477c28f03c6 0x9a439686770fca 0x9ec26484cd04ce) (w 0x8ec0fa81b904e6 0x43446388af059a 0x3dc145889702be 0x1f960f188ef051e))) (q (q (w 0x1f92467c01f119d 0x239c36247e591da 0x131c3dd828a91e3 0x192431f47bb8e5a) (w 0x23c437587e491e7 0x1f9647688ef060a 0x1d7c18288e70d5d 0xa3c0f187e511de)) (q (w 0x57c08688da8fcb 0xa3c0f1828b112e 0x78c3dd47e58fca 0x8e611c85768f77) (w 0x179a46dc23f05a5 0x105c16748ed85f6 0x23c626f84f691df 0x1d5408848f58c82))))) (q (q (q (q (w 0x1df63be841a91ef 0x2346088818111a1 0x23e6025818d0221 0xcc02582b900f1) (w 0x23ee14788f7056e 0x18ea47ec6eb0bd9 0x13dc26384df072a 0x1f241ad832891ff)) (q (w 0x131c27b47c991fe 0x23f4481c3951203 0x241e37585f2920b 0x16f2481c3f11205) (w 0xadc15c80790f2a 0x242614780c511f2 0xf343f484a30a3d 0x134c44c85270686))) (q (q (w 0x23ac40d87470f4e 0x1a0228fc8ff11ea 0xe4c25182fb07e6 0x132426788090fd2) (w 0x14ec47d80af04ea 0x3dc40d88fd0a4e 0x17ac2f9452784fa 0x242448285270d7e)) (q (w 0x147e13e80f70a3e 0xfc435388ef0f4d 0x1f941d4851f0a4f 0x1bfc0be88a28a3f) (w 0x206c1e883cd0946 0x134c3d388991122 0x14ee34286a70cee 0x9cc13a85371151)))) (q (q (q (w 0x13cc34084a307e6 0x131c1c1835905f6 0x14ec1ca8399099e 0x13cc3ca86be89e7) (w 0x3ac2938905026a 0x3dc1da851f019a 0x23e434644f38fca 0x234228fc28f018a)) (q (w 0x196a293c0450186 0x19c4318453b8f2a 0x228e48083928fd3 0xed432588a985f6) (w 0x1f9432b83a90ca2 0xc1c1d148d189e6 0xfc432880eb075e 0x1f9427988d107d6))) (q (q (w 0xa640d488ce89e7 0x994372829b0dde 0x4d428f863d09be 0x75a467c5b501ee) (w 0x1144468c5110a8e 0x132426682671122 0x219c13d82730172 0x199e0d3866691d7)) (q (w 0x8c3c2845110d6 0xec18a83130672 0xb340b281730222 0xfdc1fd88eb059e) (w 0x233c2f788671146 0x9f433c846505f6 0x5ce34f8687051e 0xa3c0b9804f11ed))))))) (q (q (q (q (q (q (w 0x76c41482cc82e7 0x2fc2f785e511d6 0x119417d80c5018e 0x1a7c147827d0cf2) (w 0x1aba087c173021e 0x76c15c80790f36 0x5ce14782b70b6a 0x1ab41d483b5021d)) (q (w 0x92c3a981f4821f 0x132c22886af03a2 0x119417d8397099e 0x20a634f85b50cf2) (w 0xb34042823d02fd 0xed441448a3859e 0x33407580e7021a 0x1f94356828f021e))) (q (q (w 0x7d2087c4f30ca6 0xa3c47b44f383be 0x23d612586c49053 0x23ee121825100f1) (w 0x114247fc1cb03ea 0x24063c28535034e 0x24161c1809b072d 0x1bbc19c80231202)) (q (w 0x191c18983150dca 0x4d4414851f0076 0xbec2df869b01ee 0x240637585f88a3f) (w 0xbec3cb84650a3e 0x16fc47a81f48a3f 0x132c22881d10ea6 0x39c0868397099e)))) (q (q (q (w 0xbec232828f019a 0x1d4e36083b50d06 0x1d4c28f80c51201 0x1aa436083b50d06) (w 0x197435987e50752 0x1644253410f821e 0xb3c0ba85f68ea7 0x120c42d47e58f2a)) (q (w 0x23d6179803090b7 0x1a52480c3410ab1 0x3ac08b8115011a 0x242e1f888a89213) (w 0x243607180bd022d 0x1da438f80c305c9 0x30e14780eb1212 0x1c6a487c7550231))) (q (q (w 0xcc08b49118362 0x92c02389109227 0x30a488c04f08de 0x30e1478909017a) (w 0x1dbc38f878b05c9 0x78c14780eb0ed2 0xfc414787ba8f17 0xfc429d47bb91fa)) (q (w 0x245606385a28a77 0x245e38480c705c9 0x1da438f8307009e 0xa3c08780eb1212) (w 0x45447c86948ed3 0x1f2234ac0c5051e 0x6343e4c079056e 0x334062828f0236))))) (q (q (q (q (w 0x1f2248cc69501ce 0x33407389190096 0xa3c08788970d2a 0x17ac2f647c98ed2) (w 0xfc43f249198d4e 0x1da63b487c91232 0x22643e4c4a10aed 0x1a9c3d382cf082e)) (q (w 0x1a54066890303c6 0x1da444b878b0f76 0x194220bc28f021e 0x14ee08780c30a76) (w 0x196c29d85eb0bc5 0x5cc31e4417882e 0x23fc46c41738dde 0x9d440c82ce8a77))) (q (q (w 0x243c0668397099e 0x128c426476985f6 0x8c3c2844d08a2 0xec18983150672) (w 0x22a447583f70ed2 0x219c13e846505f6 0x31c0b985e48f0b 0xa3c08b8709015e)) (q (w 0x24443574173809e 0xbec45f87688e13 0x1c2433c476988ca 0x38c07382e70ed2) (w 0x233c34f8309071a 0x16d414780c3018a 0x1da63d383cb0d5a 0xc1c3c2887d0d3d)))) (q (q (q (w 0x19e635686870cf2 0x38c07383090e11 0x17bc33c817301d6 0x16d4147810f0ed2) (w 0x31c2f241738ca6 0x5cc3584679817e 0x8e403c4173882e 0xa3c025828b01ce)) (q (w 0x179211cc1e30b6a 0x2bc063827b0a76 0x39c16781650236 0xa3c355828b01c6) (w 0x1e2c11c81e30ca6 0x43c20b81730b6a 0x8e60dc86e482e7 0x105e13382690a69))) (q (q (w 0x7c29dc1a70a69 0x9d413984510e13 0xe5c26784cb0706 0x119417d851f019a) (w 0x2444362451f81ee 0x1a0c027890d10e2 0x30c35483090a3e 0x1acc14785bf0d82)) (q (w 0x2192061c0c5026a 0x231c362451f8386 0x6da3b4c28f0b7e 0x1142c7822f0396) (w 0x1b1c43b86150ed2 0x1a5407180e70d76 0x43c14780c303c6 0x245a061c1730cba)))))) (q (q (q (q (q (w 0x3ac43e89090e3e 0x1bac359410f851e 0x5cc32e80c30bf2 0x12840e884588187) (w 0x6de072873682e7 0x233234ac02b05ed 0x17ac316473782da 0x8a440982808ed3)) (q (w 0x22c400a4785844e 0x56c097478b824e 0x1e9c47784f6825f 0xa0c3d187948f77) (w 0x16641b585328f47 0xa8a1b5c4110aca 0x1e442a2412f825e 0x206605f89148fcb))) (q (q (w 0x9ca426c0af0dc5 0x812458c6610376 0x72c2d242058486 0xd6c27c48bf839a) (w 0x1c2c11048cd86ba 0x23661fa88e8919f 0x233a3bac4610ee9 0x2212467c061039a)) (q (w 0x26c384488588ce 0x1c642a286eb0f02 0x1ba2384c26304ea 0x5f411381a7003e) (w 0xb3c16687810136 0x1c642a288cd1036 0x188a374c26304ea 0x3dc384862d0592)))) (q (q (q (w 0x882474c3a90e13 0x94c45f85a50056 0x21dc31585fb0cd2 0x1d1c0db8627090e) (w 0xf2c0628617071a 0x17ac3d385df0652 0x23a4374862d0c3e 0x6de06187090186)) (q (w 0x196c1d482c90ca1 0x196c26987e48cd3 0x196c16486690ca2 0x6de06181b70c32) (w 0x7c11380850ccd 0x9d416682cf0f02 0x151438c80d901b6 0x199e13183a90d3e))) (q (q (w 0x19a60e581dd03f1 0x134438c844909e9 0x7443e4444984c6 0xff234fc71909ea) (w 0x15143ca88910722 0xff634384d30892 0x98c26987a30d3d 0x189433383fd0d5a)) (q (w 0x6dc35886530186 0x2141138354836f 0x26c16682cf0e32 0xb321aac01f0a8a) (w 0xff640d884f1042 0x9d440d83550f01 0x18bc359869b04c6 0x30e0db865d0186))))) (q (q (q (q (w 0x6de40d87c10599 0xb3a224c4dd01e9 0x14c426846678e92 0x213c41045318cc2) (w 0x57c12581f48d3f 0xd2411a81b28dd3 0x139a0d9c7db06a6 0x69c3b842358912)) (q (w 0x49c0a980ac8693 0x1af4237870682a7 0x1c1e025811a86a7 0x11bc125888d00f1) (w 0x3b409080ac8e13 0x1c240ef81f681db 0xd52090c46f0496 0x16c3484147828e))) (q (q (w 0x6b60d681d88e93 0x18400c47a38532 0x1f0609e8143024e 0x5fa3e4c1690fed) (w 0x18c3c541498292 0x343dc47db9142 0x85c3e047b9802a 0x19d610286748f83)) (q (w 0xb3c37181470f01 0x9b414141478a8a 0x208613482748fef 0x1a52446c04b03e9) (w 0x6643ea434f869e 0x1f5606088e28d2b 0x2312130c50304c1 0x4447f48a1851e)))) (q (q (q (w 0x149e0038526917f 0x1cea459c2171165 0x225c374473b912e 0xdae1ae836a8dd3) (w 0x1a7a3dec4d90f79 0x2140a4469f847a 0xa6a0a4c2cf059a 0x1cfc141466b8cd6)) (q (w 0x1dc20a5c14d0296 0x1e8e13584df0f46 0x1672409c8130ef5 0x3ac2ec4897824e) (w 0x123c22048c58d4e 0x10442a6859891c7 0x13d4116847f0f46 0x1e8e13587710e82))) (q (q (w 0x23a623284610cf5 0x23ae1f483e10f15 0x3242d6415382a6 0xb9c43148ff8182) (w 0x31c020486384e6 0xbe01782e28083 0x35c4098173050d 0xeec1c0839282e7)) (q (w 0x211e423877a9027 0x12a2481c34f0719 0x623c8c4df0f22 0x3242f2490d8182) (w 0x1274261490f8182 0x245e06481429223 0x1132423c0d7108d 0xa1a21bc475086e))))))))) (q (q (q (q (q (q (q (q (w 0x15bc1b7428783a2 0x12342b649198a52 0xd0c2b4491b892a 0x1d1c3d3884f123b) (w 0x24861e6891a923f 0x1e9c1a183bb1005 0x147448d48038e8e 0xf4c2b349238376)) (q (w 0x13d2492c5130a2a 0xfc441249278946 0x7540e9877e904b 0x1ae20e9c2810506) (w 0x1c2d6477f8f4e 0x22c428a4929801e 0x24ae10b859c9163 0x6400388fb0fa5))) (q (q (w 0x5043a4813c91f7 0x123c27747498252 0x24be24a84ee925b 0x1f12498c17b0fdd) (w 0x96448847c58496 0x1404315425986ea 0xaec31d43758c4a 0x14041d5491184ca)) (q (w 0x24ce371862a8757 0x24d613182650c2d 0x1b4249bc2270599 0x73401846658cca) (w 0x22c09e40438086 0x11ac22b408b8282 0x71c4304939895e 0x1e040e0883890c3)))) (q (q (q (w 0x202e1d2880a9277 0x24ee3c081bb1275 0x1244231c1c308c5 0x135c1e886dc927b) (w 0x9d405888b0927f 0x135c1f949418cc2 0xf8442a49438ace 0x3342a2494587d2)) (q (w 0x3ce0f180f2928f 0x23d24a4c0b50dc5 0xe943a548f58092 0x6a41e085128e97) (w 0x1b4128800a9297 0x18447a400b8346 0xf8445a41a3839a 0x23d6094813c916b))) (q (q (w 0xa0c16780f904e9 0x1f9c183494d84c6 0x202c40087350756 0xf942fa43ab8812) (w 0xb3c0b2816f0e96 0x8f416647358756 0x135c1ff83948e97 0xeec1ca43ff898e)) (q (w 0x13ac274891b0702 0x14bc299858707fe 0xd641ad839887ff 0x1d2c49d43ff87fe) (w 0x1d2c1ff452f8d0a 0x5a40bb852f01ae 0xffe20a84f1059e 0x14be4a081c11079))))) (q (q (q (q (w 0xb3c297874b0f91 0x18221ffc3ff0c3e 0x1cd41ff85fb046e 0x161e045869087ff) (w 0x1a9a1d5c3ab0d85 0x18b41d58735846e 0x28426843ab87fe 0x1a1c29787c887ff)) (q (w 0x25063a586ed059e 0x25044a7c6ed0c15 0x5dc46d43ab8756 0x14e4349893a91b7) (w 0x24ee28088db0e96 0x165e1ae8597094d 0x24ee1d5893b1281 0x18424a0c33f0881))) (q (q (w 0xeac49d894f0a02 0x24ec37683749277 0x119422843758756 0x235c06143ab85f6) (w 0x53c2a2493b8336 0x8941078550929f 0x13a414c8145059a 0x1ea431f420f89b2)) (q (w 0x1ea627584d90bfa 0x2546444884f0c19 0x10b2489c0351225 0x1d423f9c37d0fe6) (w 0x76c45f475188d6 0x54e060815292a7 0x19ba4aac84f07e5 0x19be1ca839301b6)))) (q (q (q (w 0x8ae14c822b09e9 0xffa4abc79b0da1 0x71c0df85350876 0x1b94377878d09d2) (w 0x1ca21ffc26509b2 0xf442b34959854e 0x257642784ef12b7 0x53614d814d09ed)) (q (w 0x13ac1a18437092d 0x119c3f0443789d2 0x13d440182cc92bf 0x170a401c4d30f2a) (w 0xdec2604961842e 0x8d626a823492c7 0x1c72467c20d119d 0x40a38ec1b90386))) (q (q (w 0x13d20bcc03d02f2 0x7c41c496589be 0xbcc178883692cf 0x26c0d38202906f) (w 0x12a43b8874109ea 0x12101c22b003e 0x13d423f81a9013a 0x8ac00f87410536)) (q (w 0x204444d88e292d3 0x134445683830702 0xb840cc868891c7 0x39607283a092d7) (w 0x25b613284df09a1 0x30a099c3c70265 0x1d661cd8759081a 0x43e02783a9021d)))))) (q (q (q (q (q (w 0x13ac26a884110f5 0x134243dc4ef0922 0x15a421d896f877a 0x1c8444484e90686) (w 0x110a4b8c4d904ca 0x2c4410416182c2 0x161e093858692e7 0x150a4bac2fb108d)) (q (w 0x134c2a1c89f10c2 0x25e6430883c92ef 0x2486275892109d1 0x25ee36084d30d7d) (w 0x245a4bec959027d 0xd5413a491780c2 0x21b40d643558f02 0xa640a28227010a))) (q (q (w 0x9ac16682cf0502 0x21b634781ad89b2 0xa3c07188f91141 0x76c44688a092ff) (w 0x201c1d1488d851e 0x260e12d82e09303 0x134c32082ab0d81 0x121c2b1498589b2)) (q (w 0x135c1e684e6930f 0x98c34783549313 0x16c34e498b9036 0x17524c6c60f0b72) (w 0x14dc29f498f8dda 0xa7c050811f0176 0x125c23b847909a2 0xffc1e883cd0426)))) (q (q (q (w 0x1afc26c84eb09d2 0x241c09a80f70d1e 0x1bbc372801f04ca 0xb3432082cf02da) (w 0x263c4c586290576 0x30c4c7453f8d82 0x14fc20a82cb09e2 0x1afc2f586c08a7f)) (q (w 0x241e29f86570a06 0x195c4c5c98509d5 0x14bc4aa498f8a7e 0x2646057827892ab) (w 0x8ac0a6854f09e9 0x1c4c03d868f0532 0x190426f82650b72 0x195c15886c1054a))) (q (q (w 0x25cc2a1454f8a7e 0x126c1f0882e8a87 0x264e4678917093a 0x3044cac8eb0279) (w 0x85c4c9859d024e 0x17cc32b85b912b2 0x183c3d18641120e 0x1afc36084d30de6)) (q (w 0x1ad429f86570a06 0x241e2a7862904c6 0xa443c6896b0c81 0x9742dc88330baa) (w 0x264e483853f0cae 0x14fc32b825d10ad 0x14fe4c985f3120e 0x227c444893f131d))))) (q (q (q (q (w 0x71c0df80b10a2a 0x14fc2ea827304ea 0x18a413186b50d1e 0x225a29fc6bf0a9e) (w 0x153e10b813d122e 0x225e06480c11255 0x159a483c25505c1 0xa440ff492b90c2)) (q (w 0xab446b493f809e 0x840118278931f 0x12c450427985de 0x14fe29f86bc85df) (w 0xe2e1c3838b0235 0x80a4b4c4df12d1 0x654332420389be 0x25c435a46658da2))) (q (q (w 0x1a3c13a80b50dca 0x1afc29f82650baa 0x265e37986b49327 0x16724ccc4e90d7d) (w 0x85c2a787d30b0e 0x1ab42dc83e5112e 0xf3c3d245878a7e 0x9ec13381c70dba)) (q (w 0x1224247897304ea 0x161c2f9859d816a 0x121c248860f04a6 0x1afc2ea868f1332) (w 0x161e35e89930c82 0x183c0dc86750a9d 0x1bcc13983e5131a 0x9d405780b50be6)))) (q (q (q (w 0x161c26484d30d82 0x14fc35685d50b72 0x1ad44c986410d7e 0x9944b882728a9f) (w 0x17560cd874e8b0f 0x1a742f9c8030d81 0x1d3e35f85b90ceb 0x1ab42a783b30baa)) (q (w 0x19d22eac6bd0a7e 0x1af435f85b906fa 0x1fca33ac53f0d5a 0x20bc3e186c112f6) (w 0x1d3c0cd842f07ba 0xecc2dc8163048e 0x19d42a7853f0d5a 0x1afa2eac6bd0baa))) (q (q (w 0x14fc35688e10be6 0xdcc27d45d58baa 0xf8c2f9869d0336 0x1ab42dc85d50766) (w 0xdce35f854f0a7e 0x265a27dc8030d7d 0x1b0415d862904c6 0xdce1b9860f09f6)) (q (w 0x21ec0df83d70db9 0x1b8c3c080b90166 0xd4a27dc8891082 0x21b4314810f0612) (w 0x1afc1b98641009e 0x153c29f86ad0766 0x6fc21d88e286a7 0x237c24486a30dca))))))) (q (q (q (q (q (q (w 0x21b4233862909d2 0x1364132854f0d1e 0x19f435f83730c82 0x1ab21a9c6b506a6) (w 0xdce2a7853f0766 0x1a6431487a30d81 0xd4c32b85b90e26 0x195c4c586be8bab)) (q (w 0x19022f9c3cb06a6 0x16e44c286890baa 0xdcc3ab837d0d7e 0x1ab41a986570be6) (w 0xd4e35e854f0a7e 0x82a054c0a90265 0xa342d34133802e 0x443b6892886e7))) (q (q (w 0x153e16485e48a7f 0x4d43d3891d0e8d 0x13dc1fb872d0b5e 0x16fc26984f50946) (w 0x11742dc45d58576 0x128429f859b0baa 0x134c2d9803909ea 0x3c00382a50b46)) (q (w 0xdc15d85bf0022 0xd401b828b051e 0x26042de453f8b7a 0x16a415d85bf0a7e) (w 0x1c40348039006a 0x86a29fc5a700e6 0x125c12b84730416 0xf3437685ab0b76)))) (q (q (q (w 0x150c2c484870686 0x6e44aa84e909d6 0xe9449485e504e6 0xd400783a110fa) (w 0xe42d78011000e 0x136414a85a700e6 0x1ce2de853f04ca 0xa3c105c6d903e9)) (q (w 0x14fc01986e50372 0x16da01bc0370b4e 0x217c2d7841512e2 0x1bb42f245a98a7e) (w 0x3c00386e50b52 0xdc29f80111252 0x252c37240378b7a 0x2c414c829b029a))) (q (q (w 0x9d43d380b5016e 0x99426c80111252 0x3c0ce854e8b53 0x16d22a7c011000e) (w 0x153c08c82c90766 0x16cc01980350b52 0x169c1b982b10b7e 0x16f401b85ab00e6)) (q (w 0xb3c2d140378a7e 0x44003800f031e 0xd4057811302ca 0xa440d040738066) (w 0x244c038806900e6 0xcc01a80af0226 0x1a601b826304ea 0x3fa039c6e3006d))))) (q (q (q (q (w 0xda07fc0d302d6 0x1edc2d981a1846e 0x4403482c99252 0xdce05b881680d3) (w 0x11020d0c1a11251 0x68229fc74d0046 0xa0c01b41a18022 0x153c07c80728a9f)) (q (w 0x16da039c0111252 0x13541e8856710c2 0x16bc4c484e909de 0x150c2db454f92e6) (w 0x1df22a1c5af09ca 0x153c2a18039006a 0x3c2f285bd04e6 0x24a40d085b3000e))) (q (q (w 0xdc13180730022 0x98c2d783548073 0xea42d985a30d9a 0x179401b80690072) (w 0x1a60088007001e 0x722039c5af1245 0x1cc27584d50b5e 0x210443383d509de)) (q (w 0x98c1398275003e 0x6fc2db4073806e 0x1c00785e500e6 0xdc13182730022) (w 0x63c148861a80e7 0x9d405780730b36 0x3c13e80710066 0x98c01c8011000e)))) (q (q (q (w 0xe62de8069006e 0x1a601980350e5d 0x2d42d083b30e19 0xce0578033006a) (w 0x16ca01ac3b300d1 0xd41644069846e 0x1c00780330b36 0x1a2038c011015e)) (q (w 0xd44948071074a 0x9d4019859b015e 0x4401c803704c6 0x1e2d58007001e) (w 0x1c01b85af028d 0x3e3678352800f 0x11c2008c447060d 0x111c1844033888e))) (q (q (w 0xde2578352806b 0xd4a01cc4470d91 0x115c1a9406988b6 0x1ce22c835280e3) (w 0x79a0d0c45d06a5 0x11a41a941e7888e 0xc1e23683528593 0xd4a184c46b06a5)) (q (w 0x78c1a9435588a6 0x111e255835283c7 0xd4a229c4b106a5 0x7941a943038606) (w 0x7760ee835283cb 0xd4a0f0c1e106a5 0x11541a944578e4a 0x11663e3835288ab)))))) (q (q (q (q (q (w 0xd4a1bfc37f06a5 0x1f3c1a9445b8ffa 0x20e041835288bb 0xd4a234c72706a5) (w 0x18e41a9446b90ba 0x11c6395835288db 0xd4a255c78306a5 0x1ce41a9422f845e)) (q (w 0x12c64378352895f 0xd4a2a1c57706a5 0x231c1a9454f8fce 0x166e36a83528aef) (w 0xd4a2d0c8e706a5 0x229c1a945a78cd2 0x5ce0b983528b53 0xd4a2d5c87306a5))) (q (q (w 0x1ed41a940f381e6 0x16ce49c83528b5f 0xd4a2dac75106a5 0x134c4aa435390d2) (w 0x11bc1bd831c8b6f 0xe243328018863b 0x2bc13a82630b4a 0x163c065800707ca)) (q (w 0x25dc40285688197 0x222424787a712e6 0x172c2ca87470b3a 0x135c31043898aae) (w 0x13ac277827306e6 0x22244b988770e7a 0x1bb406585e48b4b 0x123c41f40cb81ee)))) (q (q (q (w 0x1db4233856905d2 0x155c2f283b10af6 0x165444482e3071a 0x1c1e583890196) (w 0x25e4444855712b6 0x12fa2dcc9730b2a 0x20c27f82470846 0x15ec40982fb006e)) (q (w 0x202c1d885010b3e 0x13a42f284870032 0x16242dc84d7079a 0x32c1c6859510ee) (w 0xb8c17283890b1e 0x1652041c0070796 0x172c04185570b4a 0x32e05a881e8107))) (q (q (w 0x259a1c4c05d0c31 0x6ec13a85390e96 0x246a211c26504e6 0x13a439087bd0782) (w 0x236c21145a589b2 0x16e61ea84ee8847 0x1e22ddc0070e1d 0x1c3444079800e)) (q (w 0x16fe003868c8b7b 0x9322eac0070d21 0x1c123424d800e 0x17ce0038698848f) (w 0x1b42307c0070d39 0x1c048461b800e 0x188600387128123 0x1c6a12ac00704a9))))) (q (q (q (q (w 0x1c1994629800e 0xb8e00382e28667 0x1c5a122c0070489 0x1c1254639800e) (w 0x190600387288497 0x1cca238c00708e1 0x1c1304657800e 0x1be003806e84c3)) (q (w 0x234a2bbc0070aed 0x1c46b4665800e 0x96e003825a8cd3 0x1c22090c0070241) (w 0x1c3e24675800e 0x1a26003896a8cfb 0x255a017c007005d 0x1c41b468d800e))) (q (q (w 0x1a4600389588d1f 0x24ea34cc0070e91 0x1c4be469d800e 0x1ab600389068d47) (w 0x260a35ac007131d 0xaac3214007800e 0x1b0a35fc6590d7b 0x4ba360c6c5103a)) (q (w 0x4e0098207042e 0x912097c6bf0d81 0x1a263568689030e 0x1a4400c80c10f81) (w 0xf43c346bf842e 0x1b2606b84a88d83 0x149c367c0e700f1 0x1b4602586208a4f)))) (q (q (q (w 0x3c145803b0f59 0xaec312428b83c6 0x43c008887c8dab 0x76406787ec821f) (w 0x462384c7710952 0x12c08c470d8cd2 0x115e1d384568e1f 0x13fa389c30900e5)) (q (w 0xea44844717806e 0x39618180e48e37 0x1e3a392c6f30d55 0x98c39247278522) (w 0x1e6c31047258c16 0x1d72394c1e3051a 0x1cae24881c308c2 0xf040e081bb1179))) (q (q (w 0x1b9442786d7013a 0x18f43de87210dde 0x27635886870576 0x3cc2bb804f0609) (w 0x274305472f851e 0x1d0a04ec7250c4a 0x129426787d104f2 0x9e617d8827072e)) (q (w 0x247c13c886701b9 0x156c48d853d07f6 0x213c3a384950ace 0x1aaa06ec3f708ca) (w 0x1ac404e86b30e46 0x6642f9409d8c16 0x1c1a130c26104f3 0x7742d941998332)))))))) (q (q (q (q (q (q (q (w 0x13242ce84e88a7b 0x2a2d9c0b504ea 0x245c0a088b5024a 0x864241894510aa) (w 0x27403080c90fa6 0x85c0a985e48017 0x161c31e4125813a 0x1d8c0058125824a)) (q (w 0x1aac09a86b10d0e 0x199c04e86af04a6 0x492005c2cb01ee 0x4d4355800b039a) (w 0x1ac434380f70cce 0x2182005c2cb013a 0x17bc13a82730166 0xd0c34388890ace))) (q (q (w 0x210426c84eb09d2 0x49631e86b10bde 0x4920a9c1b50439 0x49631e86ab04ca) (w 0x1aaa0dac46f111d 0x1a1c09281350b0e 0x183a092c6b10c7a 0x2bc2f7894711f2)) (q (w 0x49434386e309f6 0x2c2e880c30d62 0x30c09286d50596 0x30e165800b0ba2) (w 0x6fc00f84fb0a69 0x1a1c0a341258f02 0x1aac061828f0c4a 0x4f2005c00b0ba2)))) (q (q (q (w 0x50a045c08b0baa 0x1a1c2c340c38fb2 0x87635586b1026a 0x126c42a894511e9) (w 0x27410b890f093a 0x179409389948907 0x1a4448784830fa6 0x27410b8653049e)) (q (w 0x2c10e863d0d5e 0x194c3708694843b 0x1742241c2630016 0x120a27dc6251292) (w 0x16f431284fb0cf2 0x17bc0058653054a 0x20743584483843a 0x81c155821b0d66))) (q (q (w 0x194c12784830396 0x1da005c09d0016 0x2e405986e51082 0x13a413a848f0912) (w 0x1ac4343826509b2 0x2c31e821d0bde 0x1b44007400b8d56 0x944121807880ef)) (q (w 0x87612a8218813b 0x134212ac92b092d 0x206c34f44838722 0x13ee3d383cd07a2) (w 0x743f1872d01bd 0x9ec37184c904ce 0x2d40b88275020a 0x113200ec9730196))))) (q (q (q (q (w 0x1184065c35906ba 0x10c434545d18d16 0x132c06545d18ba2 0x3142f445e58726) (w 0x10641e583d5071a 0xd6c1ab83a90d2e 0x1a5c36986368bdf 0xc2412e82ab08ba)) (q (w 0xc1422a445d8ba2 0x24c42e785ef0c17 0x1a6c185845d0c9a 0x187a22ec5d10612) (w 0x99413186370576 0x117622e86928bdf 0xb9c1ac83570621 0x119c345445d88ba))) (q (q (w 0x182a22ec8cd08ba 0xc24466869b0a9e 0x2c18585d10d26 0xc0c034445d88ba) (w 0x182e15986408a9f 0x2a1d8c3b10015 0x14140054197832e 0xece1d9800a8a0b)) (q (w 0x2a283c5070015 0x6440054195832a 0xf961f2800a8323 0x2a280c5010015) (w 0xf8c00543e787ce 0xdc61b8800a87c7 0x2a204c4090015 0x101c0054405880a)))) (q (q (q (w 0x102e205800a880f 0x2a210c4210015 0xde4005437786ee 0xdf61be800a86f3) (w 0x2a1dbc3b70015 0xe9400543ad875a 0x6760ce800a874b 0x2a1eec3dd0015)) (q (w 0x100c00543df87be 0x62e0c5800a8807 0x2a0c4c1890015 0x67c0054185830a) (w 0x66e0cd800a833f 0x2a217c42f0015 0x10a40054425884a 0x10ae215800a8853))) (q (q (w 0x2a213c4270015 0x10541b1400b885a 0x8c620a823086c7 0x1422216c4150a15) (w 0x1b434e4415882a 0x1e146800680db 0x662072c3af01c9 0x1ac33e41998522)) (q (w 0x1de14880768a13 0x8aa0a6c4df0299 0x114c260422b89be 0x55c0cf8079049a) (w 0x320abc425085e 0x142e190831f068e 0x130a0eec1dd0a9d 0xd642f2454f86ee)))))) (q (q (q (q (q (w 0x24c21245e586b6 0x233434d40938852 0x179623385e48c4b 0x35c34d80f30c3d) (w 0x1a2c2f28399119a 0x1a142e78673060a 0xd641d283b30762 0x17ca079c69306b6)) (q (w 0xf8c21245e586fa 0x1174339463786e2 0xf74048879c8c7b 0xb241bb84250016) (w 0x3ce34980f30c7a 0x3cc23084310195 0x67408a40cb8d16 0x11b4347831a81e7))) (q (q (w 0xddc1d884030606 0x102c391869a8637 0x94c30286970496 0x181422c86248c0b) (w 0x1744339869306ee 0x32e34580cb08ba 0x233434d85010d25 0x18163fc80cb8196)) (q (w 0xf2c1ea87dd0bd1 0x187a312c0cb0d2e 0x24c432680d70562 0x12ac34283990196) (w 0xd6c1ac82c9006e 0x1a4c2e888cd0d36 0x173c312860486b3 0x173a1acc63d06b2)))) (q (q (q (w 0x1a1406080d703d6 0x7442ab861f050a 0x17bc2f484ab0632 0x11542d7853d0b6a) (w 0x1a6c0b283d5006e 0xd5c44c87ef0832 0x32c34b835b06ba 0x117433982c905e6)) (q (w 0x32e34983590ba2 0x7ae266827f0755 0x72213fc371085d 0x32c28d41c98196) (w 0xd5e06585668633 0x19a1acc0cb0a51 0x32c29540678196 0xd76065853286b7))) (q (q (w 0x15d222ac0cb0ad9 0x32c28c445d8196 0x143e065850e8957 0x15a2193c0cb064d) (w 0x32c24b45198196 0x146e06586fe892f 0x152294c0cb1021 0x32c41c40558196)) (q (w 0xfce06583f28a57 0x226a299c0cb10f1 0x32c296453d8196 0x155e065889e8a5b) (w 0x5fa2b3c0cb1075 0x32c0b3417f8196 0xca6065832882cf 0x1ffa2b4c0cb0e6d))))) (q (q (q (q (w 0x32c415456d8196 0x16be06588a28aeb 0x6da1fec0cb07f9 0x32c2a841b78196) (w 0x52606581488aa3 0x74a2e7c0cb0f91 0x32c48c41d38196 0x17a606586dc8ba3)) (q (w 0x24922f7c0cb1235 0x32c10746058196 0x187e0658970841f 0x238a21bc0cb086d) (w 0x32c4ae46258196 0x108e06584228c7b 0x25da2dbc0cb0b6d 0x32c2d2464d8196))) (q (q (w 0x6b606581ac8b4b 0x24822cec0cb0b39 0x32c06e46538196 0x16ce06585b281bb) (w 0x4922c3c0cb0b0d 0x32c0a341258196 0x9560658254828f 0x250a27dc0cb09f5)) (q (w 0x156c1ab40cb8196 0xb2418d466785da 0xd8a18dc30310b2 0x4a40454673878e) (w 0xd0c23a84968117 0x10462c984108cf3 0x9a426880a104e9 0x16f233ec8610876)))) (q (q (q (w 0x1302342c6ad033e 0x11bc2a746878496 0xb3c042820e8a9f 0x2a107c26b059a) (w 0xddc190468b86fa 0x1a4e248874c8d23 0x15e225dc46f0975 0x1e22bcc3db0a1e)) (q (w 0x12fa0c5c18b033e 0xdc2cd4247848e 0x1a5e15a85ba8d2b 0x1a6e310819f000d) (w 0x74a06cc0d9072d 0x1794260469d80f6 0x101438b45e5806e 0x1aae0ca80788d3f))) (q (q (w 0x12b4400840b048d 0x119623288228d5f 0x145230dc37d0c35 0x8940d485cf003e) (w 0xb3c37286ef12e6 0xa661328299059a 0x9ea358c1c11161 0x1e2011c0230042)) (q (w 0x38c05e88f901da 0x3b622e8752817b 0x11ae18481e308d5 0x1ace23783770645) (w 0x1192369c3e50bf1 0x22aa23bc47708ea 0x197435183e107d2 0x163c32788aa8d47))))))) (q (q (q (q (q (q (w 0x1a8c15081270252 0xa9c32082a9048a 0x85c32e85bd00b6 0xa860278470848b) (w 0x2d431785db076a 0x9cc13d8263015e 0x1d743a684670d06 0x49435d42a98d8a)) (q (w 0x1aea092c6e30166 0xa3c0ff81b90a66 0x3dc02781250c5e 0x49630a825308de) (w 0x132435d859d09d1 0x4942ed80b504ea 0x70c24882a8824b 0x1b1c10681248b3b))) (q (q (w 0x1104059853c824b 0x131426a84d704ea 0x190623384e90992 0x190434181250d89) (w 0x49636382a9037e 0x1224420886704a9 0x190629982a9891e 0x1b1c2ce8615024a)) (q (w 0xcfc29e8558824b 0x9d422084ef0166 0x132426284d509ae 0xadc03c459d89d2) (w 0x6441db842e8c9f 0xb2c12246a386ee 0x1840e6821c848b 0xcd4104878b0b1e)))) (q (q (q (w 0x87610b8245065a 0x257a122c5070e05 0x32a19ac1c30922 0x12241398865105a) (w 0x141c34d40cb8eba 0xbfc2af84108dab 0x13e426384db0726 0x107217fc3f10e5a)) (q (w 0x159203ec07d00fe 0xbfc0408317067e 0x128417c807308be 0x112c1b5841903a2) (w 0xa0411684c70726 0x136c36580db0e7e 0xfc439684dd09f2 0xfc00081d880ff))) (q (q (w 0x14842a5833f062e 0xd64033866f0aea 0xdac22f841900fe 0x8b417c844b00e6) (w 0x1284140839303a2 0x36c26384dd09b6 0x1b2c39684f90e7e 0x46a03fc82507e2)) (q (w 0x106a0ecc04f076a 0xf2c4c342ff87b6 0x17044b088fe862f 0x8444b443598b8e) (w 0x1b9437786d70e82 0x16f2108c2630bc2 0x9d405783b30332 0x178a108c21104c6))))) (q (q (q (q (w 0x17dc108836b828e 0xedc3eb421180fe 0x84411b85c08727 0xec41bb842e8423) (w 0x59e28a816687e3 0x15420aac15500f1 0xaa42ce4227844e 0x8fc11e83188553)) (q (w 0x106e0cd80788823 0x18ac225c2bb0c85 0x148637986b689f3 0x72c00c456584c6) (w 0xa3c234887f039a 0xe622f8039009e 0x14cc0e381bf0551 0x184401c86b70553))) (q (q (w 0x11a60a3862b0bea 0x1c8c36b844b0d89 0x18ac23486b70f56 0x51c315444b828e) (w 0x6440628393051e 0x1f0432143938896 0x161c1f28191018a 0x221c30882a90bea)) (q (w 0xe4e1c986b7115e 0x6260cd818900f1 0x66e1a0833d0621 0xe4c2eb85b30d6d) (w 0x65405787c0867b 0x13a426485bf04ea 0x1f6c0c288fa8897 0x32448644698f82)))) (q (q (q (w 0x123c1ab83b908d2 0x18ac225c44b090e 0x190c3088147045e 0x161c4bc888910ee) (w 0xe4c2eb89730d6e 0x11a619e85f507ca 0x25e444482170895 0x161c315864312e6)) (q (w 0x1adc3958611028e 0x17d41f283930bae 0xfca19ec469067a 0x13a424480cb0cfa) (w 0xe4e275846707a2 0x2192176c02305d9 0x20f42eb444b8cfa 0xbb4225843d0072))) (q (q (w 0x51c2ad83d10c56 0x155c27584e90c22 0x1adc1c9867f10ee 0x13e43624039867a) (w 0xe426984d9028e 0x137c14c40398d86 0x78c147875e85db 0x13d42508542867b)) (q (w 0xcf415886c509be 0x1dc0f182a50c86 0x31c2e5407784b6 0xeac2658396867b) (w 0x242c2c7444b85f6 0x21f405f859f0af6 0x1ec401484698022 0x76c14484b90222)))))) (q (q (q (q (q (w 0x188402581f503fe 0x1ad4147825d04c2 0x1052014c3b500ee 0xa61d980290562) (w 0xa3c16c86d103e9 0xa4368811884c3 0x9840ef8669051e 0x1a014c2610512)) (q (w 0x167a003c0290d6a 0x442014c0bf018e 0x98614782ad0cd2 0xeca156c2ad0e19) (w 0x26440cc42d98ce2 0x18d4132862105b2 0x19dc00381b9054a 0xac4341801110fa))) (q (q (w 0x2fc13042d980ee 0xecc08d44b981c6 0x1c8c46244cb833a 0x3dc48586a10c12) (w 0x1c0e6801110fa 0x24f436344f980ee 0x13e42a1c6bb0c2a 0x1dc00382b1039a)) (q (w 0xa3c01682610996 0x1da27cc2d9000e 0x194217455b9216 0xcc283862106fa) (w 0x7bc03b828f0396 0x1882019c19d000e 0x640ce85070d16 0x31401983330826)))) (q (q (q (w 0x6741d984cb10ea 0x4443e828f0ab6 0xce27884b900ee 0x182435087230d4d) (w 0x1c019859f0396 0x1dc008887d05b2 0x150a019c4f90972 0x1dc00381cb0562)) (q (w 0x194158858e80cb 0xb6425c84f90066 0x19614782ac8067 0x1c0dc87450c85) (w 0x18840cc80af054a 0xce019846f076a 0x21d431485bb0361 0x19a414783b5008e))) (q (q (w 0x43c01a84b90492 0x74422541ef80ee 0x6c40fe857b0b3e 0x19443a80cd0b76) (w 0x43c1248669051e 0x1960f784b900ee 0x33413082b108d1 0x43c2cf857b0896)) (q (w 0x7f40e884b900ee 0x7bc03283b3051e 0x19412e801880cb 0x96c0d840658972) (w 0x16ec3cc4077851e 0x194016826101ce 0xcc03b8007051e 0x27c48040078da2))))) (q (q (q (q (w 0x114449403384ce 0x1de391868080cb 0x9ca0f7c6e704e5 0x841a0855904d2) (w 0x180c461874d0e0a 0x860dc81a50396 0x1de0e680770c05 0x15ec03b81ef0d05)) (q (w 0x8633d81b90042 0x23da03bc6e70de5 0x94c0fa80c70512 0xa3c02280770c06) (w 0x1bba03bc0070c96 0xcc3a640c792d2 0x70c46186f30a3e 0x121c3e985e68067))) (q (q (w 0x94c34087470552 0x1dc34180330c06 0x8433d88e90036 0x99406386e48067) (w 0x223431a868300ef 0x1cac30182530cc6 0x223412f88a0818f 0x15ec063868083df)) (q (w 0x19fc33d80210066 0xce12184f28043 0x1b4063c12b0c9d 0x13c43f8863501c2) (w 0x2fc07180ad023a 0x228402588f68257 0xa3c05f812b0d06 0x84003864b01c6)))) (q (q (q (w 0x2fc07188288043 0x1ddc35d412b8096 0x2b2121c12b1142 0x90c32380c7818e) (w 0x2fc09588a101c6 0x1de421c850c8487 0x88c16242498756 0x9240d388d102b6)) (q (w 0x2e408780ad0d52 0x38c04c800704fa 0x1d7c0ef80bc84b7 0x14ec124425f851e) (w 0x7c2fc825f0d52 0x191c37786e504b6 0x228412180bf018e 0x3dc04c80e30256))) (q (q (w 0xae403c412b8042 0x92611688d08487 0x7d408d81df0835 0x92c0f7859f008a) (w 0x21c41d98039051e 0x1bac177828f0766 0x9d405782730372 0x43c48884f10256)) (q (w 0x1bbc2df863a821f 0x46408a804b015e 0x96e14782cf02ca 0xb3c3f881370ddd) (w 0xadc0258078826f 0x59a12fc28f0236 0x132413481c11122 0x97c057827504f6)))))))))) (q (q (q (q (w 0x182416781a502ca 0x59e09b863b0cc6 0x11408d806d0c9d 0x39c0b3859f0052) (w 0x4dc31d828f04b6 0x23406341678d52 0x38c05f80e1022e 0x4dc31d828f02ce)) (q (w 0x23e4121408d8d52 0x23f414782b7018a 0x12c03681190766 0xaec15b82b900f2) (w 0x1b60038651051e 0x31e003808d0ca1 0xaec06385770071 0x31408481070bda))) (q (q (w 0x39c0038651051e 0x2342d040c780da 0x1c328804f060a 0x42404684708213) (w 0x18ea046c0070ca2 0x23405780c70dde 0x23600386510072 0xecc063c5eb0d4d)) (q (w 0x1a9a046c6a9011a 0xe2c0184109910e 0x167c03081cd122e 0x4340848609042e) (w 0x18ec03687d50216 0xecc33b832908ce 0x1aa4062828f076a 0x2342f680070ca2)))) (q (q (q (w 0x86445a885a8217 0x18417a81cd0fa6 0x85c073859f013a 0x1b6062806d0faa) (w 0xca427b822b0291 0x1822073c26509be 0x39c31d806d0212 0x1c32886a901ee)) (q (w 0x1b6085808d0bda 0x118433b82a10071 0x314085806d08ce 0x2342f680070ca2) (w 0xa3c293406d8d42 0x426472897e811b 0x1a92085c12b0b3d 0xd40f141678dd2))) (q (q (w 0x2284346831d034b 0x90e352806d051e 0x2284035872f0d49 0x105c139425b80da) (w 0x194407b810f1186 0x97e350806d000e 0x1a9412581ff0372 0x12c035828f0036)) (w 0x12c14781ce83ff 0x228403586a50496 0x228430481ff00da 0xffc25b00da)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32038231518424479794610180),(3,12953510041),(5,9445732883617782431840),(6,128657491853445),(7,8892159406476566265958),(8,13423403111),(9,119859318202531),(10,128657491853459),(11,128657491853475),(12,131952268165252),(14,69825498161177),(16,900820541056540744),(17,565253),(18,70125815077915212482134149),(20,963859390968012886),(23,108312969625746),(25,6789226074075802402952),(26,14362927207),(27,140203907735654),(28,1966145),(32,7969822190145161535621),(33,7231902881003271716997),(35,1044945627757355141),(40,495231632795855984555747049604),(42,22971287808256118655918084),(46,106115086336028),(50,8560118009301302452357),(51,222654191878160),(52,127556637737062),(54,1144031965378453590),(55,1153027620029792413),(56,130857454321766),(57,1071984267951915110),(59,8523309100),(60,11678236816),(62,53332622319629),(63,69825498636343),(64,53332622319625),(65,729663412841750553),(69,990912327095394452),(70,6752292043634789974149),(72,1450145),(73,9445732885817342435424),(74,1044950024864448657),(78,11879686302),(83,7969961822626277163157),(84,122608030015637),(85,117659959255191),(94,6789226073524972757139),(97,5903665250101810405435),(99,963840145755914269),(101,37782769240641387075543076),(108,391858252256043027),(110,172884213672606684951612496260610226757656),(111,25993897523213369436422148),(112,842273746370896019),(114,968384431072108646),(115,571992890763608088),(118,4649079464413601824814),(119,999917328065290387),(121,65289115531148881464295520),(122,69827176439899),(127,436879402505281556),(132,631414104319131323298661687382),(133,35560905822302251453703432389492654145),(135,631409873078722110008592965661),(144,8892235968220457369758),(146,139646433271837),(149,60453043178194001980088385),(151,131957300658234),(153,8634058123377506631851),(155,69823350923293),(162,549474892626935839),(163,532535),(164,3542202739854049247256),(165,69822679605275),(166,69822948196383),(169,584378427566128469632441680012),(170,11678261392),(171,5192893615759578259755803716927584),(172,1053962173263855674),(175,101167352037535),(176,4612172464368527310884),(179,64684320575451788242649174),(185,70125003020314914723389465),(188,436889297707253777),(191,29015916919841163728584720),(194,88521357631584),(196,95668317397088),(197,106114550341728),(200,88521223381088),(202,88521223315552),(203,106113677893728),(204,972883632652976273),(205,490949539156009030),(206,106113677860960),(207,106113677795424),(208,130855172620390),(209,905318643394576517),(210,117661100335271),(214,563006032876888119),(216,1044936280432205960),(217,5192893616969020610720845159334061),(218,8892235968219987607705),(219,3911146642273403936813),(228,2535571103424877847793002120101892),(231,8560118009301235204228),(233,3800277004653141557252),(236,905324690909896852),(238,1044953324540158054),(240,11745419366),(241,12282290278),(242,100616522457190),(243,100067035111527),(245,3800421132487614685207),(247,9408924945718388744345),(255,70125593644932582153068630),(257,38385571736290644273176597),(258,842269349196890252),(261,828753601908244545),(263,68723839295543),(264,702631366697082908),(267,102815948365981),(270,9371815286988483043454),(275,220700573614456848),(277,69822948196399),(279,102815948365926),(280,941364485729419361),(282,68726658211932),(283,5838921753),(284,1351739),(288,11216075287318893994000),(289,7896111794837211258966),(290,8892402629997260972128),(291,77380144857966262831390878),(292,4095420400186157056004),(293,16174686366),(294,132504104607902),(298,32947139699608022293979154),(300,9445818460806594273425),(301,963870935839719510),(303,4340930886511173037808554929848324),(310,216057726263300),(316,140200685871257),(319,77380144776890474221011040),(323,11207630870),(325,72844569857856028568395796),(332,67074571853849),(340,563007134804312093),(355,864791195691499647),(356,132506789159014),(369,108312768168068),(370,109412279795844),(374,69823350923289),(375,140200014717065),(379,112163609419908),(382,179226167279687),(383,861643747622124462981955977244),(384,179227241136199),(385,118210990497894),(386,14362935495),(387,15638012006),(388,16175145062),(391,2693544428269966901268),(395,130306959990909),(396,217706389553168),(397,1085485721185992800),(403,222658218901580),(404,69825498456123),(407,828762947891437715),(408,26642513949),(409,120407396073604),(410,68726255329325),(411,68726725124125),(414,729667262273962108),(420,32439284310051),(423,13423386765),(425,140203907399782),(426,131407277514854),(427,217710416576588),(428,5608481266640972120088),(429,215507366297616),(430,224853215133712),(431,463922444504809545),(432,224852409786389),(433,1144036915529629793),(434,128657692524572),(437,105563585699868),(439,1513262256791060496),(440,132505178579040),(441,55528692850693),(442,1148517972080861209),(443,132505178546272),(444,114912455172192),(446,132505178087520),(447,16174669926),(450,1824007332880343058),(452,100059853537308),(457,563017030409396297),(462,8191327264457341984921),(466,14564384864),(469,463924643527991334),(470,119311441272928),(472,14564270176),(473,14563876960),(475,119310501748832),(494,14832853088),(495,121510732996704),(497,14832738400),(498,14832345184),(499,121509793472608),(502,32040113316027771239383056),(503,1058448725091598380),(504,9445818454209255964768),(505,1783494180103602273),(510,37782510936673213630234669),(511,563005485268557848),(512,12913288357382577635358),(513,122610245099616),(514,140202699612256),(515,122610244640864),(516,140202699579488),(517,140202699120736),(520,1783461189855322142),(522,141304291786849),(528,122610379268192),(529,35738087694361),(530,9445732885817342951520),(531,8191345279406278180960),(532,9445732885817342558304),(533,9445732885816805687392),(534,141304291393633),(535,9445723876418527690848),(539,309521885896230007989437251628),(547,132507192090726),(548,8523620443),(553,132507191599206),(554,224307486343244),(555,118210990096486),(556,77380661380295731948421222),(557,8892402610752518905958),(558,216061149134924),(561,486445391383437357),(562,495452590436966473),(565,132506923229286),(566,1085496717242605670),(571,490951190168395849),(573,549500184615862322),(577,4501446958981254103063),(587,4021867644610805334060),(595,1648386740300103726),(596,3959873558),(597,220459195646028),(599,999917328266346598),(600,1085496715363328102),(605,9445818464107209760944),(624,58827831918634),(637,4686035998006323847213),(640,141304358903904),(642,141304358510688),(643,141303418986592),(644,8892267502762154139788),(645,579426064126848921316006887557),(646,3689546993468761587716),(647,213862125879372),(648,216056316706820),(649,27202085455049552476389380),(650,218255339962372),(651,220454363217924),(652,3911142140323983622172),(653,3911115109377417396240),(654,224852409729028),(656,16106537005),(658,3252489),(660,3911101602428839280644),(661,1697253593662961614852),(662,8113944328358792930730794553851922),(663,26642587673),(664,119990389043708177997250564),(665,68726255026205),(666,1254504710997364850692),(667,3252501),(668,4362330137),(670,32040260867454665727688722),(671,3984965150914137309189),(672,3350811),(674,450582),(676,3252519),(678,3350823),(679,9445818463005349118048),(680,220701673461628944),(682,3350833),(683,1783494180103561313),(687,3252551),(689,69827377856604),(690,16106577965),(691,38388006913699795450445840),(692,1842025578270933025),(693,3187055),(694,3726688208735562776580),(697,3219805),(699,8892159406475358306406),(700,4575269962973801185308),(707,563005485201448988),(708,774708206148550700),(711,1144003375592931454),(714,89070240825444),(715,4649079464410648657936),(717,9445818464107209531494),(718,37782916828106971838390276),(719,963859390498111574),(720,132504440201318),(721,864780198695960640),(722,224308761157677),(723,8560081978854344818790),(724,130857454297190),(725,8892154899027104694374),(726,729666712316706840),(727,3542067620869038112792),(728,121510732726300),(730,140203907276902),(731,572025878662717465),(732,68726725287965),(733,12953460894),(734,12953542800),(735,12550856848),(741,89070240825468),(743,1783461189653897241),(744,3542139695506580029456),(746,102815142985872),(754,633902378027490718114477031520),(756,3911115109376611991556),(757,69827377766429),(759,1837537374759501869),(761,17114341520),(768,65893984305373307922112576),(770,2150175606465544301824016914726916),(771,1841990940970098692),(773,140200685871261),(775,17114292368),(781,1148550410157875296),(783,4612140934770270183452),(784,12953510032),(786,20771662150585680144408009005160874018),(788,70125667436400930001584260),(793,837758600931737658),(795,9445818455309774594144),(796,9445602261634725028000),(798,14610384315711524388909),(800,563009883583381533),(804,102261359853597),(806,4686036000207494389778),(809,1837537375631974445),(811,106115154321565),(815,21103969149531002270681780360933687300),(816,26642636804),(817,102816619536547),(818,65289927187899670227787924),(819,3911115109379162546180),(820,106114550341785),(821,66496823744040407331651605),(822,1053962173263904832),(825,1144036911503073377),(826,8892235968219853389982),(828,4095668131704727093292),(830,1787996129591074853),(834,9445602263284059578464),(835,9445818464106941382814),(836,9445602263284059578521),(837,77380144785897670455730272),(839,128657491828933),(840,72846340893919642727284832),(841,563006585048506404),(842,9445881516151260160102),(843,17114341553),(844,8117553783566545166484),(845,140750441865312),(846,5350019682377314541572),(847,9445881516150118727776),(849,77380144776882224662519904),(853,783714856452989024),(854,9445602263284059578528),(855,633902378027508755604878762080),(856,218256078315538),(857,8892303531561588949088),(862,140203840249914),(863,72543666613567726715904132),(864,3837359656632313913361),(868,47832715681817),(870,53332152868895),(871,824254399589310608),(873,1144035809843478556),(874,132504104656992),(875,8389492795),(876,1450049),(877,9445602261634255102097),(879,3691282452),(881,450580),(882,483364),(884,8892159406475895406728),(885,6510092317),(886,6510092313),(887,483348),(888,8892375579807764914321),(889,6778404909),(890,14832083052),(891,15906611325),(892,122060556427423),(893,100065961246871),(894,85220338917426),(896,9445818464106941382849),(898,56631627382820),(900,30829785363697012236820484),(901,11878793260),(903,7969822190145161576593),(904,128106594926636),(905,1085498365368909926),(906,16107651092),(908,450598),(909,968375087236587668),(910,8560117987306237329445),(911,101167352012950),(912,8389361723),(913,69827377799213),(915,8560194579841018019993),(916,1085478024068391014),(917,68726389776429),(918,69827176439895),(920,145687572529156),(922,117656066121753),(925,842274297670320272),(926,8389361715),(928,69822948196394),(929,468414498119122961),(931,8523849836),(933,4362461229),(934,59380540940324),(938,1318977),(940,8080646800015084748953),(941,8389492835),(942,563009334029361188),(943,968375087236694169),(944,539807145985594446414204797064),(946,752158319288533062),(947,8117436673482216865932),(948,819724957679796253),(949,486445941273698372),(950,4362313753),(951,968375087236694163),(952,3959873574),(953,1220658),(954,60480052568134),(955,6778478637),(956,463926292795432998),(957,47832447205401),(959,8523645020),(960,450596),(962,69822679752751),(964,3355680793),(966,68725986779165),(968,972895725535322167),(969,8117346601489669456017),(970,8523849822),(971,53332421566534),(974,5192893615759615162255549444726960),(975,866596112242180292797012377630),(976,15053110669932885622814),(978,8389361684),(979,8523849820),(980,102266125131868),(983,1153027619291398297),(985,1153027619828269201),(988,1053962173263970376),(989,572025880340865089),(990,68723436527642),(991,9445818464105129156753),(992,72543666586538431497871508),(997,792728653180010605),(998,65288783381669163500494898),(1000,38387305910397901178519568),(1001,1062946280693801093),(1002,842273746169569427),(1005,66498963701488990584733843),(1007,716157013416116371),(1008,59380608049188),(1010,972895725535838263),(1012,7084387463660657369152),(1013,774704900767686677),(1016,8523309082),(1018,128657491853436),(1019,216057726025732),(1021,141295700705376),(1025,69827377807425),(1026,69827377733723),(1027,14966317181),(1028,572024230268117079),(1030,119687567279481713177509904),(1031,8892402629997260832849),(1033,51133398310982),(1034,38387305919409498479984711),(1036,864780199165861952),(1037,6510092319),(1040,163859),(1048,1351829),(1049,68725986533401),(1050,4612172464368527310916),(1056,8389353501),(1057,8389402715),(1058,1368119),(1059,47833453879321),(1060,14462814860124271362078),(1061,463922444504735766),(1062,1220663),(1063,8389484589),(1064,3355762723),(1065,9445818464105330712752),(1067,1153027619291373721),(1071,3959660569),(1072,218259836411922),(1073,108308875485220),(1074,57181383196708),(1075,237587),(1077,468430992672432175),(1080,7969822189595405746312),(1082,7969817686545936883848),(1083,8389435437),(1087,7416419880578258722952),(1088,121502545084448),(1089,6778445869),(1090,59380406493229),(1091,68726456885293),(1092,8389484645),(1093,3837341646082565283910),(1096,69827176489007),(1098,1044936280230731909),(1100,69827377872990),(1102,3837359656632179630088),(1104,140200014717072),(1106,436899746289295377),(1108,572013783833829449),(1110,468429893161000965),(1112,218256078159876),(1113,628940037776913478527738871934),(1115,1085497816955330684),(1116,68726255525965),(1117,8117436673481881297029),(1119,6789181033131055235208),(1120,247725469846380563),(1121,6778363924),(1124,3691159571),(1125,128657491853412),(1127,1062944630352420928),(1128,1992455546986249207812),(1130,1053962173263577112),(1132,572010485164548127),(1134,79792941346134117385961476),(1138,7895936133009253769302),(1140,13422633063),(1141,995398333597196435),(1142,7379400247656378327068),(1143,53332690051137),(1144,8523595835),(1145,12482723869),(1152,4021714505177285935108),(1153,990910678700294285),(1154,47833453600787),(1156,7969961814929762885780),(1157,572013784035156041),(1162,7084279391566741782592),(1163,990887036516016261),(1171,69827176521831),(1174,68726255485005),(1175,68725651382317),(1177,16107618324),(1178,12483739699),(1179,4362461223),(1183,8560194579841018003609),(1184,3984965149814424313933),(1187,1237047),(1188,3691225113),(1190,4362526745),(1191,6375792671),(1192,11543748715),(1193,6789226072975619637384),(1201,77380144857964063338397841),(1202,8523726907),(1204,4685738734590984757269),(1206,69825565704251),(1207,549493036850831410),(1209,204819),(1210,463918595274367001),(1212,218259836313618),(1219,130300651741276),(1220,68726725288027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292223,get4 s2292223 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292223 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fc4a988950215 0x2284035804b04b6 0x1c328828f0486 0x1b2085c06d09e2) (w 0x15c04641098212 0x43c2cf85ed0062 0x7b40f480290256 0x1c32881df03b6)) (q (w 0x97a014c06d09e2 0x11bc00d80318386 0x42c35086a50612 0x6e4372863a80af) (w 0x7b603681ef0576 0xcbc0f680570b3d 0x1a94184846f0052 0x7ba014c28f0216))) (q (q (w 0x10c04640578396 0x17b401988e500c2 0x4ac08782ef0b3e 0x13c40038651051e) (w 0xce036805700da 0x7a40e6832f0b3d 0xa430480570066 0x42c352830908de)) (q (w 0x1102014c06d051e 0x6d447484310f96 0x1a841478253001e 0x1a94014802b05ce) (w 0xb8c304806d05de 0x54a007c029005e 0xae196834d00be 0x26004887f05ed)))) (q (q (q (w 0x94400482390055 0xcbc450863b0096 0xa3c304800f0576 0x2b2007c02900da) (w 0x484352402b817e 0xcac098802a8067 0x2284161804b0012 0xa3c07182bb0212)) (q (w 0xca004c02900da 0xa4004802f051e 0xae03688a100d6 0x3c01580310d41) (w 0x24171801b03c6 0xbc0b340098052 0xa3c004832f05de 0x1ba2004c02900da))) (q (q (w 0xaec31d86a50472 0xa3c00481db05de 0xaec098400980da 0x3bc0ad83c70ce6) (w 0xeb407580bd015a 0x45a007c28f1212 0x3ac14780450752 0xebc008800e8037)) (q (w 0x1dbc48481df03c6 0x1c7c003801b0b46 0x2fc007c28f01d6 0x3ac38f89150012) (w 0x1c004800f051e 0x58c008839c801f 0x1d7c0ef81e300f2 0xa3c08c804f0096))))) (q (q (q (q (w 0x3a00dc00901d6 0xea400d8165059e 0x132414e40098012 0x1a42007c225052e) (w 0x212200dc04f076e 0xc140d0402988ba 0xc612981b48057 0xe8200dc46f0035)) (q (w 0xdec2844033874a 0x17e1d980f280af 0x772035c4dd09ed 0x254422a406d860e) (w 0x13ac1b083d1079a 0x23613981bf04ea 0x17f4306885f0b0d 0x2b4046860c815b))) (q (q (w 0x17f4132861309b2 0x14ac289800e811b 0x138c16782cd02ee 0x2c405b876d0532) (w 0x3e29c826504ea 0x184437281b90241 0xed413a80af10e2 0x17f41478265009e)) (q (w 0x161c32084e8815b 0x2f62fe84d90726 0x183405e80ad0c05 0x23604685c30c26) (w 0x78c39d804b0415 0x2b6147808d0bfe 0xbec23289050491 0x6fc05684310ef2)))) (q (q (q (w 0x9d4139801f0372 0x1192056c00904fa 0x184205ec7790492 0x1cec0af804b0aee) (w 0x9a445680bd03c6 0x9f405684cd04ce 0x24233828f011a 0x18442378046815b)) (q (w 0xe3c01a81db0b12 0x13c147887f0012 0xc7c0dc8862817b 0x8c48040e383f6) (w 0x21943f0826704d2 0x1c4407140ef84e6 0x118401a83b5017a 0x13c004838f051e))) (q (q (w 0x184205ec0ad0c06 0x78c183873b0de2 0x2340568603017a 0x1852056c60d051e) (w 0x99c42840bd8576 0x75a071c97311a2 0x3ce2268451045a 0x24dc0eb410985fa)) (q (w 0x43e11482cc8217 0x8ec24383770979 0x129c16987470c9a 0x113c250810f0b9e) (w 0x6fc28885470216 0x118421880ef038e 0x25e42c988890616 0x173c167410b92e6)))))) (q (q (q (q (q (w 0x4662808458822f 0x1bb440183770c2a 0x11bc08582cd0476 0x170c2ff827d0c22) (w 0x42e309860d015a 0x1934247880507b1 0x119c15487470f4e 0x4ae4b989790afa)) (q (w 0xb32087c10f094d 0x2f2098c43110d6 0x42c30186130256 0x23405685c30c1a) (w 0x65c1f283f0811b 0x141c2a740ad8a0e 0x42e18484c0817b 0x185415280770bf9))) (q (q (w 0x17f203bc08d0562 0x9bc460408d89b2 0x135426b83568257 0x56e10186e482a7) (w 0xc240fb85e50525 0x14d407b83750e16 0x15140e881a70136 0x6e403b85fb0e32)) (q (w 0x170a0afc501003e 0x2b435185ff06ea 0x59e28083e500ee 0xcc29a89750c11) (w 0x15140d380cd0136 0x59c30180110e32 0x4d403b85fb02be 0x6fc306415f803e)))) (q (q (q (w 0xe4c155808c82ef 0x2c41ba850d0bfe 0x14d20d0c01f00ee 0x5dc0d081cb9192) (w 0x9cc0af801f026a 0x180c03b85fb04c6 0x1dc42685fa82bf 0x10243ca861482ef)) (q (w 0xaa42ee41a187d6 0x6860d084270322 0x10b42f587670bb9 0x17fa0eec6130c2a) (w 0x184428181e9828e 0x1dc2fd817703ba 0x1dc0f485fa83bb 0xacc0cc807883d3))) (q (q (w 0x4ec2ee41ed881e 0xd8c2f5818702ba 0x184c0f481ed0c2a 0x12fc1aa84c282bb) (w 0xe6c0748011049a 0x18440f4815d073e 0xd1c0bb81a103ba 0x184c1d4834f069a)) (q (w 0xcac185860d08ce 0x3a40bb838c81d3 0x251c1d040e98752 0x6841b3831105f2) (w 0xe3417380770bf6 0x1834233861302ee 0xa4408d415d8752 0xacc2f586148343))))) (q (q (q (q (w 0x6840c786690bba 0xbdc013815d03d2 0x3a43098177071a 0x1892013c3a90616) (w 0x134c3a388890876 0x2372074c1bf08ce 0x177417d80b30e62 0xe34173815f06a6)) (q (w 0xc2c18280f70766 0x6fc371801f015e 0x119c13980e90c2a 0x1824309860d04c6) (w 0x9e03b85fb004e 0x7c2dc80b30391 0xe4c44484d70396 0x9cc00f81bf004e))) (q (q (w 0x184c30682630dc6 0x184407b80770bf6 0x3a606b884a804f 0x8d4273848f08a9) (w 0x5de26c839282bb 0x4420d0c2ab0bf9 0x51c2fd4111928e 0xfd40a841cb80ee)) (q (w 0x11ea069c0d30296 0x25bc1ab415188fa 0x9cc3d3867d0876 0x134c3a38489091e) (w 0x17ec0f4c26303bb 0x7b6309860d00ee 0x185430987210341 0xf2c0e585ff03da)))) (q (q (q (w 0x57c3f585c28343 0x185430881a1004e 0x180c371861303da 0xfca013c0770bf6) (w 0x21841558167011a 0x170c05a80b10bba 0x2544385846f127e 0x18540e585ff0c1a)) (q (w 0x6e413a802703da 0x1dc2fd826304e6 0x12ea013c6130c22 0x5ac06940778e16) (w 0x34e0f08726811b 0x48c0afc2a700f1 0x65c064813d1176 0x116c015416787ca))) (q (q (w 0x614355402b83ca 0x13240e0827282d7 0x61631e84e91162 0x11120d0c3a50f21) (w 0x72e21884670386 0x11540f2c56905a1 0xb4c0be805483db 0x28c1cb40558d9a)) (q (w 0x154468838302a2 0x11fc3a68215037a 0xbac17481ed0916 0x113411687970396) (w 0x119c3bc843105f6 0xe5c0a7835e80ab 0x23442a5838300ce 0xbec226822d01e6))))))) (q (q (q (q (q (q (w 0x9b41c1815080cf 0x1b340db835b0a22 0x1134116879700ce 0x15a417f40a385f6) (w 0x12ac22a83ed0afe 0x28c0d3874d0916 0xbac1748055047e 0x113411687970396)) (q (w 0x119c3bc843105f6 0x11343cb822d07fa 0x10c423382fb0ef2 0x3b202ac1cb05d2) (w 0x1244391898912a2 0x236428d40a3841a 0x15fc11f84a707b6 0x117425581ed0b22))) (q (q (w 0xdb4040808881db 0xd6c03e823f02fa 0x1f62c1881b0802 0x9b43fb80a502a1) (w 0x100420c830d01e6 0xd7418c858b0a92 0x206c45285110946 0x6f403e857307b6)) (q (w 0x128c02a82eb0e9a 0x72c17480a301da 0x3b424584670862 0x1f60e582e90146) (w 0x2060b6817d06b5 0x5b40be84490b2d 0x1f603e8325059e 0x2261e283bf0831)))) (q (q (q (w 0x28e0d7826d03ad 0x3b61e183bd0831 0x10640b685690f41 0x135426d83db083e) (w 0x2262b9808908ba 0x3b422e848b08c5 0x113c17580a309a2 0x1f4226830d0112)) (q (w 0x10c40e582e900aa 0x28446140a388ce 0x1442050c0ed070a 0x28426881af04d2) (w 0xba404480a30a96 0xc34227805505d6 0x72c218807d089a 0x8fc1ad405588ce))) (q (q (w 0x15404082d31036 0x117202ac6eb0e96 0xe6a03ec48b0926 0xfe40354081874a) (w 0x1744245807d094e 0x10c4233844d0e9a 0x15ac2b8823d05f6 0x154174836f0ade)) (q (w 0x20341c0835e80d7 0xba4291852500fa 0x35428d40898916 0xbec1af83990702) (w 0x16441fc807c8143 0x2843e8810f0b2e 0xc542458089007e 0x10c4233844d0e9a))))) (q (q (q (q (w 0xbac174823d05f6 0xe5a035c70500d6 0x149428a803f01a2 0xfc406835e807f) (w 0xfe17482fb0a52 0xe0c28a80db0631 0x1f617d835f0732 0x22626783910505)) (q (w 0x2240a881eb072d 0xbec226803f00fa 0x119c218877900ce 0x53c3fb8570807f) (w 0xc542e8807d06de 0xbec1748067007e 0x110421884670ef2 0x1ac0e281bd0426))) (q (q (w 0x1542188467047a 0xc540438102807f 0x2d44614055807a 0x1ae060858e80cf) (w 0xb8203ec85f11e5 0x21e14882790d2e 0x1aba044c259004d 0x9a050c61b0936)) (q (w 0x18e401340a384ae 0xff41e8892e81a3 0x2a06ac8430e96 0xcdc22a40ed8312) (w 0x16bc1ae88410bde 0x40e166823f109e 0x5c006801505c9 0x134c131829a82a3)))) (q (q (q (w 0x3240608594835f 0x3b61bb80ec836f 0x174a073c13701cd 0x174a09bc5d90e46) (w 0x176409b87470c82 0x134c4488802826f 0x4dc0a484f6837b 0x4de2ec84d3037a)) (q (w 0x134c27d81e50ca5 0x1eec09b41cb837a 0x9a09bc5d909a6 0xbec3ba41e58f7e) (w 0x7b6112855083d7 0x107209bc1370b91 0x35c2f641ef8f3e 0x10241cf41fb8b82))) (q (q (w 0x2430c41ff874a 0x1b402386288417 0x394181804f060e 0x84e10c8026808f) (w 0x199210ac22d0e31 0x61e1488075030e 0x18aa10cc0390cb1 0xe432c8007128e)) (q (w 0xe432c818f022a 0x1c2b2862a844b 0x17a11cc0390cb2 0x43402585f3082a) (w 0x8e438588570222 0x1c315818f044a 0x24ca086c0390cb2 0xe432c8007015e)))))) (q (q (q (q (q (w 0xa4410c410d821a 0x222435b410d821a 0x2c41e886d704aa 0x9cc13a84eb1086) (w 0x18ac131810d0bae 0x86410684d9051a 0x115c30f8704844b 0xe3417382f70d6e)) (q (w 0x1bec11b86a5074a 0x50c09e891700c6 0x4d411283e5032e 0xa34315810d0bae) (w 0x70430342258432 0x9cc37785a50376 0x175c11280270473 0xa343158263021a))) (q (q (w 0x89610c86430d86 0x2bc10c828d1265 0x233c00c4225844a 0x17bc0c24019842e) (w 0x9d40dd80b106c2 0x61613182731086 0xb2c467802702ce 0x6447586be82cf)) (q (w 0x661658295025e 0x98c00c8521004d 0xa5409786c302ce 0x864146862b0596) (w 0x66112810d0bae 0x4be01c860b0cb1 0x16c13a80af0185 0x9c15885f3126a)))) (q (q (q (w 0x8e2061c295025e 0x4342eb812f84ca 0xf0428c40c38186 0x13ac24684950f7a) (w 0x1b0a0b3c4d90dae 0x30e10c86bd0186 0x1c5204ac1d10129 0x1882112c933054a)) (q (w 0x8e6013814300b6 0x1b1409e811d0fe1 0x30c20a819707ca 0x9a121c225015e) (w 0xa943e0862b0aca 0x89405782430c86 0x30c20a83e5032e 0x59c38582e0844b))) (q (q (w 0x190c1658135032e 0x59e00c822500de 0x1fc40a583490a25 0x99413a80b1016e) (w 0x18ac32b82388297 0x2bc1e5814b025e 0x9cc13a88430f4e 0x1bc321826502ce)) (q (w 0x1b1400c8135044a 0x1b0c08685d70186 0x1e3436140198432 0x1c42f85d680df) (w 0x17d432182190c56 0x33425440c38032 0x2d42eb829100be 0x642fa86e3015e))))) (q (q (q (q (w 0x17e06186430432 0x190c00c806f0be9 0x1a742de405f80be 0x2d4152893280df) (w 0xe432c80190bea 0x77435b401980be 0x1964003862b04c6 0x6600c85d70072)) (q (w 0x17c00c82ab0d89 0x6636180390cb2 0x5ca01cc1c90b39 0x9a02fc84705f2) (w 0x73401340c384a6 0x4be24e8026821b 0x9a0a5c49b004d 0x86c01341678442))) (q (q (w 0x18e0318026839b 0x9a10dc21f004d 0x81c013421f849e 0x1860308026840f) (w 0x9a110c20d093d 0x16401342098412 0x16e02d802680b3 0x9a0e7c20d039d)) (q (w 0x198c01342258f26 0x90e30080268473 0x9a127c8b3004d 0x940134251916e) (w 0x85e10b8026804b 0x9a129c8bf004d 0x23ac01342558fa6 0x816102802684af)))) (q (q (q (w 0x9a021c043004d 0x8343d4425992a6 0x96e34c8026841b 0x9a12fc6ad004d) (w 0x166c0134261922e 0x9be258802684db 0x9a117c22f004d 0x27401342798b4e)) (q (w 0x4e0098026813b 0x9a144c689004d 0x1f6c01342958d2a 0x68e0d18026852f) (w 0x9a14cc685004d 0x8740134247848e 0x6ce0d98026843b 0x9a018c031004d))) (q (q (w 0x284013406580ca 0x22e0458296804f 0x5400680830b59 0x38c2274083802e) (w 0x164c29a810f0262 0x99c04f86610552 0x1c1413d82730046 0x2224218872b0f02)) (q (w 0x214120402388c2 0x27e16682cf10d6 0x10c423086610aa6 0x10c404f40a1838e) (w 0x24311409f88c2 0x36e06d8282821f 0x4c62ab88b902a5 0xa620a9c97312f2)))))))) (q (q (q (q (q (q (q (w 0x1f4461862f051a 0x7e2120c6bb0dc6 0xec0618321034a 0x9ec08281b90386) (w 0x1972082c6e30c5e 0x2d42fc80ad059e 0x1aec1d88377020a 0x7dc2838292815b)) (q (w 0x12840e8827d0982 0xbf4226845101e6 0x1444061855d0a8e 0x6e40df81c70386) (w 0x1184218897301de 0x11bc056838f0636 0x3dc18583770d76 0xe6c008837e815b))) (q (q (w 0xf7420184290316 0x18ba082c507074a 0x1b1a0d2c6e30daa 0x2d41204299866a) (w 0x136433586ee8483 0x65c10e864704ca 0x1b1c12085f907ca 0xb3c32e85070532)) (q (w 0x2b635d80ad0d06 0x2b436381530d75 0x9062238244815b 0xa2a122c16f0da5) (w 0x69214cc25d051a 0x98c056828301f2 0x1aa0d2c6d50c5e 0x21dc127821704c2)))) (q (q (q (w 0x9142fc85870c8e 0x5940d2865d02de 0x1ae35d86c7015a 0x87443086e50c8d) (w 0x1b1c4b988770262 0x5c42fc817b0cba 0x1ae35d80ad00d6 0xd5c330865f09ed)) (q (w 0x15b428640ad8892 0x53c014416f8356 0x1b407286288053 0x39a036c307009e) (w 0x200c2fc40e585da 0xdac2ef85f50b6a 0x1682073c5e30bee 0x14bc18c414f860a))) (q (q (w 0xcec445417182fe 0xe5a0bfc8130a32 0x23b41cb40298052 0x1e541dd8678834b) (w 0x6ae3a384d309ea 0x39c13a80a104f5 0x2bc122c5e30be2 0xe341d285ec8537)) (q (w 0x1c1407782e706be 0xeec1de84d104e2 0x118426b84eb0796 0x9142f880e70862) (w 0x155404f802284e3 0x123c28c84550f4e 0x17c42f1888901ce 0xa7614d85f704e2))))) (q (q (q (q (w 0x1104277833f0a31 0x10c42308271053a 0x17dc444829b01ce 0x6942f642718be2) (w 0x26c1c6830b0752 0x21841738667098e 0x110c29f844109d2 0x914073843108c2)) (q (w 0x3ba0d2c5f11112 0x13941c982458cfa 0x39c23083cb034a 0x170445c88430262) (w 0x9ca0d2c5f102a6 0x15540d2873d013e 0x9c442188b908aa 0x178c14d85f71112))) (q (q (w 0x17e204fc5f101ce 0x39e04f82ab0f2a 0x1c3a0d2c2b1013d 0x7ea138c3b30522) (w 0xa0c066827103fe 0x17cc2f0818b04d6 0x6942ef82ab0566 0xaac04f418b813e)) (q (w 0x13a433e8130834b 0x17dc0fdc6e509b2 0x62c2f881a50bc2 0x69613281dc8317) (w 0x17dc2f8818b0bf2 0x8542b385f083bb 0x39c4a784d309ea 0x177c0c585f90bee)))) (q (q (q (w 0x27c2de807b054a 0x1a2a0ffc1dd0bc2 0x7fc28383a5033e 0x177c1f582110bda) (w 0x27c15285bd01ce 0x17e42fb81dd0bc2 0x334138409f8316 0x16f416d8545082a)) (q (w 0x27c2fa40e78556 0xdf401b84c0813f 0x62e22f84610032 0x27a0cbc197013d) (w 0x1ac00c41dd816a 0x1c0ffc5db00d7 0x12c36742118c5e 0x4560c4811b022a))) (q (q (w 0x1b1c35d81250b0d 0x9ae1f2809e8313 0x27c0c883e5049d 0x191c35d812510ee) (w 0x62636380af0312 0x27c0c880c5049d 0x191c35d81251186 0x9d43d282650796)) (q (w 0x7fc0c4c1890d8e 0x68c11c858e849f 0xffc43b80c50c8e 0x21fc35d8125013e) (w 0xa3c363824f009e 0x68e317806b0bb6 0x89402083870085 0x16fc2c7818d00b6)))))) (q (q (q (q (q (w 0x21dc32382390faa 0x68c341828f02ee 0x31412786c70c5e 0x10635d806b0bb6) (w 0x197402086eb013d 0x1060a3824f0422 0x119c32388870439 0x63c0ec868302ee)) (q (w 0x314020865d0522 0x1b1c35d8125013e 0x1ae02581108083 0x1060ff80410311) (w 0xe34062c0c5013d 0xb92088c3cb07aa 0x64404f4125808a 0x1623c80048313))) (q (q (w 0x142a0c8c4310b41 0x11b4181806d0eb2 0x1b61d7804f08de 0x4620d1c69f0081) (w 0x95c045411986ee 0x43608682048117 0x110a0cec19d0f5d 0x19220ffc4330916)) (q (w 0x101c37c42118dca 0xdf40ca842e843b 0x98c0ad86ee844b 0x8e61f0809e82b7) (w 0x1d1a127c4d31011 0x50c04f42578cf2 0x2ae05581128287 0x44e12e85070339)))) (q (q (q (w 0x10404385030d6d 0x1a841d487e4810f 0x97442b850700fe 0x134c00386270d6e) (w 0x44c35b419d810e 0x21c0ce809f0bd6 0x11e1da8046810f 0x1020cec4d90c7d)) (q (w 0x25bc28c42718812 0x13ac274848f0876 0x6fc0e4429b9112 0x18d42df861c853b) (w 0x140408c818b129a 0x119c23082190db2 0x13bc28c833f0882 0x134c26b8041053a))) (q (q (w 0x9cc1b9829b098a 0x25cc09a85870596 0xa5208cc88910ee 0x86443b85010142) (w 0x132427484870596 0x2843ca80408143 0x25cc0e381c90776 0x1cf4133888910ee)) (q (w 0x24d2050c4c909d2 0xdc4041802704de 0x140401b86d9097e 0xeec3ca80410046) (w 0x9ec05a85190772 0x864243848f0142 0xb2c264873d09d2 0x8e444887701ee))))) (q (q (q (q (w 0x8c13a811903b9 0x1404020402382a6 0x2861048484804f 0x6ac3b6816902e1) (w 0x46626984eb059e 0x196061830900c9 0x10209ac09b050d 0x5c632281538576)) (q (w 0x2e605c80b30bd1 0x62e06480c10b95 0x96c06080c90665 0x4340b541ab842e) (w 0x16540e4c06104c2 0x18fc10b81b70116 0x774176804083bb 0x7763b6809f07ca))) (q (q (w 0x22c24382550b29 0x85c35c81b70e8e 0xca4169863f0476 0x1db404f81dd02f6) (w 0x7242e5417b8082 0x191410b818b0116 0x5ec01186ed07ca 0x104176876d013e)) (q (w 0x1b940df800e82f7 0x98415e816a801f 0x62c14b85cb0393 0x3c32282170356) (w 0x5ec3b6809f07ca 0x1652007c6ed0046 0x85c0db808b0392 0x15042c0402387ca)))) (q (q (q (w 0xa7c1e083d9023e 0x2dc28683430352 0x1bbc37287210dae 0x18fc26c82650a72) (w 0x1ae437689730046 0x1db404f817b001e 0x183a011c423001f 0x46435c408b844a)) (q (w 0x3c166823d047e 0x1043fd808a8233 0x8c31f86b70232 0x22e3b6809f07ca) (w 0x18fc15d82370c4d 0x22c1d286a10046 0x1040de81168047 0x1ae4007852f0046))) (q (q (w 0x5a420840238dda 0x1bcc33082cd059e 0x3c01188c3016e 0x8e2028040801f) (w 0x10a045c16b013d 0x97405e404380b2 0x2f626984f480b3 0x452076c3b701d9)) (q (w 0x8fc01f4115851e 0x45e19681b2807f 0x14fa08cc3c10c09 0xe9c1cf411f8862) (w 0x5ae281804082d3 0x1020bdc4fd0081 0x12b40204037806e 0x6ae25980408317))))))) (q (q (q (q (q (q (w 0x1020d9c2b10081 0x103402041b78556 0x7261608040837b 0x1020eec2b30081) (w 0xafc0204217856a 0x8f615e8040844b 0x10211fc5050081 0x13fc02042558816)) (q (w 0x96e278842c8083 0x27a130c4f10829 0x48c04f4127824e 0x4a6094809e8247) (w 0x27a133c3e9013d 0x30404f406380c6 0x63e0c7809e8183 0x27a0c6c18d013d))) (q (q (w 0x32404f41938326 0x186030809e8193 0x27a02dc05b013d 0x60404f41838306) (w 0x9ee1ef809e8303 0x27a14ac3e7013d 0x4f404f4195832a 0x5060a0809e827b)) (q (w 0x27a09dc13b013d 0x6542ea409f827e 0xa5e2328650827f 0x24c21481ab02a9) (w 0x7ac01b40938082 0x7ac32841558942 0xe9425080370c96 0x8c04980410762)))) (q (q (q (w 0x192a049c65507ba 0x18dc1d883a5052e 0x62c01b866d0862 0x24c32a80410942) (w 0x6ae0a582468127 0x10aa0f5c24b10a5 0x14ca125c19504f6 0x13a41eb83570cfa)) (q (w 0xa5e444884109d6 0x14cc43381bf0071 0x13144568889110e 0xe62338841052e) (w 0x1e40ca8379012d 0x168c0248061021a 0x49c094809d0026 0xb1c01140498246))) (q (q (w 0x27613d83c9043a 0x18c14a813f013d 0xa8c119809d0486 0x4a409e40498092) (w 0x43610385a2813b 0x81c00981290545 0x314135838c8247 0x81e02d8142827f)) (q (w 0x8761f580cd095d 0xe7a04fc05b013d 0x1c4a119c3a504e2 0x24443a427b806e) (w 0xed4027825303ea 0x1ba432c41f583b6 0xa3c418871f020e 0x258a083c81903b6))))) (q (q (q (q (w 0x63c17041db8592 0xd12129c25d0522 0x124c1e9805305d2 0x5409687de80a7) (w 0x20e041866c825b 0xa5618481e303ed 0x10421081630d0d 0x141c38042978612)) (q (w 0x1e214dc46f06ee 0x20214ec21703ba 0xe0c06c408184e2 0x164c2a4851503ae) (w 0x69c11684a7038a 0x1de417d84650e9a 0x4421880810d4e 0x9c2438681052e))) (q (q (w 0xba4014835e81b3 0x1bdc06c402985f6 0xd4411084730902 0x36427786b881b3) (w 0xa5a06cc4870796 0x135c2208029006e 0x13b426284c709aa 0x1ee4040859f08ce)) (q (w 0x5440068017002a 0x3640a582511196 0x9c1a884870796 0x9c4020400d87ba) (w 0x5e237800c802b 0x95404883b10015 0x13041bb802703d6 0x5c0068377004e)))) (q (q (q (w 0x9c1d8879c8017 0x12dc25a800d06ee 0xc5c005c3dd0016 0x121c4428680801b) (w 0xf7400686b904a2 0x1fd4240829a802f 0x5c1a883dd001a 0x11ac441862c8053)) (q (w 0x244230876a8123 0x1fd4027832305ce 0x11bc1d8837706a2 0x121c1ee82510d72) (w 0x4da00bc017001a 0x196c13580170eda 0x5e005800d0052 0x50a014c1270279))) (q (q (w 0x51c3134091869e 0x246048813e81b3 0x1bcc3a0808503d9 0x137c16782cd028a) (w 0x220c2a8415184ca 0x18b413180db0f0a 0xb3411d80850b56 0x1b4353804f059e)) (q (w 0x3c2ec84670d02 0x71623082cb0432 0x1cec02585ab0431 0x8ec165828f03c6) (w 0xfec2a8404b859a 0xcf201fc03f1152 0x7640dc81c303ea 0x21ac01f868101de)))))) (q (q (q (q (q (w 0x214070804b0862 0x191416782cd02ca 0x18b4147800901ca 0x3c2ec81c5028e) (w 0x1294071403f8d72 0x12e218877908ca 0x14ac36181790da9 0x53413981bf01be)) (q (w 0xa9432282650456 0x1c2ec89730096 0x22b401f865b04fa 0x14b2025c6b90862) (w 0xcc224889d05d2 0x74c141803d019a 0x10c4456830b0022 0x50a019c38f04c6))) (q (q (w 0x9ac1d281971206 0x2163bd86a6807b 0x25cc43085170066 0x9cc0df8431115a) (w 0x1b0a019c6b904c6 0x57a06fc07f0226 0x3861d48199030e 0xcc2ec80df0d4e)) (q (w 0x9cc05782030c8a 0x18b413186e30de6 0x1ae401f865b0096 0x1fc08980e68067) (w 0x191414480e10d4e 0x1bcc13980af0406 0xa4431682630dc6 0x1ae401f865b000e)))) (q (q (q (w 0x9cc3bb89688097 0xa94322826504ea 0x196c35382370c5a 0x12c2ec86b9007e) (w 0x8ac0a6852a81bf 0xc4c26d853c81c3 0x112411680fb09ea 0x23429587190506)) (q (w 0x38432282a50c5a 0x2bc05a803d0d82 0xc0401f865b04ea 0x25cc0df851d0ac2) (w 0x71c185804b0bb2 0xcc06f838f0d72 0x1914152862c8067 0x9ca025c26504c6))) (q (q (w 0xfc32d804b0066 0xa440da86c28067 0x1912046c6810cb6 0x64c06fc5bd12d2) (w 0x1fc17e40e185c2 0x784316843108a2 0x74434086750242 0xabc38c862c81cf)) (q (w 0x11bc0fb81d101ce 0x87c0dc868104c2 0x16c06f40e78386 0x39c13581970286) (w 0x9d4057821f01c2 0x49c2e540df8386 0x50c09e812300c2 0x16f2070c26b032e))))) (q (q (q (q (w 0x4a434740fb80b6 0x8241b28141071a 0x1a9c1d380fb0426 0x80c32280e100fe) (w 0x158406f828d0c5a 0x2342ec80b506c2 0x6e43408275015e 0x196c0e1821f037e)) (q (w 0xcc077865b0096 0x19a2019c6b9007e 0x3c328408d81a6 0x1ae4107862681a7) (w 0x14e1b4805281bf 0xd74247894102b9 0x3861fd83f70fa2 0x69443b826f0c61))) (q (q (w 0x185a0a0c6550cb6 0x2840a8814708d6 0x1d1c24384470e46 0x28423580d88143) (w 0x40a050c141007e 0x98c3a580d501b6 0xf0424b40db801e 0x13641008343053e)) (q (w 0x121439082650dae 0x11cc137814b0c7e 0x54c3134103888e 0x50613282630c7e) (w 0x9c00a80db0d41 0x45206dc03701aa 0x36c313814d8392 0x9d405780d50766)))) (q (q (q (w 0x36e00785d30282 0x50646581e500f1 0x1040d181c904aa 0x1e2081c0270206) (w 0x200c081415180b6 0x89411e81408207 0x9c31f826f0346 0x40c3138803035a)) (q (w 0x1c6411382cc8207 0x57e0cf87b28283 0x18820b2c19300f1 0xa72068c0d10326) (w 0x5e601b84c106fa 0x1ada0c3c0d70509 0x16520d1c6550a0e 0x18c0a141ad80c2))) (q (q (w 0x3425f406384ce 0x93436d400d8856 0x75e0c985bc838b 0x49c06480130b29) (w 0x16c04f81430252 0x65c13580138b7a 0x1bf404f41e18caa 0x1ae426c8265053a)) (q (w 0xecc062809083db 0x684350409184d6 0xfc404885d3046e 0x18fc13581ed0d6e) (w 0x68632a819703c2 0x19540d0869b0c4d 0x50c09381ac8343 0x18fa093c123027a))))))))) (q (q (q (q (q (q (q (q (w 0x9ac0628127041e 0x68400785d30312 0x1d8409d41ad8d72 0x72403c805b011e) (w 0x23c40b181890046 0xfac21781ad0c4e 0xecc093863f0852 0x174c0c4826b018a)) (q (w 0x68c047c1a1001e 0x9ac062812682c7 0x58c00785d30312 0x3943fd808e824f) (w 0x23e0b181270c7e 0x1952072c23d00f1 0x21c32a4127836e 0x6a400241638d72))) (q (q (w 0x2bc37e813c800b 0x99427582750796 0x1ae4093863f09b2 0x6860c9829c824f) (w 0x86a093c655024e 0x232c02d8209130e 0xb541e5823904ce 0x1ae412f80130b7a)) (q (w 0xa7a009c1270caa 0x1d1c09e811d000a 0x2bc05880b70456 0x9cc3d382750796) (w 0x18fc13281630ba6 0x1ae409384d30026 0x342002c65503ae 0x9d41018627051a)))) (q (q (q (w 0x1431f826504e6 0x86a002c1270caa 0x4e104814b01f6 0x27205bc0a31196) (w 0x195403180b70472 0x3240918594813b 0x23c130809d0182 0x195416d8005024e)) (q (w 0x1884313409d800a 0x4f402d811d035e 0x18fc3bf83cb0286 0x1ae432a8127013a) (w 0x27431f82650ee6 0x484474844e816f 0x38c0b78679052a 0x80c05886d70c4e))) (q (q (w 0x210c0dc83d1003e 0x98413984eb04ea 0x60c2e980790446 0x63c16e82df0326) (w 0x27431f8265016e 0x134c32a808f000a 0x364002c6b9024e 0x604072401f82a6)) (q (w 0xa3c06f409d831a 0x18fc002800f0ba6 0x1c6c35040b7803e 0x19ec23b849681b3) (w 0x30c0ec82950dae 0x13ac42181b907a2 0x3c2e980c50dca 0x1adc05b86b909b2))))) (q (q (q (q (w 0x23c00f863f01be 0x2dc06f80d9000a 0x1400785d3018a 0x37a05bc01f0c7e) (w 0x1e400f863f0392 0x174c05b818d0302 0x95a00fc005001e 0x134c12784eb1086)) (q (w 0x7c0a386270012 0x3c2e9808f0d72 0x1ac14e4005800a 0x3140c78291003f) (w 0x4ec02280aa80d7 0x10a41a782f704e2 0x1adc3fd83f104fe 0x6241d9826b027e))) (q (q (w 0x35435c4045818a 0x140358655008a 0x8fc0bc40458c4e 0x1a82035c25d0612) (w 0x1ac008877b0102 0x65c13586b707e2 0x3c32a8263047e 0x1142e981850ba6)) (q (w 0x11631386b9000a 0x1ae404381470ca9 0x201428c406b8c4e 0x1e9c3a38343091a) (w 0x11602286b9000a 0x1403581850ba5 0x11602286b90c4e 0x1ae06283b30299)))) (q (q (q (w 0x6cc32a800f0ba6 0x1d5432a408f808a 0x7040dd81188157 0x1bbc37287bd120a) (w 0x83413284d9028a 0x19ec17d81530c7e 0x1adc06d80ab03b2 0x2414780c5109e)) (q (w 0x1432a800f0ba6 0x6cc04780450d72 0x16dc2e9408f808a 0x168406e88a88157) (w 0x764182867b0d6e 0x2414780c5071e 0x195400785d30312 0x23c022827d000a))) (q (q (w 0x1b5435b40b78d72 0x1ae205bc045016e 0x2dc04780050396 0x195400380aa81ab) (w 0x1ae404780b701aa 0x40a002c045000a 0x8ca022c6b9006e 0x954076408f81d6)) (q (w 0xecc0cc829c8157 0x1405780b50ba6 0x189c0a386e30caa 0x54c0ce8436816b) (w 0x210402288e905f6 0x174c004867b0d6e 0x2d435c8005001e 0x1bbc09c87bc808b)))))) (q (q (q (q (q (w 0x1140a9863f041a 0x11605a86b9000a 0x11405bc1b30ca9 0x116c2ca4045816a) (w 0x1acc01a82f3006e 0xe3c43f86b70036 0x24147804f076e 0x11405a800f0ba6)) (q (w 0x2f201ac0b5016e 0x1ac419840458cf2 0x1d1c022884f06ae 0x1e9c43383d7079e) (w 0xd601a86b9000a 0x1160b581db0539 0x195401a86eb0009 0x20cc04385d2816b))) (q (q (w 0x2d401a86b9000a 0xd61128078800b 0x89411e81510285 0x2d611e8034810f) (w 0x62401383f10121 0x1d405540b784d6 0x2ae0c5801480eb 0x2c12880230849)) (q (w 0x24b206ac2470017 0x54c10840d987ae 0x37623f84a681b7 0x2184420888906ad) (w 0x1b8c06c87810166 0x17a405c882081bf 0x6fc0e388411112 0x9b205cc0d90a66)))) (q (q (q (w 0x78c13d40d9806e 0x39605b801881c7 0x18402182050069 0x2642d180c9006b) (w 0xb9c17484d70bd2 0x8d40dc81bf038e 0x48c0b0883509ce 0x18c2021c6d70c62)) (q (w 0x9c404940eb8b0e 0x54c0754093804e 0x24c32882370c32 0x1407285c90cb2) (w 0x24e32d80050172 0x7aa048c1890121 0x2c2a7407580ea 0x2e06183b706ee))) (q (q (w 0x1d2076c0370215 0x84071407586ee 0x6540a140e3860a 0x1406f80e481f7) (w 0x1e41be80d481bf 0x356013823d044a 0x119425380dd09c1 0x74413d843103aa)) (q (w 0x166406a86450ee2 0x71c13a80b30a3a 0xc140aa8781037e 0x1a0400c82630d4e) (w 0x54008803681ab 0x9c00580d50102 0x1406f80e50032 0x220c00240158766))))) (q (q (q (q (w 0x1444180148103 0x6405c80b6802b 0x2cc12440d5800a 0xa5437783ab08ca) (w 0x36c0dc81bf038e 0xc140a981910c92 0x30c013800b0d02 0x24047806b0032)) (q (w 0x1406a862d051e 0x23c071400b802a 0x119c01b80750c3a 0x9c0e188870d26) (w 0x1ddc32440278032 0x2dc013862d02a6 0x1400a800b0032 0x560a380928017))) (q (q (w 0xd6405a805b01f5 0x2e42c3826b0b8e 0x1ae0f18070804f 0x1cac00c845f006e) (w 0x542e28027110e 0x3c002800b0bb2 0x8c46a400b8126 0xdf40f281ab001a)) (q (w 0x28c11f8217053a 0x67c2e280191106 0xa440d9817b053a 0x27c0548142802b) (w 0x9e135802380b6 0xb2c01388830711 0x6cc14e819f036e 0x1e22013c0050016)))) (q (q (q (w 0x1400a8027126a 0x57c00581b3036e 0x56005829d047e 0x45c0e683dd0265) (w 0x130c0af801703e2 0x34215818b002e 0x6dc11f801906fa 0x67c10b85bb03ba)) (q (w 0x3600a800b053a 0x641be86f50855 0x67c00a800d0922 0x14005823f053a) (w 0x22412587f4801b 0x1a9c0f982710156 0x641be877b012e 0xa442ec823f00b6))) (q (q (w 0xb5c14e800d04c6 0x191200ac00b05aa 0x1f400a40278eee 0x176400281b7004e) (w 0x18b4006800b0522 0x57c14e400d801a 0x6cc006800b047e 0x274043400b8016)) (q (w 0x18c200ac0c5001b 0x121203ac65b03f6 0x19b4121814b0316 0x6400a82670472) (w 0xbe0d8802e810f 0x11bc0da887f0222 0x1d2044c3b5009e 0x196c05c85c9010e))))))) (q (q (q (q (q (q (w 0x107c243880e810f 0xa0404a8078811f 0xdc25e8225047a 0x79c02840798612) (w 0x59c0e6805b00c2 0x1e434e80b480a3 0x1864149826306e6 0x10c243815301ee)) (q (w 0x21140fb40439066 0x3a432840798612 0x4a41e483eb037a 0x144097814b0106) (w 0x20cc3f081b900f2 0x14607b86190616 0x14203cc4e50725 0x10c03c83cb0526))) (q (q (w 0x2d2021c15301ee 0x1c74139404d809a 0x54c30c829304c6 0x10c325846f009a) (w 0x10e07b870b0032 0x1864149884503f9 0x119c325804d02a6 0x196c03a804308be)) (q (w 0x14385808701ee 0x16c05a40438016 0x1462e3804d82ce 0x26c08788ef0729) (w 0xd5c29b81470176 0x1d740e383d11312 0x13a42648275098e 0xb9c08883a91112)))) (q (q (q (w 0x16e4277875b0882 0xb9c01a85ac8107 0x71c2f484410132 0x222445c875b0372) (w 0xd644c4875d037e 0x16e436b85c70246 0x206c0a040358106 0x2417d82948107)) (q (w 0x23740268617051e 0x20c09880c30a4a 0x9cc45681b9087e 0x1c84275873d098a) (w 0x1e445284870032 0x132041c6eb006a 0x5dc06585c70372 0x20c24786eb090e))) (q (q (w 0xd600c80c3006a 0x131426a86670881 0x13a40e383d1079a 0xc2041c75d09de) (w 0x21e30b8635051e 0x9cc0dc8147009a 0x121c06187210e7a 0x914098404d8106)) (q (w 0x2e4041804d09ca 0x142026c019006a 0x6e4098867d09b2 0x13405c848701de) (w 0x6406180350106 0x9ec09281f8806b 0x16a404c812b03a2 0x6fc3718535006e))))) (q (q (q (q (w 0x30c3c081b9038e 0x6e40068086809b 0x13a41e584c904e6 0x31402686d709de) (w 0x5600a8616801b 0xa3c044871b01c5 0x1b9439e83cb002a 0x3421e878104e6)) (q (w 0x119c230845f0186 0x16e2006c019018a 0x6401b80c3011e 0x117c006817507aa) (w 0x4d40fb400d88c2 0x1b8c3c081b910c2 0x30c13e82930262 0x1ac2e240158032))) (q (q (w 0x118401b845f002a 0x1401a800d0032 0x172a006c0430016 0xac0f18065065e) (w 0x241c7828f006e 0x5f40b68550802b 0x119416782cd0452 0x6e4018402b8862)) (q (w 0x1184015868101de 0x18b41478009002a 0x342ec8019028e 0x3c021800b000a) (w 0x1b940b8400d8086 0x70c43b88830c5a 0x1712006c005001a 0x12442dc4015801e)))) (q (q (q (w 0x85c0e2829c8057 0x1ddc0db8644806b 0x10e00680050e56 0x232026c1a105c1) (w 0x112028c8710b76 0x5ac129406584ba 0x1872035c00d0032 0x1142e68681030a)) (q (w 0xdc0d98217049a 0x12c139404588ce 0x70c02288870097 0x10c006800b0032) (w 0x1a02021c06b000a 0x12a022c03700ca 0x2c00281c30056 0x592015c043001a))) (q (q (w 0x14408d40438306 0xa72025c04f060e 0x5ac36140518d3a 0x1ae0db807c80cb) (w 0x1c148801f0c59 0x7e00680c5031e 0x18b4131837300a1 0x87c2ec804d051a)) (q (w 0x16c4011804080a3 0xd2c12881a10462 0x3b406c81b70616 0x8e10f8045006e) (w 0x2bc07c88810285 0x14401186c2806f 0xac00f800b000a 0x3f418a401f801a)))))) (q (q (q (q (q (w 0x16142ae81ef0602 0x35c06788610a22 0x1b7c07f8545037e 0x32011c26306e6) (w 0xd200fc01f00ca 0x1942ec80190522 0x7c006806b001a 0xd610f804c803f)) (q (w 0xd601a816b0031 0x171a020c2910019 0x1402081fb036e 0xd4005801f001a) (w 0x12020c02b001a 0x7c02080458172 0xd9c01b80228083 0x74c31a80ed08ce))) (q (q (w 0x16c2a2837300ae 0xa7430b893500f6 0x28c0b581b70366 0x3400c81fb05ae) (w 0x7c02080050056 0xac00680350016 0x104419800a801b 0x196a005c01f001a)) (q (w 0x1fa2006c00b007e 0x78c14786f10e76 0xc2404086190416 0x9a00fc00b007e) (w 0x2040068389054a 0x8e005803f000a 0x2c01187230009 0x9e15b80428047)))) (q (q (q (w 0x7e0028461003d 0x7fc26480f506ad 0x3bc02982730662 0x70c32c801f0057) (w 0x2c01f8023000a 0x73c01681b4803f 0xed412e82910096 0x11842338681009e)) (q (w 0x70c015800508be 0x8c00f800b000a 0x742ec401f8032 0x2c011801f003b) (w 0x7c2f5800a803f 0x44c00c401f8046 0x7c005803f0cb6 0x7e002800b0e46))) (q (q (w 0x8c2ec80670009 0x140058723003e 0x23c410e84a8803f 0x2c0f480048047) (w 0x109420187348057 0xec402c801704a2 0x18b400f850706ee 0x1bc03e40178daa)) (q (w 0xb6131800506e6 0x4401680a70079 0x18b41318085074a 0x4143fa402d8bb2) (w 0xf8c1b88156806b 0x94412040378a0e 0xe9401b8105006a 0xb40428309003e))))) (q (q (q (q (w 0x1b543168263002e 0xfc32d81130bb2 0x18ea00bc0190016 0x10ac1d2837d0b7a) (w 0x1e5411b83eb0852 0x2524135819702b6 0xb60058507003e 0x1b5400280b90711)) (q (w 0x16f2016c2cb005a 0x171c1ac8035840e 0x2e40d2826b032e 0xb4005801f000a) (w 0x6408980170032 0x3c03e80ea805b 0xde0058137000a 0x2e401ec2b70115))) (q (q (w 0xe6a01fc005006e 0x2c00883a5100e 0x15433084828023 0x1e541fb80e106ae) (w 0x128c0bf8563091e 0x119445682fb094a 0x34c007864b0172 0x1421884610022)) (q (w 0x106005813709a6 0x942d180c10051 0xdc05c822f04d6 0x141d2800f007e) (w 0xc2400581370186 0x1040a781e3003e 0x9601680170032 0x192c32889750c31)))) (q (q (q (w 0x61c0e880688053 0x4dc184861904c6 0x5cc00a40378016 0x2c09b80d3006e) (w 0x186201bc309060a 0xe9400584d30fca 0x3341438070807f 0xfac05e839f0942)) (q (w 0x134c01f801509ee 0x4418483a50016 0x4dc00780288023 0x9400880370016) (w 0x4601680170032 0x13dc1f5803d084d 0x694318800b09a6 0xddc00580b904d6))) (q (q (w 0x4dc00780050762 0x5c01680110016 0xcfc33340258032 0x139c220811f0776) (w 0x128425184bd090e 0x10c426984f7017a 0xa6005800508c2 0xc2c00f80c30636)) (q (w 0x12201bc46f06ee 0x1b24318801f008a 0x5201ec6510c32 0xa409b80d300be) (w 0x11bc0128037007a 0x4dc008830b06ee 0xb400f80190186 0x4fa008c0170016)))))))) (q (q (q (q (q (q (w 0x3843a182e70072 0xbec454844d0946 0x1423383b309a6 0x114c03940158016) (w 0x88c0ef80150612 0xecc3258107022a 0x241c783050322 0x8b40a44015800a)) (q (w 0x22a405c877908ca 0x3dc00580050042 0x64400a85a10012 0x6400b8005060a) (w 0x44004838f005a 0x21fc01786b28013 0x24237804f0062 0x7c00c80c3051e))) (q (q (w 0x242004c0110766 0x4400b80050172 0x6e43b281f8802b 0x5e21884610e0a) (w 0x2841bf812d058d 0x5c13c82e3017e 0xbe417382f105e6 0x11bc027801b0d66)) (q (w 0x441d98009002a 0x2c00280c3005a 0x172a004c019003e 0x1882008c0c10192) (w 0x8e446a401580b6 0x4a446a401784ce 0x5e00b8063027a 0xea43e6401b83ae)))) (q (q (q (w 0xac13186a70522 0x63c062805d00fe 0x4a010c00b0012 0xd6400d8013843e) (w 0x17640d285d70b8e 0x2c002801f0042 0x5a010c0070037 0x171c1ac8013004e)) (q (w 0xa340688261034a 0x7c00480210bb2 0x4e00d800b000a 0x158c11a848f0159) (w 0x14005800909a6 0x6e3a3800a802f 0x86165802b0711 0x8bc00881d70069))) (q (q (w 0x9623a83568023 0x7c00883ef06c9 0x14c40cd80248023 0x10d40d382f90886) (w 0x1a0438483a308ce 0x85406680cf07d6 0x12a447880230892 0x191426f89650ee2)) (q (w 0xdcc03f86a70022 0x18b4005800904c6 0x4600980050042 0x2c00884610065) (w 0x2a008c0050042 0x81a010c0090892 0xa6431082db015e 0x7c14680d104c2))))) (q (q (q (q (w 0x562011c00b0012 0x8c23582670472 0x440d28019054a 0x960058013000a) (w 0x122403c824506ad 0xf3400584d3000a 0x13a4013c00907a2 0x14005846109a6)) (q (w 0x445681088053 0x96431940018862 0xe8c01d806101e2 0x6e417c810102ce) (w 0x134413b80f3014a 0x198404c80030162 0x13dc1f58001002e 0xd5c31d854d0abe))) (q (q (w 0xa94010872d02ba 0x6405181a5051a 0x8d400f843108c2 0xa4273848f090e) (w 0x2400984d304fa 0x4401280050016 0x5e1a189408003 0xef400b89270af1)) (q (w 0x8c218846112da 0xa9432284df0796 0x1400080110016 0x29418740178026) (w 0x39c4b6844101e6 0xa2c13b843108c2 0x126432f80030162 0x16342a5855f09ee)))) (q (q (q (w 0x9f4287832706ae 0x34413084df043e 0x19141328373051a 0x40108005054a) (w 0x4400580090026 0x1ca43404003803e 0xd92010c46108ce 0x344130802308d6)) (q (w 0x24005801f051a 0x6e400a81668047 0x1424383410e0a 0x48200ac01f043e) (w 0x1a041f5816901e2 0x6e419c82e90832 0xc00a874d0882 0x137c00b872d0d4e))) (q (q (w 0x98401082a50c8a 0x2c00f828d01a2 0x401184310012 0x249c00280130022) (w 0xa9432284df0046 0x2c00980010022 0x3c01586188003 0x1b431140038002)) (q (w 0x128412787810c3a 0x2412d801f04da 0x119c21e800d0016 0x3e0028019090e) (w 0x3c008c0270f4d 0x340058003026e 0x6c00640038002 0xc009c001001f)))))) (q (q (q (q (w 0x1dd440a88988007 0x7c32580770942 0x1224243800b0012 0x2a00ac005091e) (w 0xc23080118022 0x4c000800d000a 0x3405e800a8007 0x96c13684a10002)) (q (w 0x7c00080090016 0x734030810c8027 0x2c413b81b902ce 0x14056809904d2) (w 0x424380090016 0x242c1054017803e 0x544568017026e 0x134c12d827d00ea))) (q (q (w 0x30c24784890016 0x1184218801f0012 0x400682190026 0xe0028003090e) (w 0x4423088030015 0x400680050006 0x72000c001001e 0x400580090bd6)) (q (w 0x2c2f586808007 0xca007c0010012 0x3c23380118bd6 0x2c0008005008e) (w 0x1fc00080c70012 0x42007c00b0012 0x14000800f08c2 0x2c3b480090016)))) (q (w 0x1600180010012 0xe00280070005 0x400485eb0019 0x30016) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h94 h95 h106 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292223 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1023,Z2408,Z4004⟩,⟨(R u7 Z339 7),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u101 Z2729 101),(R Z4112 u126 126)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1791 u3 3) u33 33),Z3298,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z785,(R u57 Z2076 57),Z3749,Z785⟩⟩,⟨⟨(R u1 Z44 1),(R Z1128 u94 94),Z2463,Z4040⟩,⟨(R u1 Z396 1),(R u95 Z1487 95),Z2806,(R Z4141 u114 114)⟩,⟨Z626,Z1869,Z3351,Z626⟩,⟨Z808,(R (R Z2220 u105 105) u123 123),Z3896,Z808⟩⟩,⟨⟨Z178,(R (R Z1205 u20 20) u56 56),(R (R Z2562 u58 58) u178 178),Z4060⟩,⟨(R u106 Z473 106),(R u95 Z1597 95),Z2910,Z4161⟩,⟨(R Z703 u94 94),(R u37 Z1911 37),Z3449,(R Z703 u94 94)⟩,⟨(R u26 Z881 26),(R u37 Z2285 37),Z3939,(R u26 Z881 26)⟩⟩,⟨⟨Z290,Z1228,(R u60 Z2649 60),Z4083⟩,⟨Z520,(R Z1658 u94 94),(R u57 Z3123 57),Z520⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),Z3651,(R u71 Z749 71)⟩,⟨(R u84 Z950 84),(R u106 Z2362 106),Z3964,(R u84 Z950 84)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1058,Z2414,Z4009⟩,⟨(R Z360 u136 136),(R u95 Z1384 95),Z2758,Z4119⟩,⟨Z576,Z1817,(R (R Z3311 u124 124) u126 126),Z576⟩,⟨Z791,(R u122 (R u106 Z2159 106) 122),Z3756,Z791⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1139 7),Z2484,Z4045⟩,⟨(R u65 Z418 65),(R u95 Z1582 95),(R Z2830 u56 56),Z4146⟩,⟨Z635,(R u101 Z1889 101),Z3382,Z635⟩,⟨(R u1 Z817 1),(R u106 Z2253 106),Z3908,(R u1 Z817 1)⟩⟩,⟨⟨(R u84 Z183 84),(R u84 Z1213 84),Z2607,Z4066⟩,⟨(R u106 Z484 106),(R u95 Z1605 95),(R u57 Z2925 57),(R u106 Z484 106)⟩,⟨(R u7 Z714 7),(R u101 Z1933 101),Z3501,(R u7 Z714 7)⟩,⟨(R Z887 u20 20),(R (R Z2325 u105 105) u125 125),Z3945,(R Z887 u20 20)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 (R u26 Z1245 26) 57),Z2679,(R Z4092 u114 114)⟩,⟨Z526,Z1724,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z526⟩,⟨Z764,Z2022,Z3666,Z764⟩,⟨(R u84 Z1000 84),(R u106 Z2373 106),Z3969,(R u84 Z1000 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1083,Z2432,(R Z4013 u56 56)⟩,⟨(R u71 Z368 71),(R u84 Z1437 84),Z2771,Z4123⟩,⟨Z593,(R (R Z1839 u44 44) u164 164),Z3319,Z593⟩,⟨Z797,Z2183,Z3820,Z797⟩⟩,⟨⟨Z87,(R u71 Z1167 71),(R u57 Z2490 57),Z4050⟩,⟨(R u26 Z443 26),(R u95 Z1586 95),Z2839,(R Z4151 u126 126)⟩,⟨(R Z649 u69 69),(R u101 Z1896 101),Z3388,(R Z649 u69 69)⟩,⟨(R u65 Z840 65),(R u106 Z2260 106),Z3920,(R u65 Z840 65)⟩⟩,⟨⟨Z189,(R u84 Z1220 84),(R (R Z2618 u59 59) u179 179),Z4071⟩,⟨Z497,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z497⟩,⟨(R (R Z728 u31 31) u143 143),(R u101 Z1939 101),Z3545,(R (R Z728 u31 31) u143 143)⟩,⟨Z917,Z2343,Z3953,Z917⟩⟩,⟨⟨(R u71 Z327 71),(R u26 Z1296 26),(R (R Z2694 u114 114) u124 124),Z4102⟩,⟨Z538,(R u106 Z1749 106),Z3211,Z538⟩,⟨Z771,Z2051,Z3690,Z771⟩,⟨(R u84 Z1011 84),Z2388,(R Z3974 u114 114),(R u84 Z1011 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1123 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4035⟩,⟨Z387,(R (R (R Z1469 u30 30) u31 31) u157 157),(R Z2777 u56 56),(R Z4129 u126 126)⟩,⟨Z597,Z1846,Z3324,Z597⟩,⟨Z801,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3825,Z801⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u95 (R u71 Z1175 71) 95),(R u57 Z2503 57),Z4055⟩,⟨(R u26 Z457 26),(R u95 Z1591 95),Z2902,(R (R Z4156 u114 114) u126 126)⟩,⟨Z659,(R u37 Z1906 37),Z3424,Z659⟩,⟨Z864,Z2276,Z3930,Z864⟩⟩,⟨⟨Z285,Z1224,(R Z2643 u113 113),(R Z4075 u56 56)⟩,⟨Z509,(R u95 Z1641 95),(R u57 Z3112 57),Z509⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z3632,(R u71 Z742 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2351 u42 42),(R Z3958 u126 126),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u37 Z2710 37),Z4107⟩,⟨Z547,Z1765,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z547⟩,⟨Z776,Z2055,Z3742,Z776⟩,⟨(R u84 Z1019 84),Z2395,Z3979,(R u84 Z1019 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1046 u5 5),Z2409,Z4005⟩,⟨(R u7 Z341 7),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u101 Z2736 101),Z4113⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1799,Z3299,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z787,(R u57 Z2080 57),Z3752,Z787⟩⟩,⟨⟨(R u1 Z45 1),Z1129,Z2466,Z4042⟩,⟨(R u1 Z401 1),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2817,Z4142⟩,⟨Z628,Z1870,Z3352,Z628⟩,⟨Z809,(R (R Z2222 u105 105) u123 123),Z3898,Z809⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1209 84),(R (R Z2563 u58 58) u178 178),(R Z4061 u56 56)⟩,⟨Z477,(R u95 Z1598 95),Z2911,(R (R Z4163 u56 56) u126 126)⟩,⟨(R Z704 u94 94),(R u37 Z1913 37),Z3469,(R Z704 u94 94)⟩,⟨(R u26 Z882 26),(R u37 Z2287 37),Z3941,(R u26 Z882 26)⟩⟩,⟨⟨Z293,(R u57 (R u26 Z1239 26) 57),Z2650,Z4084⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),(R u57 Z3124 57),Z522⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 (R u71 Z1999 71) 101),Z3661,(R u95 (R u71 Z751 71) 95)⟩,⟨(R u84 Z952 84),(R u106 Z2366 106),Z3965,(R u84 Z952 84)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1075 u69 69),Z2418,Z4010⟩,⟨(R u71 Z362 71),(R (R Z1391 u89 89) u123 123),Z2760,(R Z4120 u114 114)⟩,⟨Z579,Z1818,(R (R Z3313 u124 124) u126 126),Z579⟩,⟨Z794,(R u106 Z2161 106),Z3757,Z794⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1145 7),Z2485,(R Z4046 u56 56)⟩,⟨(R u65 Z424 65),(R u95 Z1583 95),Z2833,(R Z4147 u114 114)⟩,⟨Z637,(R u101 Z1891 101),Z3384,Z637⟩,⟨(R u1 Z821 1),Z2254,Z3910,(R u1 Z821 1)⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1215 84),Z2613,Z4067⟩,⟨(R Z487 u90 90),Z1606,(R u57 Z2926 57),(R Z487 u90 90)⟩,⟨(R u7 Z716 7),(R u101 Z1934 101),Z3505,(R u7 Z716 7)⟩,⟨(R u84 Z891 84),Z2329,Z3947,(R u84 Z891 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),(R u84 Z2680 84),Z4094⟩,⟨Z529,Z1728,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z529⟩,⟨Z765,Z2026,Z3668,Z765⟩,⟨(R u84 Z1004 84),Z2382,Z3970,(R u84 Z1004 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1089,Z2434,(R Z4015 u126 126)⟩,⟨(R u71 Z369 71),(R (R Z1443 u90 90) u124 124),Z2772,(R Z4124 u56 56)⟩,⟨Z594,(R (R Z1842 u44 44) u164 164),Z3321,Z594⟩,⟨Z798,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3821,Z798⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u95 (R u71 Z1169 71) 95),(R u57 Z2493 57),Z4052⟩,⟨(R u26 Z446 26),(R u95 Z1588 95),Z2841,Z4152⟩,⟨(R Z651 u69 69),(R u101 Z1898 101),Z3390,(R Z651 u69 69)⟩,⟨(R u65 Z843 65),(R u106 Z2262 106),Z3924,(R u65 Z843 65)⟩⟩,⟨⟨Z267,(R u84 Z1221 84),Z2626,Z4072⟩,⟨Z499,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3106 57),Z499⟩,⟨(R u71 Z736 71),(R u101 Z1940 101),Z3547,(R u71 Z736 71)⟩,⟨Z932,Z2344,(R Z3954 u114 114),Z932⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2700,Z4103⟩,⟨Z540,(R u106 Z1753 106),(R (R (R Z3232 u59 59) u64 64) u191 191),Z540⟩,⟨Z772,Z2052,Z3701,Z772⟩,⟨(R u84 Z1016 84),Z2389,Z3975,(R u84 Z1016 84)⟩⟩⟩,⟨⟨⟨Z35,(R Z1124 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4037⟩,⟨(R u1 Z389 1),(R (R (R Z1470 u30 30) u31 31) u157 157),Z2783,Z4130⟩,⟨Z598,Z1865,Z3325,Z598⟩,⟨Z802,(R (R Z2217 u105 105) u123 123),Z3854,Z802⟩⟩,⟨⟨Z141,Z1182,Z2548,Z4057⟩,⟨(R Z462 u42 42),(R u95 Z1592 95),Z2907,(R Z4157 u114 114)⟩,⟨Z700,(R u37 Z1907 37),Z3425,Z700⟩,⟨(R u26 Z869 26),(R u37 Z2278 37),(R Z3932 u56 56),(R u26 Z869 26)⟩⟩,⟨⟨Z287,(R u84 Z1225 84),(R (R Z2644 u113 113) u123 123),(R Z4077 u126 126)⟩,⟨Z512,(R u95 Z1642 95),(R u57 Z3116 57),Z512⟩,⟨(R u95 (R u71 Z745 71) 95),(R u37 (R u7 Z1973 7) 37),Z3635,(R u95 (R u71 Z745 71) 95)⟩,⟨(R u84 Z945 84),(R Z2354 u42 42),Z3959,(R u84 Z945 84)⟩⟩,⟨⟨Z334,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2712 37),(R Z4108 u114 114)⟩,⟨Z548,Z1773,(R u95 Z3247 95),Z548⟩,⟨Z777,Z2056,Z3743,Z777⟩,⟨(R u84 Z1020 84),Z2401,Z4000,(R u84 Z1020 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1051,Z2411,Z4006⟩,⟨(R u7 Z342 7),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2748 u113 113) u125 125),Z4116⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1813,Z3300,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z788,(R (R Z2086 u33 33) u42 42),Z3753,Z788⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1132 7),Z2482,Z4043⟩,⟨(R u1 Z402 1),(R u95 Z1580 95),Z2824,(R Z4143 u56 56)⟩,⟨Z629,(R u37 Z1885 37),Z3353,Z629⟩,⟨Z811,(R u106 Z2250 106),Z3902,Z811⟩⟩,⟨⟨(R u84 Z181 84),Z1210,(R (R Z2565 u58 58) u178 178),(R Z4063 u126 126)⟩,⟨(R u106 Z479 106),(R u95 Z1603 95),(R u57 Z2923 57),(R Z4164 u56 56)⟩,⟨(R u7 Z707 7),(R Z1931 u166 166),Z3488,(R u7 Z707 7)⟩,⟨Z883,(R u37 Z2290 37),Z3943,Z883⟩⟩,⟨⟨(R Z298 u69 69),(R u57 (R u26 Z1242 26) 57),(R u60 Z2655 60),Z4088⟩,⟨Z523,(R u101 (R u65 Z1698 65) 101),Z3166,Z523⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),Z3663,Z758⟩,⟨Z958,(R u106 Z2368 106),Z3967,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1076,Z2420,(R Z4011 u114 114)⟩,⟨(R u71 Z365 71),(R u84 Z1425 84),Z2762,(R Z4121 u114 114)⟩,⟨Z581,Z1819,Z3317,Z581⟩,⟨Z795,(R u106 (R Z2165 u105 105) 106),Z3810,Z795⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1148 7),Z2486,(R Z4048 u126 126)⟩,⟨(R (R Z436 u89 89) u105 105),(R u95 Z1584 95),Z2834,Z4148⟩,⟨Z638,(R u101 Z1892 101),Z3385,Z638⟩,⟨(R u1 Z823 1),Z2256,Z3916,(R u1 Z823 1)⟩⟩,⟨⟨(R u84 Z186 84),Z1217,(R (R Z2615 u59 59) u179 179),Z4068⟩,⟨Z493,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u57 Z2927 57),Z493⟩,⟨(R u7 Z720 7),(R u101 Z1937 101),Z3506,(R u7 Z720 7)⟩,⟨(R u84 Z902 84),Z2332,Z3948,(R u84 Z902 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1250 57),(R u84 Z2683 84),(R Z4096 u56 56)⟩,⟨Z531,(R (R Z1734 u33 33) u42 42),(R (R (R Z3183 u30 30) u58 58) u190 190),Z531⟩,⟨Z768,Z2029,Z3670,Z768⟩,⟨(R u84 Z1006 84),Z2383,Z3972,(R u84 Z1006 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1100 u30 30) u150 150),Z2435,Z4016⟩,⟨(R u71 Z370 71),Z1447,Z2773,(R Z4125 u56 56)⟩,⟨Z595,(R (R Z1843 u44 44) u164 164),Z3322,Z595⟩,⟨Z799,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3823,Z799⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1171 71),(R u57 Z2497 57),Z4053⟩,⟨(R u26 Z452 26),(R u95 Z1589 95),Z2886,(R Z4153 u114 114)⟩,⟨Z652,(R u101 Z1901 101),Z3412,Z652⟩,⟨(R u65 Z849 65),(R u106 Z2264 106),Z3926,(R u65 Z849 65)⟩⟩,⟨⟨(R Z269 u5 5),Z1222,(R (R Z2641 u113 113) u123 123),(R Z4073 u114 114)⟩,⟨Z500,(R u95 Z1637 95),(R u57 Z3110 57),Z500⟩,⟨(R u95 (R u71 Z739 71) 95),Z1958,Z3551,(R u95 (R u71 Z739 71) 95)⟩,⟨Z935,Z2345,Z3955,Z935⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2703 37),Z4104⟩,⟨Z545,(R u106 Z1756 106),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z545⟩,⟨Z774,Z2053,Z3703,Z774⟩,⟨(R u84 Z1017 84),Z2392,(R Z3976 u56 56),(R u84 Z1017 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1125,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4038⟩,⟨(R u1 Z392 1),(R (R (R Z1471 u30 30) u31 31) u157 157),Z2795,Z4131⟩,⟨Z599,Z1867,Z3327,Z599⟩,⟨Z803,(R Z2218 u105 105),Z3866,Z803⟩⟩,⟨⟨Z159,Z1184,Z2554,Z4058⟩,⟨Z467,(R u95 Z1594 95),Z2908,(R Z4158 u56 56)⟩,⟨(R Z701 u94 94),(R u37 Z1908 37),Z3430,(R Z701 u94 94)⟩,⟨Z871,(R u37 Z2281 37),(R Z3936 u126 126),Z871⟩⟩,⟨⟨Z288,(R u84 Z1226 84),(R (R Z2646 u113 113) u123 123),Z4078⟩,⟨(R Z514 u3 3),Z1651,(R u57 Z3117 57),(R Z514 u3 3)⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),Z3644,(R u71 Z746 71)⟩,⟨(R u84 Z947 84),(R u106 Z2356 106),Z3961,(R u84 Z947 84)⟩⟩,⟨⟨(R u7 Z336 7),Z1341,(R u37 Z2714 37),Z4109⟩,⟨Z551,(R (R Z1787 u3 3) u33 33),(R u95 Z3257 95),Z551⟩,⟨Z778,Z2057,Z3745,Z778⟩,⟨(R u84 Z1021 84),Z2404,Z4001,(R u84 Z1021 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1054,Z2412,Z4007⟩,⟨(R u7 Z343 7),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2753,Z4118⟩,⟨Z574,Z1814,Z3310,Z574⟩,⟨Z790,(R u106 Z2154 106),Z3754,Z790⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1135 7),Z2483,(R Z4044 u114 114)⟩,⟨(R u65 Z415 65),(R u95 Z1581 95),(R Z2829 u56 56),(R Z4145 u126 126)⟩,⟨Z631,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3372,Z631⟩,⟨(R u1 Z814 1),(R u106 Z2251 106),Z3906,(R u1 Z814 1)⟩⟩,⟨⟨Z182,Z1212,Z2594,Z4064⟩,⟨(R u106 Z481 106),(R u95 Z1604 95),(R u57 Z2924 57),(R Z4167 u126 126)⟩,⟨(R u7 Z710 7),(R u101 Z1932 101),Z3500,(R u7 Z710 7)⟩,⟨(R u26 Z884 26),(R u101 Z2317 101),Z3944,(R u26 Z884 26)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u57 (R u26 Z1244 26) 57),(R u60 Z2661 60),Z4090⟩,⟨Z525,Z1712,(R (R (R Z3179 u58 58) u64 64) u190 190),Z525⟩,⟨Z761,Z2011,Z3665,Z761⟩,⟨Z969,Z2370,Z3968,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1080,Z2427,Z4012⟩,⟨(R u71 Z367 71),(R u84 Z1428 84),Z2770,Z4122⟩,⟨Z587,Z1822,Z3318,Z587⟩,⟨Z796,Z2170,Z3818,Z796⟩⟩,⟨⟨(R u65 Z71 65),(R u95 (R u71 Z1163 71) 95),Z2487,Z4049⟩,⟨Z440,(R u95 Z1585 95),Z2837,(R Z4149 u56 56)⟩,⟨(R Z647 u69 69),(R u101 Z1895 101),Z3386,(R Z647 u69 69)⟩,⟨(R u1 Z825 1),Z2258,Z3919,(R u1 Z825 1)⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1219 84),(R (R Z2616 u59 59) u179 179),Z4069⟩,⟨Z496,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u57 Z2928 57),Z496⟩,⟨(R u7 Z723 7),(R u101 Z1938 101),Z3524,(R u7 Z723 7)⟩,⟨(R (R Z915 u90 90) u114 114),Z2339,Z3949,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1251 57),(R u84 Z2692 84),(R Z4100 u126 126)⟩,⟨Z535,(R (R Z1737 u33 33) u42 42),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z535⟩,⟨Z770,(R Z2035 u56 56),Z3689,Z770⟩,⟨(R u84 Z1009 84),Z2385,Z3973,(R u84 Z1009 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1121,Z2439,Z4034⟩,⟨Z386,(R (R (R Z1468 u30 30) u31 31) u157 157),(R Z2776 u56 56),(R Z4128 u126 126)⟩,⟨Z596,(R (R Z1844 u44 44) u164 164),Z3323,Z596⟩,⟨Z800,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3824,Z800⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u95 (R u71 Z1172 71) 95),(R u57 Z2499 57),Z4054⟩,⟨(R u26 Z454 26),(R u95 Z1590 95),Z2889,(R (R Z4154 u56 56) u114 114)⟩,⟨Z653,(R u101 (R Z1904 u69 69) 101),Z3415,Z653⟩,⟨(R (R Z859 u89 89) u113 113),Z2267,(R Z3928 u114 114),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z284,Z1223,(R (R Z2642 u113 113) u123 123),Z4074⟩,⟨Z503,(R u95 Z1638 95),(R u57 Z3111 57),Z503⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),Z3613,(R u71 Z740 71)⟩,⟨(R (R Z938 u3 3) u20 20),Z2349,(R Z3956 u56 56),(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u37 Z2706 37),Z4106⟩,⟨Z546,(R Z1761 u114 114),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z546⟩,⟨Z775,Z2054,Z3704,Z775⟩,⟨(R u84 Z1018 84),Z2394,(R Z3978 u126 126),(R u84 Z1018 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1126 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4039⟩,⟨(R u1 Z395 1),(R (R Z1472 u30 30) u157 157),(R (R Z2804 u114 114) u126 126),Z4140⟩,⟨(R Z621 u5 5),Z1868,Z3328,(R Z621 u5 5)⟩,⟨Z804,(R (R Z2219 u105 105) u123 123),Z3868,Z804⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1196,Z2560,(R Z4059 u114 114)⟩,⟨(R u106 Z470 106),(R u95 Z1595 95),Z2909,(R Z4160 u126 126)⟩,⟨(R Z702 u94 94),(R u37 Z1910 37),Z3445,(R Z702 u94 94)⟩,⟨(R u26 Z873 26),(R u37 Z2284 37),Z3938,(R u26 Z873 26)⟩⟩,⟨⟨Z289,(R u84 Z1227 84),Z2647,Z4080⟩,⟨(R Z519 u3 3),Z1652,(R u57 Z3118 57),(R Z519 u3 3)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u101 (R u71 Z1988 71) 101),Z3645,(R u95 (R u71 Z748 71) 95)⟩,⟨(R u84 Z948 84),Z2359,Z3963,(R u84 Z948 84)⟩⟩,⟨⟨(R u7 Z338 7),Z1355,(R u37 Z2716 37),(R Z4110 u56 56)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1788 u3 3) u33 33),(R (R Z3258 u123 123) u125 125),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z780,Z2059,Z3746,Z780⟩,⟨(R u84 Z1022 84),Z2406,Z4002,(R u84 Z1022 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
