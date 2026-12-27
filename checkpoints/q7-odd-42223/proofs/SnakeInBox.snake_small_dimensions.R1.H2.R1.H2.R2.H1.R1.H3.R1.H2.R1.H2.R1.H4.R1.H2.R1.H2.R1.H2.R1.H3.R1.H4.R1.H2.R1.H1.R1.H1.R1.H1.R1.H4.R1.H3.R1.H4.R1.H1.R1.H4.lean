import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s2297552 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (lf 2885984291) (lf 3837319128084159971396) (lf 6778806307)) (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (lf 468396903785332744) (lf 1827023) (lf 7449960547)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 48934106603593) (lf 2007267)) (node (lf 121506840682651) (lf 1499295) (lf 121510733455517) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 1315073083908046852) (lf 8560262142083443769540) (lf 468429893160960036)) (node (node (lf 647215) (lf 125354795368476) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 1728595) (lf 15906676909)) (node (node (lf 118208171548823) (lf 15301640259) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 53332287234073) (lf 974903)) (node (lf 10805829783) (lf 1153027619828400288) (lf 69825498701855) (lf 3260687))) (node (node (node (lf 319495) (lf 1597447) (lf 319495) (lf 319495)) (lf 15369281669) (lf 1794253) (lf 4353927053985891008550)) (node (node (lf 3288604689) (lf 139649252048936) (lf 3288604689) (lf 3288604689)) (lf 130303739125925) (lf 51133264076869) (lf 16040911023)) (node (node (lf 101715631349911) (lf 14362001487) (lf 101715631349911) (lf 101715631349911)) (lf 12416639143) (lf 1008925627905540248) (lf 1007723)) (node (lf 35736342732825) (lf 55531042086981) (lf 9371950412022486253726) (lf 3293473))) (node (node (node (lf 84122371432581) (lf 15435874311) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 14832771277) (lf 57731139051561)) (node (node (lf 5570207763) (lf 13087719478) (lf 5570207763) (lf 5570207763)) (lf 495422350444281894) (lf 4353854988144777773078) (lf 1153052362329948336)) (node (node (lf 87421711769747) (lf 125358687682646) (lf 87421711769747) (lf 87421711769747)) (lf 864792845495894168) (lf 53332555817045) (lf 572024230805094494)) (node (lf 123708011454623) (lf 8412670170696942895236) (lf 123709890961569) (lf 3326269)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 3422904355) (lf 114912455614661) (lf 15369789603)) (node (node (lf 112711552868493) (lf 92369446043676) (lf 112711552868493) (lf 112711552868493)) (lf 101716705222823) (lf 53331750395921) (lf 15906726059)) (node (node (lf 47830836387863) (lf 139650862661696) (lf 47830836387863) (lf 47830836387863)) (lf 12953460911) (lf 6510288983) (lf 2023635)) (node (lf 120957017759898) (lf 17114259631) (lf 121510330736797) (lf 3293443))) (node (node (node (lf 4630683653) (lf 10201653272) (lf 4630683653) (lf 4630683653)) (lf 125905424130211) (lf 8560262142083443769480) (lf 9003074085041039229124)) (node (node (lf 1433745) (lf 100066832859176) (lf 1433745) (lf 1433745)) (lf 96218878664867) (lf 6107619411) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1507492) (lf 119311441764553) (lf 7986798679)) (node (lf 1302683) (lf 680003) (lf 69825364418591) (lf 3195157))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (lf 30239321546787) (lf 1794243) (lf 9076843046387410583718)) (node (node (lf 10805715085) (lf 1597612) (lf 10805715085) (lf 10805715085)) (lf 130303739076749) (lf 396363501956268052) (lf 16040960233)) (node (node (lf 119309428007063) (lf 15301640271) (lf 119309428007063) (lf 119309428007063)) (lf 135802102669463) (lf 6376087635) (lf 17114816747)) (node (lf 35736342700049) (lf 117111747322053) (lf 53332689952801) (lf 3211559))) (node (node (node (lf 110511187370117) (lf 85772107743256) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 13758931085) (lf 128108608659625)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 122610110881991) (lf 974947)) (node (node (lf 14698127515) (lf 126458870415456) (lf 14698127515) (lf 14698127515)) (lf 532509) (lf 51133398294557) (lf 69826908110942)) (node (lf 106113677893777) (lf 98530627489893313900199942) (lf 141302345441489) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 15235063971) (lf 119311039013063) (lf 8634112179769926238370)) (node (node (lf 112711552966797) (lf 10469531676) (lf 112711552966797) (lf 112711552966797)) (lf 101716168319113) (lf 14027432137) (lf 1941613)) (node (node (lf 47832447049751) (lf 1597519) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 5973401625) (lf 1126035163149254866)) (node (lf 1302559) (lf 4362477601) (lf 995415378645057692) (lf 3211529))) (node (node (node (lf 13221568645) (lf 11275395112) (lf 13221568645) (lf 13221568645)) (lf 11611218085) (lf 745549) (lf 9003074083391570215076)) (node (node (lf 1433759) (lf 109962437656616) (lf 1433759) (lf 1433759)) (lf 15772000427) (lf 14295916691) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 116561655005256) (lf 18143619768341) (lf 18143619768341)) (lf 1999012) (lf 119311441666201) (lf 17114783959)) (node (lf 1826975) (lf 1728707) (lf 140202833862875) (lf 3227927))) (node (node (node (lf 40133852209157) (lf 14227767303) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 1679437) (lf 7047274597)) (node (node (lf 11879456905) (lf 14228488276) (lf 11879456905) (lf 11879456905)) (lf 1062944631225090188) (lf 990910679573217476) (lf 16040927409)) (node (node (lf 828750302635278472) (lf 17046683727) (lf 828750302635278472) (lf 828750302635278472)) (lf 12416639145) (lf 14832853203) (lf 2056411)) (node (lf 87045020344130017658339344) (lf 117111478853765) (lf 436899747296051232) (lf 3178801))) (node (node (node (lf 110512261177481) (lf 105563317338136) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 15638241481)) (node (node (lf 46730922074131) (lf 126456051843126) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 9076798002144061571270) (lf 1007699)) (node (node (lf 981871590655615122) (lf 139653412798566) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581215) (lf 53332555767837) (lf 17249067233)) (node (lf 123705863905425) (lf 7896134315035445444742) (lf 8302034753247350751392) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3260783) (lf 1597603) (lf 1597603)) (lf 1017906985415508131) (lf 128106595147913) (lf 55531981545509)) (node (node (lf 385041) (lf 13892812828) (lf 385041) (lf 385041)) (lf 128105521160329) (lf 123709085524113) (lf 15906726117)) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (lf 12953460905) (lf 5973385289) (lf 2023543)) (node (lf 6375596059) (lf 17248559289) (lf 69825498701915) (lf 3195149))) (node (node (node (lf 882795696314450053) (lf 12214919222) (lf 882795696314450053) (lf 882795696314450053)) (lf 15369314469) (lf 876635) (lf 4353927054535982596166)) (node (node (lf 1187857) (lf 117659019165736) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 8043744303020015894674) (lf 16040943847)) (node (node (lf 396334361072549908) (lf 126457259802696) (lf 396334361072549908) (lf 396334361072549908)) (lf 64874877435942) (lf 123709622395033) (lf 16577650871)) (node (lf 35736342749209) (lf 55530505183301) (lf 140202833862815) (lf 3326235))) (node (node (node (lf 40134926016521) (lf 15033171975) (lf 40134926016521) (lf 40134926016521)) (lf 88859811084653856798556166) (lf 6241755205) (lf 7047274537)) (node (node (lf 7674638256168252833928) (lf 15436447846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 1098999269854716100) (lf 17248886961)) (node (node (lf 7969822190145161576584) (lf 125358553464916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526441) (lf 14967070875) (lf 893021)) (node (lf 106113677910173) (lf 125908377182341) (lf 123710025113761) (lf 3195197))) (node (node (node (lf 7379454313395251101828) (lf 10201194520) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727649128487) (lf 778319) (lf 1049465172316979368)) (node (node (lf 46730922074117) (lf 109964048269376) (lf 46730922074117) (lf 46730922074117)) (lf 35737416572945) (lf 9076798002144061472918) (lf 679987)) (node (lf 6241394717) (lf 17114341559) (lf 6241820749) (lf 141304291655872)) (node (lf 8265006124671624773776) (lf 44535120453701) (lf 9445746396616225063072) (lf 3293515))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (lf 2886000675) (lf 3837319124235667931144) (lf 6913024035)) (node (node (lf 95117487743109) (lf 125354526933016) (lf 95117487743109) (lf 95117487743109)) (lf 468400752277372936) (lf 1958095) (lf 4501501009324950700074)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 11879702701) (lf 5973401685) (lf 2007251)) (node (lf 121506572230797) (lf 2089143) (lf 123709890928845) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 10773348921001831055364) (lf 7969930299079227113608) (lf 486445941139210276)) (node (node (lf 9961593105864873607174) (lf 126454307012636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 5839167571) (lf 15906480301)) (node (node (lf 118209782161559) (lf 15302418532) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 6510288921) (lf 8523800679)) (node (lf 1319071) (lf 1597507) (lf 69825364451415) (lf 3293455))) (node (node (node (lf 581639) (lf 1105987) (lf 581639) (lf 581639)) (lf 8412490009117514285188) (lf 1925325) (lf 9076870068535266394310)) (node (node (lf 5436088337) (lf 12215222326) (lf 5436088337) (lf 5436088337)) (lf 130303739125901) (lf 51132995510293) (lf 17114718383)) (node (node (lf 119307817394327) (lf 14362992726) (lf 119307817394327) (lf 119307817394327)) (lf 12416639127) (lf 1008925627771322520) (lf 1007707)) (node (lf 53328528777241) (lf 55531042021381) (lf 1843297) (lf 3178789))) (node (node (node (lf 92918464454789) (lf 15436144742) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 15906513101) (lf 7047028777)) (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 4353827965996922093590) (lf 1153052362061512880)) (node (node (lf 10671595675) (lf 126458199326806) (lf 10671595675) (lf 10671595675)) (lf 1400987) (lf 6510321755) (lf 69827176611950)) (node (lf 88521223381137) (lf 8412670172895966150788) (lf 141302345474257) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (lf 3615787041520735256611) (lf 119310502125765) (lf 15772475619)) (node (node (lf 95118293049477) (lf 11544002588) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 53331750363153) (lf 16040943787)) (node (node (lf 47832447000599) (lf 13422362691) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766697) (lf 53332287348761) (lf 2056419)) (node (lf 990879889489084556) (lf 17114259615) (lf 1008927827197329612) (lf 3326211))) (node (node (node (lf 4630814725) (lf 10469212167) (lf 4630814725) (lf 4630814725)) (lf 11611185315) (lf 8560262142083443753096) (lf 9003074085041039229092)) (node (node (lf 1695889) (lf 105564391079976) (lf 1695889) (lf 1695889)) (lf 11745468587) (lf 5839151123) (lf 69826438324327)) (node (node (lf 7896026205551489900678) (lf 17047249022) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16376070308) (lf 119311441764505) (lf 7986798647)) (node (lf 14966579355) (lf 811075) (lf 105784551419033653416149022) (lf 3227925))) (node (node (node (lf 1630343) (lf 1695751) (lf 1630343) (lf 1630343)) (lf 56627600613411) (lf 1925315) (lf 9076870068535266164902)) (node (node (lf 11879456909) (lf 13423181896) (lf 11879456909) (lf 11879456909)) (lf 792728653582860428) (lf 414377900465750036) (lf 17248936173)) (node (node (lf 101715631349897) (lf 15302516836) (lf 101715631349897) (lf 101715631349897)) (lf 12282290327) (lf 6376087579) (lf 17114816731)) (node (lf 53328528744465) (lf 125907840344261) (lf 436900847076180048) (lf 3227943))) (node (node (node (lf 110512261111941) (lf 92369177608216) (lf 110512261111941) (lf 110512261111941)) (lf 6715398561535624495238) (lf 15906611405) (lf 15638257865)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (lf 1433771) (lf 135804250415255) (lf 974931)) (node (node (lf 10671579283) (lf 139653010145376) (lf 10671579283) (lf 10671579283)) (lf 21206925340) (lf 6241869853) (lf 17249067231)) (node (lf 123705863938193) (lf 98531217785703672605851654) (lf 123709622460577) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3260781) (lf 1335431) (lf 1335431)) (lf 11476983971) (lf 114912455614601) (lf 1876069)) (node (node (lf 918820095555379332) (lf 13087506460) (lf 918820095555379332) (lf 918820095555379332)) (lf 128105521160357) (lf 15101206733) (lf 7315742821)) (node (node (lf 84022336846697872777953286) (lf 1695939) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953460909) (lf 53332287332425) (lf 16443547861)) (node (lf 2214846487) (lf 4362469408) (lf 1008927826794610844) (lf 3227913))) (node (node (node (lf 11074117765) (lf 1409031) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 745551) (lf 9003074085041038983332)) (node (node (lf 1695903) (lf 11274936360) (lf 1695903) (lf 1695903)) (lf 11745452195) (lf 14698602707) (lf 13503584176538450182222)) (node (node (lf 13745439023113) (lf 117661166649416) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 123709622493385) (lf 17114783927)) (node (lf 1318945) (lf 1859779) (lf 123710025195679) (lf 3277079))) (node (node (node (lf 40134925950981) (lf 14228185172) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137507) (lf 5436448837) (lf 57731273498697)) (node (node (lf 11879587985) (lf 14362706006) (lf 11879587985) (lf 11879587985)) (lf 1062946280693858444) (lf 1098999269854716114) (lf 17248919785)) (node (node (lf 972865490711134344) (lf 17047347326) (lf 972865490711134344) (lf 972865490711134344)) (lf 12416639129) (lf 16846135515) (lf 8255283293)) (node (lf 87046200935750735069642768) (lf 125907571875973) (lf 123710025212121) (lf 3211569))) (node (node (node (lf 110512261243017) (lf 10201096216) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 1695823) (lf 15638241449)) (node (node (lf 46731190509587) (lf 139650191573046) (lf 46731190509587) (lf 46731190509587)) (lf 1958063) (lf 8191327264458147414166) (lf 1007667)) (node (lf 1286173) (lf 2089153) (lf 6510321741) (lf 17249067201)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 9445746397716005191840) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 128107668971721) (lf 59930162274341)) (node (node (lf 647185) (lf 116558702215196) (lf 647185) (lf 647185)) (lf 6789194545579406164104) (lf 14027399313) (lf 15906726061)) (node (node (lf 100615582834835) (lf 14362894422) (lf 100615582834835) (lf 100615582834835)) (lf 11879653521) (lf 48933972287513) (lf 1040503)) (node (lf 6375596055) (lf 17248559281) (lf 53332690034719) (lf 3162383))) (node (node (node (lf 1105927) (lf 12885426183) (lf 1105927) (lf 1105927)) (lf 11611185285) (lf 12175328519692063703106) (lf 4353927054535982596134)) (node (node (lf 2214731785) (lf 123156577386536) (lf 2214731785) (lf 2214731785)) (lf 97318390292645) (lf 1744981) (lf 17114718443)) (node (node (lf 396330512580509704) (lf 139651399532616) (lf 396330512580509704) (lf 396330512580509704)) (lf 64874877435926) (lf 1008925627905638600) (lf 1144050110474928310)) (node (lf 53328528793625) (lf 55531042054213) (lf 140202699612375) (lf 3178785))) (node (node (node (lf 40134926082057) (lf 15033491552) (lf 40134926082057) (lf 40134926082057)) (lf 88859811120685952352403462) (lf 7315497029) (lf 57731273269289)) (node (node (lf 1204243) (lf 17047060606) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 1761367) (lf 1153052362330144976)) (node (node (lf 972878685320454280) (lf 126458065109076) (lf 972878685320454280) (lf 972878685320454280)) (lf 12953526425) (lf 14698569883) (lf 8188166236)) (node (lf 123705863954589) (lf 8412670172896167502018) (lf 141302345490593) (lf 3244349))) (node (node (node (lf 7379454317793297612932) (lf 13892780056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26940786647049) (lf 909391) (lf 1925227)) (node (node (lf 46731190509573) (lf 12885549120) (lf 46731190509573) (lf 46731190509573)) (lf 1369121227842846736) (lf 9076798001593970114710) (lf 549504032302579762)) (node (lf 6241361941) (lf 17114341551) (lf 6241820701) (lf 3162371)) (node (lf 8265006124671624741008) (lf 40136939708425) (lf 1859683) (lf 3342667))))) (node (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (lf 3422871587) (lf 3837319128084159971336) (lf 15504023779)) (node (node (lf 95118293082253) (lf 126454038577176) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277356552) (lf 1712209) (lf 16040960235)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 48934106603545) (lf 2056439)) (node (lf 87971467575436) (lf 2089135) (lf 123709890928797) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (lf 95119098552483) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 1187975) (lf 139648446742556) (lf 1187975) (lf 1187975)) (lf 8560118009301034107016) (lf 6107603027) (lf 130307497500845)) (node (node (lf 100615985488019) (lf 15435874371) (lf 100615985488019) (lf 100615985488019)) (lf 1378131176212152338) (lf 5973286937) (lf 8523800663)) (node (lf 14966595743) (lf 565315) (lf 52232909938719) (lf 3326223))) (node (node (node (lf 1122439) (lf 1597575) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 1794255) (lf 9076870068535266394278)) (node (node (lf 5436219409) (lf 12886310976) (lf 5436219409) (lf 5436219409)) (lf 97318390243469) (lf 414379549934633028) (lf 140203773485287)) (node (node (lf 101715094462601) (lf 15033172047) (lf 101715094462601) (lf 101715094462601)) (lf 16577405111) (lf 1794139) (lf 8523833451)) (node (lf 53328528777233) (lf 97926090784102505085681668) (lf 53332690051153) (lf 3309861))) (node (node (node (lf 110510650499205) (lf 17046683655) (lf 110510650499205) (lf 110510650499205)) (lf 127005875314855) (lf 14832738501) (lf 15638257893)) (node (node (lf 3422740499) (lf 12214460470) (lf 3422740499) (lf 3422740499)) (lf 1450159) (lf 4353854988144777674774) (lf 1153051262549885104)) (node (node (lf 10537361555) (lf 139652339056726) (lf 10537361555) (lf 10537361555)) (lf 16845725851) (lf 53332555816989) (lf 69827176611934)) (node (lf 106113677893785) (lf 1630279) (lf 123709890896033) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 128106595147973) (lf 15504007331)) (node (node (lf 112710479093893) (lf 100066027552796) (lf 112710479093893) (lf 112710479093893)) (lf 101716168335497) (lf 12396576851988690042896) (lf 15772442795)) (node (node (lf 30238650327059) (lf 13423370312) (lf 30238650327059) (lf 30238650327059)) (lf 97318390276241) (lf 5973401673) (lf 2056403)) (node (lf 120956816408716) (lf 1144019870683611294) (lf 1008927827197329564) (lf 3350935))) (node (node (node (lf 9463472261) (lf 10470088732) (lf 9463472261) (lf 9463472261)) (lf 125905692565667) (lf 647245) (lf 8707908163813707907236)) (node (node (lf 1302663) (lf 11274838056) (lf 1302663) (lf 1302663)) (lf 11611234467) (lf 14430150867) (lf 61030076833839)) (node (node (lf 7896026205551422750854) (lf 13422420040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1999032) (lf 123709622509769) (lf 7986667575)) (node (lf 1302679) (lf 1614019) (lf 105785658223678075989245982) (lf 3277077))) (node (node (node (lf 1122313) (lf 1105999) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 1925339) (lf 9076870067985174806694)) (node (node (lf 14026940557) (lf 1409103) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907620) (lf 414379549934518292) (lf 16040960209)) (node (node (lf 119309428072601) (lf 15435874383) (lf 119309428072601) (lf 119309428072601)) (lf 1107986675685179542) (lf 4501428942933745877018) (lf 2089211)) (node (lf 53330676293657) (lf 112713432342661) (lf 436900847076180000) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 11543969816) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 14832738445) (lf 15638257833)) (node (node (lf 115459056910483) (lf 123157516910646) (lf 115459056910483) (lf 115459056910483)) (lf 16040452267) (lf 118211661586583) (lf 974899)) (node (node (lf 14698143899) (lf 126459138850916) (lf 14698143899) (lf 14698143899)) (lf 1581239) (lf 53332555767885) (lf 17114718431)) (node (lf 123708011454621) (lf 98531217821735768159698950) (lf 141302345441441) (lf 3293511)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 15235080355) (lf 128107668906183) (lf 59930162520133)) (node (node (lf 918828891648401540) (lf 109961632350236) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716705222793) (lf 14027432081) (lf 7315693645)) (node (node (lf 84023517438318590189256710) (lf 14227767363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879686289) (lf 6510288981) (lf 2007269)) (node (lf 6375612447) (lf 12953526449) (lf 1826911) (lf 3293449))) (node (node (node (lf 13221601413) (lf 1409159) (lf 13221601413) (lf 13221601413)) (lf 125905692598437) (lf 876623) (lf 1892455)) (node (node (lf 1695919) (lf 13892911144) (lf 1695919) (lf 1695919)) (lf 15772016811) (lf 14430134419) (lf 13503516619794991923246)) (node (node (lf 18143619768329) (lf 123158724870216) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 123709622493337) (lf 16577781975)) (node (lf 18144022470681) (lf 1613893) (lf 140202833862871) (lf 3326231))) (node (node (node (lf 22541666230281) (lf 14362001415) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 6241787981) (lf 57731273498665)) (node (node (lf 14027071633) (lf 15033794656) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 1098997070630109380) (lf 15906709681)) (node (node (lf 972878685320454294) (lf 117661971955796) (lf 972878685320454294) (lf 972878685320454294)) (lf 106115288719529) (lf 14832853147) (lf 1007725)) (node (lf 87046201075363972919820304) (lf 125908377247941) (lf 123710025212113) (lf 3309873))) (node (node (node (lf 6198790635083801870468) (lf 13087473688) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 22542605918217) (lf 663631) (lf 128108474212521)) (node (node (lf 15944596496389) (lf 12885450816) (lf 15944596496389) (lf 15944596496389)) (lf 1450033) (lf 9076798002144061571222) (lf 811091)) (node (lf 1946378261) (lf 12953510063) (lf 53332555702301) (lf 141304358772929)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 9445746397716005126304) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 55528088969251) (lf 119311039013001) (lf 486445941139456068)) (node (node (lf 385055) (lf 117658213859356) (lf 385055) (lf 385055)) (lf 8560118009301034123428) (lf 15101206673) (lf 130307900350637)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 12953460881) (lf 5973385241) (lf 974951)) (node (lf 423355959239458838) (lf 17248559265) (lf 69825498701911) (lf 3211535))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 15369347237) (lf 1695949) (lf 4353900032388126785574)) (node (node (lf 3288473609) (lf 125355600674856) (lf 3288473609) (lf 3288473609)) (lf 130304007577771) (lf 51132995625029) (lf 16040943791)) (node (node (lf 396334361072549896) (lf 14227767375) (lf 396334361072549896) (lf 396334361072549896)) (lf 531454995955236886) (lf 1008925627905638552) (lf 2056315)) (node (lf 53330676293663) (lf 46734143692805) (lf 8265145767599913156766) (lf 3244321))) (node (node (node (lf 79791760533807327459983364) (lf 15301640199) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100616656707747) (lf 7315628109) (lf 7047258185)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 52232641372183) (lf 1153052362330144944)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 12416524441) (lf 9224371956933029675162) (lf 2089087)) (node (lf 106113677910169) (lf 7822338331541218279556) (lf 123709890961617) (lf 3277117))) (node (node (node (lf 7379454317793767399558) (lf 116558433779736) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 468400752277372964) (lf 1712335) (lf 7449976939)) (node (node (lf 10182728842672787832836) (lf 13893107776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1369129474381430800) (lf 1777753) (lf 2023669)) (node (lf 3394345040695296950284) (lf 17114341535) (lf 123709890978005) (lf 3187075)) (node (lf 1335331) (lf 57729259986953) (lf 6913040483) (lf 3178833))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6644097059) (lf 3837319128084159954952) (lf 15772459235)) (node (node (lf 112710479126669) (lf 139648178307096) (lf 112710479126669) (lf 112710479126669)) (lf 128104447402149) (lf 53331750395977) (lf 15906726115)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 11879702697) (lf 53332287348809) (lf 2023651)) (node (lf 990879889489084556) (lf 2089119) (lf 123709890863261) (lf 3285391))) (node (node (node (lf 2483200005) (lf 10200743943) (lf 2483200005) (lf 2483200005)) (lf 11342749859) (lf 8560262138234951729288) (lf 130307497435301)) (node (node (lf 1302673) (lf 11544100904) (lf 1302673) (lf 1302673)) (lf 163834346430498) (lf 5704933395) (lf 1067481769849749676)) (node (node (lf 118209782145171) (lf 15436636262) (lf 118209782145171) (lf 118209782145171)) (lf 16443187365) (lf 123709622509781) (lf 8523800631)) (node (lf 10671579287) (lf 581699) (lf 69825364451359) (lf 3178773))) (node (node (node (lf 1237127) (lf 13422362631) (lf 1237127) (lf 1237127)) (lf 25841275035683) (lf 1925327) (lf 8781695141208057757862)) (node (node (lf 9731940489) (lf 1409091) (lf 9731940489) (lf 9731940489)) (lf 130304007577765) (lf 414379549934632980) (lf 9372022478413690945710)) (node (node (lf 119307280507017) (lf 15034081376) (lf 119307280507017) (lf 119307280507017)) (lf 101717107859607) (lf 6376104027) (lf 8523833435)) (node (lf 53330676293661) (lf 97926681079912863791333380) (lf 53332690051105) (lf 3326245))) (node (node (node (lf 92919001325701) (lf 17046757502) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298467) (lf 15906480325) (lf 128108608659657)) (node (node (lf 3025491222364862709779) (lf 13893025846) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040468655) (lf 119311441748167) (lf 1007735)) (node (node (lf 120407060603027) (lf 125359358771296) (lf 120407060603027) (lf 120407060603027)) (lf 16778608794) (lf 6241869909) (lf 69827176546398)) (node (lf 123705863938201) (lf 56630687899719) (lf 141302345474209) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 110514274869385) (lf 15772442787)) (node (node (lf 112711552835717) (lf 105563585773596) (lf 112711552835717) (lf 112711552835717)) (lf 128105521160359) (lf 12396644407632502292496) (lf 9224444023324234498218)) (node (node (lf 47832446984211) (lf 1695811) (lf 47832446984211) (lf 47832446984211)) (lf 11879686313) (lf 48934106505241) (lf 1859795)) (node (lf 120957017759884) (lf 1581121) (lf 1008927827197264028) (lf 3178761))) (node (node (node (lf 11074084997) (lf 11274616839) (lf 11074084997) (lf 11074084997)) (lf 15369281699) (lf 630851) (lf 9003056068993060733092)) (node (node (lf 1433735) (lf 13087604776) (lf 1433735) (lf 1433735)) (lf 129204227498147) (lf 14698586323) (lf 69826438324271)) (node (node (lf 1253401) (lf 13893173320) (lf 1253401) (lf 1253401)) (lf 16376070308) (lf 123709622509721) (lf 17114783975)) (node (lf 14966579351) (lf 1630403) (lf 123710025195735) (lf 3211543))) (node (node (node (lf 22541666164741) (lf 1695879) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 1053962173398220994) (lf 1908841)) (node (node (lf 10805715081) (lf 1695916) (lf 10805715081) (lf 10805715081)) (lf 1062946280693907596) (lf 9003002018649834406084) (lf 16040960177)) (node (node (lf 119309428007049) (lf 15436734566) (lf 119309428007049) (lf 119309428007049)) (lf 12953526455) (lf 14967087323) (lf 2056427)) (node (lf 53330676293649) (lf 125908377215173) (lf 436900846807679008) (lf 3309867))) (node (node (node (lf 110511187435657) (lf 100065759117336) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707362447494) (lf 15906480269) (lf 128108608430249)) (node (node (lf 15944596496403) (lf 125356540198966) (lf 15944596496403) (lf 15944596496403)) (lf 1433767) (lf 135804653068439) (lf 1007715)) (node (node (lf 14698111123) (lf 139653278580836) (lf 14698111123) (lf 14698111123)) (lf 1581231) (lf 6510321749) (lf 9445881521099734106334)) (node (lf 106113677861009) (lf 127008023060679) (lf 9445746397716005191888) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (lf 15235113123) (lf 119310502125705) (lf 59930162520101)) (node (node (lf 253969) (lf 10469629980) (lf 253969) (lf 253969)) (lf 128105521225897) (lf 15101206729) (lf 1639370194860933196)) (node (node (lf 84023517546408279781031942) (lf 14228676692) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751733905) (lf 53332287332377) (lf 2007253)) (node (lf 2080595991) (lf 12953526433) (lf 53332690034775) (lf 3326217))) (node (node (node (lf 13221798021) (lf 12214255623) (lf 13221798021) (lf 13221798021)) (lf 11342749829) (lf 745539) (lf 61029808136231)) (node (node (lf 927837191354318982) (lf 116559507521576) (lf 927837191354318982) (lf 927837191354318982)) (lf 15771984035) (lf 14698569875) (lf 13503584176538449985582)) (node (node (lf 18143619751945) (lf 125357748158536) (lf 18143619751945) (lf 18143619751945)) (lf 30239925518358) (lf 119311307448473) (lf 16577781943)) (node (lf 53328528793629) (lf 46734412161093) (lf 123710025162911) (lf 3195163))) (node (node (node (lf 40133852274697) (lf 14362402902) (lf 40133852274697) (lf 40133852274697)) (lf 88858040197222780681601030) (lf 7315529805) (lf 7047274569)) (node (node (lf 14027202705) (lf 15302230116) (lf 14027202705) (lf 14027202705)) (lf 3288719403) (lf 1098999269653364932) (lf 17248919729)) (node (node (lf 972878684850667656) (lf 123159530176596) (lf 972878684850667656) (lf 972878684850667656)) (lf 101717107875993) (lf 14967070931) (lf 1007709)) (node (lf 88521357631641) (lf 117111747289221) (lf 123710025179345) (lf 3277107))) (node (node (node (lf 7379382255801213173892) (lf 109961363914776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663433) (lf 647239) (lf 15638012073)) (node (node (lf 46731190542357) (lf 13087801408) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 9076770979996205891734) (lf 811059)) (node (lf 2214830101) (lf 12953510047) (lf 6510321693) (lf 17248821441)) (node (lf 7084274890716363292816) (lf 1646665) (lf 9445746397715736690848) (lf 3260747)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 128107668906121) (lf 486445941139456036)) (node (node (lf 647199) (lf 123155772080156) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 8265082710607389065360) (lf 15906676941)) (node (node (lf 100615985504407) (lf 15033983072) (lf 100615985504407) (lf 100615985504407)) (lf 7084346957107568115856) (lf 6510288969) (lf 974935)) (node (lf 10805829787) (lf 106115288670369) (lf 53332690001951) (lf 3244303))) (node (node (node (lf 188423) (lf 548871) (lf 188423) (lf 188423)) (lf 125905692565637) (lf 1679555) (lf 4353927054535982366758)) (node (node (lf 5435957257) (lf 126455112319016) (lf 5435957257) (lf 5435957257)) (lf 95119232770189) (lf 46734814781461) (lf 17114718439)) (node (node (lf 396334361072533512) (lf 14228774996) (lf 396334361072533512) (lf 396334361072533512)) (lf 64874877337622) (lf 977398781112287384) (lf 1040507)) (node (lf 18143888220177) (lf 55530236715013) (lf 9371954918371161129118) (lf 3277089))) (node (node (node (lf 79791760605864921497911300) (lf 15301927012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127004935774371) (lf 14027432133) (lf 7047258153)) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 4353854988144777773126) (lf 1071986469257216176)) (node (node (lf 1270064574955216914) (lf 123159664394326) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 106115288604825) (lf 1810525) (lf 69827243663455)) (node (lf 123705863954585) (lf 8412634141899923931268) (lf 141302345474265) (lf 3309885))) (node (node (node (lf 1207006482650996740) (lf 117657945423896) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3837138962656239321096) (lf 1695943) (lf 7315742819)) (node (node (lf 10182981046450943836164) (lf 116561118134336) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 97318524526761) (lf 53332287348821) (lf 2056437)) (node (lf 88521223397517) (lf 1499311) (lf 123709890977949) (lf 3195139)) (node (lf 2617548835) (lf 44535120437257) (lf 7181475939) (lf 3211601))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255a4b9c3cf099d 0xcea4bac9550a12 0x25e627089778df2 0x138a4bdc1110b3e) (w 0x25f6396810b0a16 0x18ec4bfc6f70671 0x112c00d498184a2 0x260e1dd84c48897)) (q (w 0x261633682650545 0x261e11382370035 0x26260f581db016d 0x19e24c5c363059d) (w 0xb4c4c6c231047a 0x1e6c41187d0931f 0x1e2a4c8c0a305f6 0x1b8a3c5c0070f1a))) (q (q (w 0x1fd24c9c49d0636 0x1c21d87811042 0xcea4cbc3c1132b 0x12cc27d49998202) (w 0x1c3c187809337 0x1dfc412879c8f03 0x90a3c1c0070146 0x17d24cec00b002a)) (q (w 0x1cac4c0499f893a 0x1a8411e862a9303 0x268e1da84c89343 0x3624d2c2510671) (w 0x15dc2e649a7810a 0x28c3c687a49353 0xb4a3d2c7ef0f1b 0x1bdc19e49ab810a)))) (q (q (q (w 0x131a4d6c72b0c76 0x140c25189af8af6 0x26ce32c89389363 0x134a4dac1f1016d) (w 0x12b427849b78962 0x26ee28889329373 0x26f62c3857f089d 0x15724dfc2510c75)) (q (w 0x12b427a49c18352 0x27162ce85cc9387 0x271e0d380e90251 0x71e2b881c70b99) (w 0x3b24e4c4ad09ed 0x161426949cb8202 0x273e1da84d4939b 0x20943f949d1895a))) (q (q (w 0x28c21d879d13a7 0x275e0d5817093ab 0x19d41ae82390541 0xd6c1ae88aa93b3) (w 0x277628a84cc93b7 0x2da4efc4b101d9 0x133a4f0c853127e 0x194431049e38e1e)) (q (w 0x125c21449e58bfa 0x245e48b801a93cf 0x27724f4c23111ad 0xc6446249dd8ae2) (w 0xd6414d49eb861e 0x1eda4f6c30b0462 0x1cc427a47b7904a 0x27c625184c893df))))) (q (q (q (q (w 0x1c3c26a49f38a06 0x109c22f83e293eb 0x12bc26949f78852 0x1c0c076898693f3) (w 0xc1618280b693f7 0x27f623e847f0851 0xb944ffc1a3016d 0x280e1b880b69403)) (q (w 0xb2c166846f0125 0xeb41d78426940b 0xd32504c01b140f 0x27944824a0b84ba) (w 0xa92507c907141b 0x13da185c30b0462 0xa92508c3ef0e6a 0xcc2509c231061e))) (q (q (w 0x18143144a158456 0x8a611482a0942f 0xb3250cc2eb016d 0xdf405b4a1b855a) (w 0x14e42fc4a1d86f6 0x1c3c2694a1f892e 0x288e29b81529443 0x2862512c5fb0c41)) (q (w 0x67c50cc3670346 0x28a62ce8764944f 0x54a501c36f1405 0xab41b34a2b83ce) (w 0x28be04882ca945b 0x28c61c28387016d 0x10ea519c239065d 0x18243154a358fe6)))) (q (q (q (w 0x28e60b289de946f 0xd9c15680ed0035 0x8c419886ff0e06 0x28f638083309477) (w 0xaac05b4a3f8432 0x290e1f784fa9483 0x2da185c3590615 0x13d2522c37f0702)) (q (w 0x14e45154a478942 0x292637786209457 0x1d92525c0851489 0x1d9a526c6ed0de6) (w 0x10023b3c7690dce 0x13823b4c403017e 0x15642df4a4f8946 0x1a0430e4a518356))) (q (q (w 0x2ec1c946818cfa 0x1c3c32440bb817a 0x187a529c3ef1422 0x1fc421d4a558bfa) (w 0xb9c05b477d8efa 0x126c05b4a5781a6 0xc7418480b694b3 0x1a6430386288613)) (q (w 0x297618380b694b7 0x297e35c860b0c85 0x13d2530c37d0611 0x199c3174a638242) (w 0x2da532c605079e 0x5c2533c1a501a6 0x196c1404a698aaa 0x94413e4a6b84a2)))))) (q (q (q (q (q (w 0x10419e4a6d8caa 0x1cac4d24a6f807e 0xfbc333864894e3 0xd32539c6050e6a) (w 0x77c4da4a758246 0x16c292813a936b 0xf2429484ce94ef 0x18f253cc70d0dfe)) (q (w 0x2441694a7b84a2 0x29fe122863c94fb 0x1e1c3fb4a818bfa 0x16c09f47878876) (w 0x1fda541c51b0fef 0xeec2664a858386 0x1322544c513150f 0x2a22545c6210dea))) (q (q (w 0x73409c4a8d8ae2 0x91413e4a8f8a2e 0x2a4e09184f69523 0x131254ac5fd0c39) (w 0x1fd421d4a978946 0x2a6639088f28feb 0x2a6e12283e50c91 0x18aa54ec0f71509)) (q (w 0x8f41984a9f8cca 0x2a8e1ac832a9543 0x128c2634aa58472 0x2aa608e80ec954f) (w 0x28a555c5fd0c71 0xb4c46d479d8f3a 0x2abe0858138955b 0x1742542c5211509)))) (q (q (q (w 0xc0405b4ab18386 0xf9c31e43018622 0x42c396833a9567 0x2ade125863c956b) (w 0x2a5255cc59509f5 0x9141a64a958776 0x41c08187829577 0x2a9638a8aa4957b)) (q (w 0x131a55fc6f1098d 0x1bf41954ac18ade 0x2b161dd84c89587 0x1362563c4a30a02) (w 0xcba268c4d10e06 0x1a4455644d98e2e 0x2b2617582ca955b 0x1f401782990651))) (q (q (w 0xa6643380cf00ee 0x2422565c7150661 0x1932566c34f0726 0x1cd41768acf8e1e) (w 0x25c405b82cb1422 0x9440ec839f12ca 0x2b3447983610216 0x219c4a98283048a)) (q (w 0x40446081b3110e 0x219c4a98a44873f 0xd840ec8a40959b 0xe7c17a82cb159a) (w 0x193c433895311b6 0x4f409f80f7114a 0xcc21cfc1b3110e 0xe7c4ae8a418e2e))))) (q (q (q (q (w 0x1d4017802d0652 0xa6420f84190cee 0xa6643380cf009a 0xd341cfc6fd0659) (w 0x2b3606789ff04c2 0x1c0c27a841709f5 0x12d40764ad18dfa 0x67c568832f130e)) (q (w 0xbd43714987834a 0x194431c86a90726 0x17641f289710bfa 0x13dc508896f0bb6) (w 0x1bf4381871515a2 0x24240fd852d065a 0x25944c387210366 0x221c56688f30216))) (q (q (w 0x33c4a9892b0202 0x29444fd498790ce 0x3dc452832903da 0x254c38b8ad112ba) (w 0x261c19688671256 0x2b34479810b12ca 0x404443886712a6 0x18e435486e2930f)) (q (w 0x25c41f285fd0ca2 0x17642ed8a5309ee 0x25bc0d281fb0a5a 0x1bf4381871515a2) (w 0x1c8408589650662 0xa3414a835911e6 0x4044c383510522 0x1dc03a813f027a)))) (q (q (q (w 0x6cc026888710ce 0x25c203bc299019e 0x100c2fe83e50c92 0x2ab432e83bb0c3a) (w 0x1ac14682951276 0x1c04016802f009a 0x257438a896f0dfa 0xdfc1b042918e2e)) (q (w 0x16fc2a7818c852b 0x2dc14a81ed14a2 0x33c03e8ad1034a 0x254c51381fa852b) (w 0xdfc4c445d990ce 0x42c479834f0bb2 0x2294148829512ca 0x1bfc38b895d01ee))) (q (q (w 0x33c443886712a6 0xcc2148c101005a 0x4fc09e8291005e 0xa640d9804d110e) (w 0x1dc017832900ee 0xd3417789fe80ef 0xa5624584048523 0xa66256852909a5)) (q (w 0x219c4958a3b11b5 0x67e0cf81a100d6 0x1c5c2ecc4ad09a9 0x1474288895d12ca) (w 0x1d4018807709fa 0x33c4338887033e 0x176e3fd843a833f 0x77445283691211))))))) (q (q (q (q (q (q (w 0x25aa0cfc19f03ae 0x149428f8887136a 0x1e23fdc86712a6 0xca401788db0462) (w 0x67c06788670296 0x67c49d87fb00ee 0xd6419440778162 0x1344256854080f3)) (q (w 0x12cc2df419f89ae 0x162a3fdc4f709f2 0x6240c2855108da 0x1cbc3068710930f) (w 0x1cbc35f864293f7 0x1e4e410879293ff 0x138a51dc1030275 0x1cc1514a538202))) (q (q (w 0x1f9e41087e6955b 0x1dee411877b000d 0x2b3604281e3031d 0x1d6a569c73f0ec9) (w 0x165c26f4ad58de6 0x19ac3224ad78952 0x2b6637e87010d7e 0x2b6e18d80710545)) (q (w 0x1c0413186c10c89 0x5940c442638dfa 0x2b7e34582b895bb 0x1632570c60513fd) (w 0x18a22c6c5930882 0x11342c545938ce2 0x2b9625184e295c7 0x18b631987010c59)))) (q (q (q (w 0x1b8a319c6f10989 0x138a573c48308fa 0x562574c4a307ce 0xe2c05b4aeb8246) (w 0xc5c18243898712 0x20c43318848860b 0x26ce4d988b095db 0x2bbe1d683af0841)) (q (w 0x26cc3318657117d 0x22bc4de88889367 0x2bc6386876e937b 0x239c45a8a71129d) (w 0xddc1ba80b695e7 0x1194230842086eb 0x15442a784f095eb 0x2bde35487628aa3))) (q (q (w 0x2be6271810102a1 0x1b942358685089d 0x19cc3164afb8dc6 0x2bfe08e84f495fb) (w 0x2c0637a84bf0c41 0x3b2581c6f10eb5 0x1c8419d4b05835a 0x128c28184c4960f)) (q (w 0x26664cc80ec9613 0x1642585c35f0741 0x1afc3714b0d82e6 0x28ac4144b0f8cd6) (w 0x28ae0238045105a 0xf8a588c5950ec9 0x2bbc57d43e3875a 0x2b4c4338a0295df))))) (q (q (q (q (w 0x2c4e35186e095f7 0x2c5618987770741 0x269a58bc0850309 0x1c8447549a78936) (w 0x11142c54b198e3e 0x140c4af4b1b887a 0x11ac2c54b1d8a2a 0x2c862ce8ad2963f)) (q (w 0x2202591c1630309 0x2a62592c5150a3a 0x1a443ad4a998e36 0x2ca626e863c964f) (w 0x23623d0c81b0f41 0x2cae122825114e6 0x13e2596c10102a9 0x253a597c73507de))) (q (q (w 0x1c2427c4b3184a2 0x11f42fb44f389e6 0x5cc51544f98902 0x2cce1888a029457) (w 0x8d635082350c59 0x2cd63cd88230f75 0x24d2105c2490415 0x193259bc5190a2a)) (q (w 0x137a59cc6050e6a 0x28a59dc5cb07f2 0x1afc36e4b35966a 0x2c042624b3d8ee6) (w 0x2d0634d82d0967f 0x2d0e2d485a313a9 0x2d1618e849d0dc1 0x1b825a3c6a10c59)))) (q (q (q (w 0x1a3a5a4c46108d6 0x1b7a5a5c70f0e1a 0x56a5a6c6dd0bc6 0x48c2794b4f80e6) (w 0x2d4e00e878096a3 0x2d56235846d059d 0x2d5e281851d10fd 0x17c25acc3630595)) (q (w 0x20525adc539092e 0x10ec35a87f3104a 0x269e03789a68fe7 0x2da5aec6bd0d1d) (w 0x2b025afc3150606 0x1a5a581c56f1606 0x10ec3f888231022 0x2046042818e8fe3))) (q (q (w 0x187a5b0c73f0eb5 0x1a8c1674b638dee 0x28060698a0096cb 0x10025b3c3bb0c45) (w 0x15bc3ad4b698776 0xabe15782cc96d7 0xa025b6c0bf0509 0xeec2014b6f84a2)) (q (w 0x2dce2ca8ad296e3 0x20223bfc77f000d 0x274e2d5843b13a6 0x287a5bac6fd0c85) (w 0x1e840514a1f8eee 0x2dde3bb889e8f43 0x2de6251810b09c1 0x2dee39a83ef0c85)))))) (q (q (q (q (q (w 0x271a5bec5fd0c75 0x120452849c7808e 0x2b7e1768ade94a3 0xfca03dc04500f5) (w 0x120c36343f3875e 0xfc61d783f08d8f 0x16f21fac3af07e9 0x12042e045bd8902)) (q (w 0x18461d986108b83 0xf7a1f0c3ad07c1 0xeb41ed43df875a 0x12e61d884b887b7) (w 0x25d22dfc4810b7d 0x1241384975963a 0x9ae024826a84e3 0x9ba136c04904d9))) (q (q (w 0x11c095426f8092 0x4a602381288257 0x127a096c0470259 0x11403e449f88fa) (w 0x1d6022807480fb 0xcb21eec3ad07b9 0x12045334b1d8e2e 0x29963898a6494cf)) (q (w 0x98a52bc48314ad 0x1c544d042638cda 0x45601f81149343 0x123a08bc03f022d) (w 0x10c1f4448f88ea 0xfae02183ea87d3 0x1721f6c04307d9 0xf402f405d807a)))) (q (q (q (w 0xf161d283c480bf 0x16b22d5c4790b55 0x11ec35945ad88f2 0x1ad623d86b48d67) (w 0x12321e3c3a5078d 0x11ec35b448d88ea 0x96602082588d6f 0x95a089c03f0225)) (q (w 0x10412d42578082 0x276603989d884b7 0x287a52ac65114a9 0x22d44de4a1f83e6) (w 0x2b6e33b8ada937b 0x27da5bcc50516f1 0x2cc51349f7940e 0x289e2818aa6940f))) (q (q (w 0x1fca54ec5131539 0x1cb44bd47f388f6 0x2af601f8abc92f7 0x2cea577cae715dd) (w 0x1e140034b3b8a0e 0x1e3c480068f0b 0x28a3c4c79f0145 0x1e8c051479b8f36)) (q (w 0xc963eb83248147 0x201a21dc7f90875 0x208c3cd479f9046 0x1e6641287988f37) (w 0x1f623d1c8250f51 0x20943bf47a9904a 0x1f5e4128a348eff 0x1eaa3ecc8210fd5))))) (q (q (q (q (w 0x20843d847ab9042 0x1f2e41087ca8f63 0x20623f5c81b1025 0x206c3c247f99036) (w 0x1fb640787ec8f0b 0x200a3cac80f0f29 0x203c3e04803901e 0x1e40780068f83)) (q (w 0x10ea051c80f0145 0x1f8c3cb443b901e 0x1ed63f187b48f2f 0x1f1a3dcc7e30f71) (w 0x1f8c3f047c78fc6 0xece1d9801a8fc3 0x6a1d6c3ad0035 0xec400d443f887e))) (q (q (w 0xe8e1d1801a8763 0x6a1d7c3af0035 0x210400d44498892 0x201e488801a8fc7) (w 0x6a407c9130035 0x232400d4813921a 0x206e457801a9033 0x6a410c92b0035)) (q (w 0x224c00d48239246 0x2106493801a904b 0x6a449c91b0035 0x238400d48af91ee) (w 0x21d643a801a9193 0x113a00dc91f0035 0x3c2274017802e 0x6600c844e801f)))) (q (q (q (w 0xfa2227c845089d 0xe9c1f543e9874e 0xfb61d383ec87d7 0xfaa1f4c47707d1) (w 0x11dc1f643eb88ee 0x203e427880e87db 0xfc21f9c47f07e5 0x11fc1fa43f188fe)) (q (w 0xe8e42183a287eb 0x1f8a1d7c04b075d 0x213440347e38076 0x113e427844e900f) (w 0x2062409c8491025 0x20c440d4819906a 0x208643388209037 0x2092411c85f1045))) (q (q (w 0x218c4204825905a 0x20d642b8892905b 0x22ba420c853122d 0x20e44644845907a) (w 0x21d6414887490a7 0x2de200dc85b0035 0x2b450348938e5a 0xac400b8844915f)) (q (w 0xac400788fd055a 0x1a5411148c991fa 0x1dec3c087c30fea 0xab440780b68447) (w 0x6441148e18556 0x135a47bc6a10d36 0x2c844a9490d875a 0x5c420491186e6)))))))) (q (q (q (q (q (q (q (w 0xab4158800f1227 0x5bc2244917927e 0x191c383864a9237 0x1bfc38684d48c8f) (w 0x15543a88366923f 0x4640b580ec9247 0x1c4c31841198962 0x24ae2ff86fa924f)) (q (w 0x135a503c06301b1 0x135a51ac46b08ce 0x2d541678b7988d2 0xb0401c4b7f946a) (w 0x1c4c4b94b818586 0x1bc24d80d892e7 0x1c4c30387109707 0x13d439a83f2970b))) (q (q (w 0x149443f4b8789e6 0x26ec43b4b898a1a 0xe6c16749bb9712 0x149449d4b8986c6) (w 0x14244a14b8b910e 0x2e3e3a8855c971b 0x2e4600d852310e9 0x2e4e1b983710b7d)) (q (w 0x2e5643a85111069 0x251a5cbc49901b1 0x251a5ccc92f0a3e 0x148c43d4b8d971a) (w 0x1c045104b9b928e 0xe8c40387829443 0x12743b885f8973b 0x251442c8782973f)))) (q (q (q (w 0x1c342694ba1923a 0x2141654ba38dfe 0x69c074812c974b 0x259c32f88ba974f) (w 0x1cbc36286429753 0x18ac23383dc9757 0x1e941f643dd8c5e 0xef426647a588ee)) (q (w 0x9341248abc975b 0x244e00c8912975f 0x2ec600c80171049 0x20625d9c70f09e1) (w 0x13ca5dac0170032 0x19845b84bb787ca 0x28c40e86b49773 0x5c00788449777))) (q (q (w 0x129c2634bbd8032 0x2ed60078bb4977f 0x39e253810301cd 0x2af25e0c04f0501) (w 0x2f0e09f813900aa 0x4fa567cacf09f5 0x27525e2c0550396 0x2a2a5e3c5990b42)) (q (w 0x18f25e4c6610776 0x94432a8bcb8bfa 0x1f641f54bcd8e56 0x1c945144bcf8f12) (w 0x122c2438bc697a3 0x2f561dd862097a7 0x9b25ebc3b50c41 0x15c42634bd985de))))) (q (q (q (q (w 0x214a5edc51701ee 0x239c00c800f002e 0x7340e0889e97bb 0xa1410d832e97bf) (w 0x12343be87fc97c3 0xfc01e813a97c7 0x2ec60078bb097cb 0x2ef25f3c4a317b5)) (q (w 0x3c4894bbd91fa 0x2fa604280749227 0x2fae1e586670c51 0x131a2c9c3cb0b25) (w 0xc225f6c4a50ac2 0x5c40d437786ee 0xca25f7c00f0032 0x22d45f74bf18476))) (q (q (w 0x13241e1877e97df 0x11ec23c876097e7 0x75659a81d497eb 0x131a59ac1950ec9) (w 0x4e25fbc4a50a8e 0xe4a5fcc1b90336 0x16aa5fdc2f90392 0xe9426448099012)) (q (w 0x2fdc2d54bfd8752 0x30060bc84c697ff 0x300e26384590991 0x173a602c45b0999) (w 0x1c42603c47508f2 0x1332604c3b10766 0x1742605c45508a6 0x166c2e64c0d891a)))) (q (q (q (w 0x30461a7832c981f 0x304e01f803d0279 0x1732301c6030c79 0x16c1404c158ac2) (w 0xa1409b8392982f 0x235411e89669833 0x9f401082829837 0x307e10d827c983b)) (q (w 0x308602a81c9027d 0x187a611c34f0655 0x125c2fa4c25843a 0x293e38f8a4e984f) (w 0x30a602a81bf027d 0x244a615c4930be9 0x2442384913927e 0x30be0e18138985b))) (q (q (w 0x30c614281ff0505 0xa12619c08b0071 0x18c261ac04f043e 0xfa431e4c378c12) (w 0xce45d7833a9873 0xd3c1bb83a09877 0x290e39a8a4286ef 0x275261ec4b30e21)) (q (w 0x30fe4a4892110ba 0x2ff65f28bfd13a9 0xf1a612c6011849 0x2a0c09f84cd009e) (w 0x310e53788369883 0x31161d483a50989 0x311e23a84790b95 0x24c2624c05b0809)))))) (q (q (q (q (q (w 0x9341414c4b8a4a 0x313e02d8402989b 0x31460dd81070279 0x314e432892913a9) (w 0x2a8262ac6af0ec5 0x12942624aa18e2a 0x316638a8c1098af 0x2a2a62dc7d505f9)) (q (w 0xcaa62ec3c3043e 0x191262fc715047a 0x318639b860d04ce 0x16a41f44c638cd6) (w 0x31963fa87d913aa 0x319e415889113a9 0x31a63fa86010f01 0x31ae35d87490edd))) (q (q (w 0x1fca636c5ff0c39 0xb6c13e4c6f85b6 0x129c37d4c7185be 0x64c0cd85cc98e7) (w 0x31de1b0832898eb 0x26aa4cbcc25132d 0x114c2464c798622 0x7342b785d1098a)) (q (w 0x31f630289a098f7 0x31fe49a83ef12bd 0x259424b852d0bf1 0x17ca640c96b1276) (w 0x1732641c5f50836 0x167456084e10262 0x32162b784a30e4a 0x27c2553c505154d)))) (q (q (q (w 0x90440c49f18a0a 0x187437a84c4990f 0x322e1dd86611913 0x9aa5a3c23d168d) (w 0xc4c1d04c8d85e2 0x32463938764991f 0x9441414c938e7e 0x1d043a185da992b)) (q (w 0x1c044fa4c978eb6 0xc5424a8b1293eb 0x32663958a7a9627 0x196c64c86f714e1) (w 0x326e085833e9933 0x327619083230efd 0x327e08481050f05 0x16963fa85a50f11))) (q (q (w 0x2652650c2b70431 0xd32651c4a90956 0x1bcc3b14ca586a6 0x13c07a813e994f) (w 0x247c2328ba29953 0x2e8e24b842a923f 0xfa4655c7d90fe9 0x32be118832a995b)) (q (w 0xae252ec31b14b9 0xfa2658c2e90426 0x129c31e877f0fd2 0x1352659c6eb0946) (w 0x14a426a4cb58a6e 0x4042ca8b86996f 0x32661f38c989973 0x32ee0f483170741))))) (q (q (q (q (w 0x18e265ec1cd0725 0x1bac61d4cbf87ce 0x9ec09f4cc18df2 0x1b6c17386c69987) (w 0x1be427042e78dca 0x3316085850b156a 0x1c42663c3d109a9 0x4042794cc98c16)) (q (w 0x33363a389d49997 0xce2667c4ad099d 0x128c26f4cd1949a 0x33363a28ccc99a7) (w 0x1fee27981b10ff5 0x187266ac21b0661 0x1bbc3ad4cd7876a 0x336e1f3840499b3))) (q (q (w 0x18fa089c0dd0225 0x70c4d44cdd848a 0x33861da84d699bf 0x1872671ccd90c39) (w 0x165c4ea4ce58dde 0x1c2426a4ce78b3e 0x33ae22989d499d3 0x1dfa676cc9d0679)) (q (w 0x2ba2677c0f101f2 0x2652574c72b0216 0x138a678c693043a 0xbbc1354cf38df2) (w 0x1afc4ff864b0c1a 0x33de64e879c99eb 0x33e628b856f0b99 0x1be419e4cfb839a)))) (q (q (q (w 0x42c28783e709c6 0x9d409d4cfd8e56 0x33862af8ce099ff 0x1e0e12682490f05) (w 0x34063c3880d0b59 0x1dba681c30f0db9 0x341635f872f0362 0x341e2da87710edd)) (q (w 0x2962570c66515c1 0x2dea52ccb0f1a0a 0x34263028a73191a 0x6240c2846d0129) (w 0x343611883289a17 0x2da687c73f0ec5 0xc3c53e41d983b2 0x1ae430586449a23))) (q (q (w 0xc641ac829c9a27 0x1ae43058b7a9a2b 0x7660f481d89a2f 0x1c5c256858509ad) (w 0x31f63328c7c9a33 0x346e16d82d90c75 0x56c0ab81a114b9 0x34761ab82650546)) (q (w 0x347e0ad81a102ad 0x34861ab811f02b1 0x348e3bd87e50789 0x174259dc5971675) (w 0x2872692c17702f6 0x349e3b98b0f0936 0x48c39c852b1391 0x31a62ff8c689a53))))))) (q (q (q (q (q (q (w 0x15962b285990b99 0x34ae26486f50c39 0xcf2696cabf0eb5 0x1a6c1574cff99fe) (w 0x13c42978128855f 0x20d42da873109f6 0x5c00c83b1075e 0x1cc44cd4d2f889e)) (q (w 0x112441a83af008e 0x34c61ad832c9337 0x120c3988af109f5 0x30f2578c47f0902) (w 0x86261ec74b0e62 0x4fa699c2eb05de 0x192a290c05b0a42 0x192e39a866f07de))) (q (q (w 0x2a9a44cc8991761 0xc41f14bb18af6 0x34de133834c9a6b 0x193269cc53709a1) (w 0x148269dc645082a 0x1cc1524d3d839a 0x11fc69a84209a7f 0x24026a0c43d08fa)) (q (w 0x12043b74d438a0a 0x16843b24d458906 0x57a6a3c7270f3a 0x124151454b8a96) (w 0xbac15c4d49808a 0x35361f784269a97 0x10946a7c46707c5 0x8dc4104d518dbe)))) (q (q (q (w 0x15c42e64d53844e 0x1c8c35887629aab 0x190410182569aaf 0x1a4c35586830f96) (w 0x1c8c39f89d50f12 0x1c41ba42038bfa 0x174212bcd490546 0xd32341c1c30aee)) (q (w 0xf7a6a4c0470092 0x356626a84d308ca 0x356e11382370761 0x6c42de4d5d865e) (w 0x1cfc3b04d5f8ede 0x358e52884fa9ac3 0xd326b2c1b109f5 0x1bc426f4d67835a))) (q (q (w 0x26526b4c59d17a2 0x101a6b5c3b9077e 0x17f45594d6d8916 0x5940c64ab38ca6) (w 0x35c624585ce9adf 0x35ce24581cf0ba1 0x35d625a812709f5 0x19125e5c6531795)) (q (w 0xfc26bbc60d04be 0x19bc12b43f18096 0x1664656425784ca 0x105427a4cad8b3a) (w 0xc5c1ba4d7989f6 0x1bf4315425784ae 0xdbc15c43178e0e 0x352c1b34d7b86ce))))) (q (q (q (q (w 0x352e0b78015089a 0x254c00c80171041 0x33f61288cfc9afb 0x30be085850b185d) (w 0xd9a03bc07703f1 0x8dc1974d7f8562 0x17f43298bd49b03 0x360e175838c97ab)) (q (w 0x33de02a804f19ed 0x2e8a6c2c21304d9 0x3c6be4d878a72 0x5944104d7d92a6) (w 0x36260c781890116 0x1c1438382eb16b9 0xfce02583f28e0f 0x2ed21fac04b07e9))) (q (q (w 0x182c5d54b5d919e 0x2ed63358d169757 0x22ba68bc7391ae9 0x12d455448af814e) (w 0x1e9602187a49553 0x164a527c503149d 0x18145f545938d3e 0x35d638a832c97d7)) (q (w 0x2a4a54fc605153d 0x1cc46834a938e72 0x35066a089fc9a0f 0x352a54ac6531529) (w 0xc8c0734d4b8ea2 0x34263338d0881cf 0x2ba2688c6a31a21 0x33c03b4ae98a02)))) (q (q (q (w 0xa466a4829080ef 0x319a47bc6a311ed 0x25446294c67912e 0x362e389832e98a7) (w 0x33d2651c3a91945 0xe946914cf58e5e 0x363638b84d29a47 0x95a656c4791959)) (q (w 0x11e45e3425786aa 0x2e763f18b9c86ab 0x2d0a5e3c7250ec1 0x11e42d24b4388f2) (w 0x327e01f8c9e8b4b 0x331264dc72d1935 0xea46604cc58e5a 0x1e0e02087829983))) (q (q (w 0x339a4bcc72d12f1 0x1c946b44ce788f2 0x2f4e23c8bd29ad3 0x33da6b5c3a51ad5) (w 0x13fc6424cf7807a 0x34763368d1c990b 0x319259dc4a91675 0x1bd46594c6588f2)) (q (w 0x11fc24186469967 0x12402586469b1f 0x32863078ca09b23 0x32b2073c0f101cd) (w 0x1c146bd4cad874e 0x31961d38c649af7 0x31ea659c3a91965 0x1b40a84c7b8a2e)))))) (q (q (q (q (q (w 0x27d43144d9386be 0x5a45c749f58e26 0x1a6c35c868e9b2b 0x5a40c64d978562) (w 0x366e5268a709b33 0x18341bc837b04d5 0x367639786470c86 0x45a6cfc05b0279)) (q (w 0x45a6d0c7a10f66 0x79c56e411781ba 0x2bfe25a8afe9b47 0x36962c4858117b9) (w 0xd9a6d3c6990c55 0x19dc24f4da98e9e 0x31c26d5c6e10dba 0x9041984dad8436))) (q (q (w 0x298653083a09b5f 0xcb26d8c05b11c5 0x20726d9c7170732 0x15409e4db58146) (w 0xdaa6dcc1cb1b6f 0x36f62ed8dbb8fc2 0xb4a6dfc2311185 0x58c0c44dc18116)) (q (w 0x37162b784cc9b87 0x371e1dd85191a55 0xadc6d44dc98cba 0x373611e8a409b97) (w 0x118e37184630db9 0xca25b6c0c516d9 0x336430f8dcf8436 0x1dfc3e4825a9ba3)))) (q (q (q (w 0x2efe0788bbe84b7 0x28b26e9c0f918b9 0x2b8a516c1690ea2 0x32404a4ae38886) (w 0xa526eac189031a 0x327c09c429580b2 0xf242c484ce9baf 0xb94599838c9bb3)) (q (w 0x1a9635280189bb7 0x1a3a6eec22b1481 0xe3469982f30592 0x36a43a781a9148a) (w 0x645018a310c1e 0x4c5168091010a 0x42c6cf4ddf855a 0x1a7634e86a49b3f))) (q (q (w 0x2e9a352c73f17a1 0x3440a9815b0686 0x6a450082e5016e 0x378e10d861e9bc3) (w 0x379616782cb0d22 0x379e37b86e90671 0x37a6251810b09c5 0x9fe16f82db04fd)) (q (w 0x37ae45b865f12b1 0xb426f6cb55031d 0x377c00a822b11ee 0x23de0068a2d055a) (w 0xf0402e8797192d 0xa0c60e861d1916 0x1bb419b4c9799b2 0x4d41414337867e))))) (q (q (q (q (w 0xbd4548433f866e 0x28b434d80188ddb 0x2a445af82ce9523 0x377c00c8da902c6) (w 0x28b60098a2d055a 0x8ac168846b031d 0x4c1568ddf1402 0x377c5b24a91945a)) (q (w 0x2a465488a2d055a 0x63a5b2cb5f16c9 0xd841954da983d2 0x2dc0b18d0a9bbf) (w 0x342e5488013001a 0x37be6b3837f016d 0x22626f8ca951195 0x7944a38df38aee))) (q (q (w 0x1114223843d03e6 0x251c0c58df29beb 0x120421e85f506c6 0x157c222844708fa) (w 0x37de38784fa9be7 0x379a567c735159d 0x18743f98df985be 0x24fc1dd857918da)) (q (w 0x1d8c56985471482 0x1c84487873f0eb6 0x363c335892f0cbe 0x1cbc6a24dfb929e) (w 0x254c6ffc74d1bfb 0x9ac6c786d31bf6 0x253c34880b504e6 0x1a9c16082ad11ce)))) (q (q (q (w 0x37ee223843d0c26 0x2dac700ca41127d 0x380c37983389c07 0x9143908771128e) (w 0x1cfc7014e059b1e 0x14646a0892e9c0f 0x21ea704c93f09fa 0x13cc0f389430216)) (q (w 0x11fc23e84810be2 0x63c2f683370202 0x1ddc47e83691132 0x111c21e8e07128e) (w 0x1cfc3ad855f088a 0x38144a98d8f048a 0x19b4241847d0dc6 0xaf41618dfb116a))) (q (q (w 0x10f430986a70582 0x239c4a78691088e 0x19946588d8e9bf7 0x190a658c4470d42) (w 0x120c39b847f147a 0x345c5c0880e9c0b 0x17bc0f3853f00fa 0x22644a383db031e)) (q (w 0x10f41b48e031482 0x1114055844708fa 0xb0c16082ad08fe 0x1cfc348875b0abe) (w 0x1f6240838312a6 0x1f4705c36d11f9 0x381433586d30cda 0x1a9c160894b1bf6))))))))) (q (q (q (q (q (q (q (q (w 0x111c21e894f1962 0x24bc54a8e0080fb 0x30846eb4cb18cee 0x6cc0f3894310f6) (w 0x251c64185ef0a5a 0x130410f855f0986 0x1874612875b1c06 0x226449f8d5714aa)) (q (w 0x10f433c83691482 0x1114223847d0902 0x17f431a890f08e6 0x22d439f864f1296) (w 0x382c4a58cb11907 0x2f0a6ebc38312a6 0x243c23984c10986 0xc8c081833c8983))) (q (q (w 0x21ec2608d231bf7 0x11646f981b31bea 0x212c39f86b10eb6 0x309410f82510e56) (w 0xfdc31d8a550c3a 0x252c2fe86350cf2 0xdcc4a9872b0c9e 0xb0c03c88b504a2)) (q (w 0x1a843698dd711ce 0xcc2691c6910582 0x37ce6a28dd78dfa 0x32c464189530e9a) (w 0x1a443698d2311fa 0x1a844a582c100fa 0xda40c788989a47 0xe0c3bc85ed0bbe)))) (q (q (q (w 0x1094194814f06c2 0x187449783b51a82 0x111c23e843d152a 0x23f42fe847f088a) (w 0x252c45a8655127e 0x1bc45ed88989c0b 0x2c7c0fd8b6b031e 0x2ac223843d128e)) (q (w 0x24fc34884450166 0x15ec44c4e0d90f6 0x177c4a9818f16c2 0x10f470687710bda) (w 0x24fc3488445088e 0xed46a0842500e6 0x194454a861d125e 0x17f4348847f08fa))) (q (q (w 0x1a44702893f1296 0xb0c1608a410d42 0x251a702c2bd15ce 0x1dcc3bb89531c0e) (w 0xaf46918ae71c0a 0x1f603e86910582 0xaf644c81ed0be9 0x363a03ec07d119d)) (q (w 0x1d741c64d238cda 0x381e3998d449c0b 0x383633982391a29 0xa26147828915cd) (w 0x32ba147c0dd0679 0x1bfc3a6838d06a2 0x2b9e05a80b306ce 0x1094707ca95125d))))) (q (q (q (q (w 0xca412f828d129e 0x1e45738165101e 0x2904045893f1a9e 0x252c348847f08fa) (w 0xc2c573428d8462 0x2814005802d02e2 0x2cc05582cb051a 0x1a841878231088a)) (q (w 0x22d4467807d0da6 0x2a5426c893e851b 0x19b44a782870512 0x11f43718677125e) (w 0x1a44146830f0906 0x233c350894b116a 0xa261a88328850f 0x86c52a428d8462))) (q (q (w 0x1cfc1c189528617 0x59451f880e89b3 0xb45028d1515ce 0xa1c05586d3053e) (w 0x233c187821b0596 0x1b8a502c07d116a 0xc3c241847d1962 0x1a4452a821b140a)) (q (w 0x1a844a58d23129e 0xa1e45a88cf050e 0x233a502cb511719 0x10f43534ae78d42) (w 0x2dd41984cb1888e 0x24bc1dd861d0bf6 0x2904045893f1aa2 0x9f4026821b0596)))) (q (q (q (w 0x11fc23e84830506 0x2dd66c782451296 0x4fc6a0853910f5 0x31b41dd84c3125e) (w 0x24fc70485790fe6 0x243c10d827b1482 0x2b9c4a5865f0d22 0x11646374d15850e)) (q (w 0x345430f86230bfe 0xe443b287630a8e 0x1b5c3bc8b7505ee 0x22643ae807d121e) (w 0x1d6c223843d06d2 0x252c32f88fd0e36 0xa1c5738cb10e7e 0x1b5e4a78691088a))) (q (q (w 0x251c2fa81b30725 0x1b8c17a82c71c06 0x11f424084830dae 0x1cfc47e875b0abe) (w 0xb1e3488ae71962 0x21ec09d8c21193d 0x109429c8943009a 0x130c4978d410a5a)) (q (w 0x251c49f8e09152a 0x87c1da8e031482 0x29546ab861d0436 0x30943ad82c70bfa) (w 0x11fc239847d0e7e 0x252c32f8691121e 0xb1e1438ae711fa 0x251c3a687711be5)))))) (q (q (q (q (q (w 0x269447346d79c06 0x1c7436b86f309b2 0x9aa36bca550436 0x27fc6c7860d0706) (w 0xb1c4a986d7129e 0x9cc348847f016a 0xb1e1438ae71296 0x269637183130d4d)) (q (w 0x26925baca551295 0x111c23e843d0906 0x345610d8a40934b 0x1cfc5b5893f16ea) (w 0x37741354b75928e 0x2d410d87171846 0x24444a14d2384e6 0x85432187351223))) (q (q (w 0x11fc05a848304d6 0x8566c7871b04e6 0x1cdc32185fb0c3d 0x253c6c78d23042a) (w 0x1cfc5b5893f16ea 0x1ddc4a989470d4e 0x197c16389a50ee6 0x10f42418ae71296)) (q (w 0xa1c348847f088e 0x22c11d82ca842b 0x35ac44c80db101e 0x1d6c2ff85770ac6) (w 0x348c612861f0c46 0x10f44a38b6b127e 0x212c2398445088e 0x5ec09f42c7925e)))) (q (q (q (w 0x7b443d889900b6 0x17d427e81b31bea 0x10f43ad855f0bde 0x1114223847d0902) (w 0x24bc26c82c709b2 0x86c61142c784ce 0x19342fd87010c3e 0x120c3358737058e)) (q (w 0x308a163c64f08fe 0x269652a821b0e2e 0x13644a38b6b127e 0x323c0f6889896eb) (w 0x1d6c49f857b069e 0xb1c4a78b75134a 0x1114223843d09b2 0x21ec260893e858f))) (q (q (w 0x17d450f85330366 0x1ac43ad855f0bde 0x130623e84810e7e 0x1d6c4a3856f1c01) (w 0xdcc4a9873f0982 0x187431d821b043e 0x19e42fe825114aa 0x239c3908273129e)) (q (w 0x1306327894b184a 0x2dac2bd82bd128d 0x111c23e8481087a 0x21ea15ec55f088a) (w 0x13f40d989431b3e 0x17bc2fa85270a6a 0x36f226cc47d0902 0x187c31185ff0772))))) (q (q (q (q (w 0xe3c48784731a2a 0x19ac49786910c9e 0x251c2bb8563042a 0x157c15e893f09b2) (w 0xb1c473873f0eb6 0x1f414386d50da6 0x854335892f0d22 0xaf41b98952857b)) (q (w 0x10f435382c70982 0x1b54369894b088e 0x1a4403e8287042a 0x8ec258880e80fb) (w 0x1c5c52084d70456 0x2d9c3ad893f0abe 0x188c49786ef076a 0x29544a7866b0c3e))) (q (q (w 0xd2c32642bd8c9e 0x250c7038af10e16 0x1c7c4a9894f11ce 0x1c6438d871d0e42) (w 0x21ea163c47f0906 0x17d43c081e701e2 0x251c6368d2b0fea 0xeec28c85790ace)) (q (w 0x2264520893f1c06 0x1cfc3ad83690abe 0x19ac4978dff12a6 0x111c23e8481087a) (w 0x243c4258473088a 0x130632782bd0436 0x253c36b8c8312a5 0x86c10e821f0982)))) (q (q (q (w 0x1b4c1398691057a 0x1f447e894b042a 0x1f65738cb1050e 0x281210ac7171821) (w 0xa1e23f848109fa 0x1b84260c313119d 0x8ec40744d98eee 0x1a944a946d58456)) (q (w 0x9140808ace8daf 0x29c419c833b129e 0x269623f84810906 0x351c64e86a51286) (w 0x212c239805300b2 0x34c2502c73f121e 0x250c39a864d0e02 0x287e23f84830d4a))) (q (q (w 0x12042788db30a85 0x1934387891108fe 0x239c390847f0906 0x2d4c1ef49118b86) (w 0x138426a87890956 0x1674085893f1b72 0x1cd44a18541190a 0x314448886fd0e12)) (q (w 0x10f45028a1f10f6 0x1c84487884b08e6 0x1b841b9895311ce 0x24bc23e807d0906) (w 0x199433585c31732 0x924128824d129e 0x382c47384c1048a 0xdcc36b44c191fa))))))) (q (q (q (q (q (q (w 0x1c0c27d46d791fa 0x244623f84810dfa 0xcda502c35b065a 0x250c5028a1f8202) (w 0x23f470588e70dae 0x281666a82808daf 0x193c487847319ee 0x16c4974ae7820e)) (q (w 0xb6c4a782830cd6 0x1d8c4d28ae70d62 0xcdc08089431222 0x254c39f86d710f6) (w 0x382c473872106e6 0xcdc085864f11fa 0x239c26086d710f6 0x13644a344c19c16))) (q (q (w 0x1f423e84830982 0x86c03c44c191fa 0x1e226cc3bb13ca 0xd6458e46d78462) (w 0x238411282cc934b 0x213c05980ab101e 0x2b9e1198dc0844b 0x23f426c89a5127d)) (q (w 0x252c4a7892f116a 0x22d4339866d0cee 0x100402e44c18982 0xfb410f861b0506) (w 0x31c416f87d90f26 0x1a4c1aa87f51aae 0x171c2e48b610d2a 0x2b4c5e887630b32)))) (q (q (q (w 0x243c4258473039a 0xbd41c9873f0e36 0x2bc6488833089b3 0x22d426c81cf0725) (w 0x136617a88cf061e 0xc7c5a9c98d0661 0x19cc33886650e2a 0x2d405584d91296)) (q (w 0xcda26cc64f071e 0x22d44738b7584a2 0x19dc1438101129e 0x2e345cd84f30cd6) (w 0x1b8426c84fd1732 0x1204241875d0ef2 0xe3c03e847f08fa 0x307a143c5c30982))) (q (q (w 0x253c26cc33104a2 0x35146fe88e70dfa 0x233a5ccc74d0706 0x2e6445a8b9b861e) (w 0x2e6632782f50db2 0xca40c4835d03f5 0x2c6c045822502ca 0x22641188a4105a6)) (q (w 0x111c21e8369119e 0x1f422280b30156 0x254c5cc85c3071e 0x6240a08360844b) (w 0x594194870301da 0xb3404588e10662 0x213c05980ab05a6 0x307e15f83669823))))) (q (q (q (q (w 0x8ec40781651ade 0x612608cc110456 0x3b41b38141057e 0xd8440784b102ca) (w 0x29046ee832d0476 0xe0c6088b1b0e2e 0xda4467874d1132 0xe3c2228447087a)) (q (w 0xa1c4a98b99044a 0x896260807d0b86 0x1c6c163877112a5 0x6142f3818c850f) (w 0xaee15d82bf0dc2 0x1bfc407816506ce 0xca4196823b0456 0xb1e03e847d0906))) (q (q (w 0x1f423e84830575 0x2c6e1a180ec8577 0x59415d83670e1a 0xb1c11d822b101e) (w 0x2c6e0b28b1a8577 0xb4c0d982f50725 0xd9c470808b030a 0x213e42780b30156)) (q (w 0x864168808b101d 0x2c6c427834106c6 0xcc438086ff0e06 0x2264163807d0576) (w 0x111c21e8369119e 0x8944a384c1088a 0x24bc4dd8cda901f 0x16ac33b835d09b6)))) (q (q (q (w 0x31405e880d116a 0x31bc4ea878705f2 0x1d943b1867d05b6 0xbd4370877112a6) (w 0x212c239847d0906 0xa1c327807d121e 0x325445a484f928e 0x2ec0e4887b06ba)) (q (w 0x212c23987f313aa 0x74a5ccc393121e 0x2e6404c82df1936 0x1e1c3dd880d0b56) (w 0x1d943b1867d0efa 0x16ae1c9890f08e6 0x1bf44a784d91169 0x1b846a28dfd061e))) (q (q (w 0x16ac4a987710e9a 0x1f423e8483109e 0x226416382870c9e 0x251c2238445087a) (w 0x37f459888b489b3 0x21ec3b8874d06ba 0x64c0dc8953066e 0x1f4417d45ab966a)) (q (w 0x31bc19b877d04a2 0x1d943b1819b0cfa 0xbd4370877112a6 0x27404b85ab0726) (w 0x11cc23e848309b2 0xb1c143807d121e 0x111c222843d1132 0x169c3b244d9928e)))))) (q (q (q (q (q (w 0xbd4370877112a6 0x11f424185ab0726 0x260c49f45a780fa 0x24bc520887b0a4a) (w 0x19dc118835d1296 0x2dd435a45ab8ce6 0x28c279881d0202 0x22d41b082f90a5e)) (q (w 0x152416d89430b56 0x254c3b287630b46 0x120c17a86e10ee2 0x11fc239847d0902) (w 0x10e41c7807d1096 0xda444c82c70b4e 0x239c2238445087a 0x8944a38287101e))) (q (q (w 0x2ecc32644398982 0x9444a787350b4f 0x13cc0808337048a 0x11fc24084830a5e) (w 0x14e437e8b528f77 0x1d3427c8d451bfa 0x250c2d189530ee2 0x16ac45a83610f76)) (q (w 0x1eee473838f0a92 0xd8419885391319 0x35146fe830f0dfa 0x1dc43a686e109f2) (w 0x6cc3dd8ad312a6 0x11f424184390726 0x2264163838f00fa 0x1304143880f06d2)))) (q (q (q (w 0x251c2238445087a 0x1a5426c4439844a 0x2a844a5875b0872 0x89440788e706d2) (w 0x1b642fa44398982 0x12041b08c1103ce 0x1366163807d08fa 0x19b433b8e0f129d)) (q (w 0xcc449f86ff09b2 0x2a844a5838f1482 0xaf410d87590abe 0x2264550894b0eb2) (w 0x8944a3880f06d2 0x111c222843d0982 0x1dc46fe8af2857b 0x1bc439f85ab12a6))) (q (q (w 0xb1c21c86f30e7a 0xda444c88cf057a 0x10f41128947101e 0x8962608445088e) (w 0x1de215ec3530659 0x233c18984398706 0x196466a827c8983 0x1bf4397894f04a2)) (q (w 0x239c18788b505ea 0x186c1288c9689b3 0x190c2b78b09129e 0xcc45208701127e) (w 0x11fc23984830436 0x2a844a5865f121e 0x253c1228d8e89f3 0x16ae32f8a6d04fa))))) (q (q (q (q (w 0x1c0c488814909e1 0x13e419883291286 0x2a844a585ab0436 0x11fc2408393039e) (w 0xc3c45a812f05ea 0x24fa27cc31311fa 0x13f45c685151372 0xc4c3bc84d909f2)) (q (w 0x239c4a3847f0902 0x120c36f86db0982 0x233c112807d08fa 0x1f45cd86de8983) (w 0xb1a26cc48308fa 0x10f41b4889906a6 0x2d418f8445088e 0x1ddc47e80ab0dbe))) (q (q (w 0x120c23e807d0db6 0x1ddc3b884d9071a 0x1b6c05a80b30982 0x120c23e807d044a) (w 0xeec5a3894a8167 0x253c1f38403076a 0x198c14182451b1e 0x1e1419240b580b6)) (q (w 0x2952260c90f1096 0x2efc09d875904ea 0x92c26080df01ca 0x109406f89a289b3) (w 0xa0c10e804d0982 0x17f437d84d904fa 0x11fc23e8659186a 0x253c1a08d8e8983)))) (q (q (q (w 0x24bc550894b0982 0x1cfc17a84a3016a 0xc3c45a877112a6 0x37da05ac333050e) (w 0x120c6c78643068e 0xd1e39c847f0902 0x11fc68b86d515e1 0x1c0c19844c18902)) (q (w 0x1e7227cc6d509b3 0x7244d98c3119de 0x16c53b813d166a 0x13e4278852d125e) (w 0x253c6ab84c10202 0x250c39c8d17068e 0x11fc2398481016a 0x1cfc17a890f1096))) (q (q (w 0xc3c45a877112a6 0x226416382870dbe 0x1b6c3bb88fd06d2 0x111c241847d00fa) (w 0x290205ac43d088a 0xd8405a893f0576 0x10f41b48899058e 0x2cc43d8445088e)) (q (w 0xc3c36d877711fa 0x11f424182250dbe 0xc403a40b580fa 0x149449789fd0842) (w 0x2ac18780b509fa 0x120c11286df08fe 0x2cc43d807d08fa 0x32f447e4031919e)))))))) (q (q (q (q (q (q (q (w 0x251c43d82f50626 0x89436f8031119e 0x2cc241847d00fa 0x1f6109826a8063) (w 0x904055c4b10761 0x1e4c02e40b3845e 0x84e0bb8c00816b 0x8960bd81770b99)) (q (w 0x632143c7830679 0xf9c26f42bb8116 0x1c3e28220858f 0xd1e11b8328800f) (w 0xfa221ec78b0fdd 0x11542e744458fb2 0x9dc09e44478b9a 0x15fc2598d9488ab))) (q (q (w 0x11f6294897288e7 0x11fe305874f1b2d 0x37b21ebc3d709a1 0x294427a44818122) (w 0xb2c155838c8907 0xf346a644c18346 0x10f41f643cd80d6 0x13e60188988887b)) (q (w 0x280a05bc031016d 0xc452245ab8062 0x1b660188a188dab 0x292a3ddc0311369) (w 0xc418447c58062 0xa4601882908613 0x2bea407c03116bd 0xc450e484b8062)))) (q (q (q (w 0x21ee0188a30909f 0x28021c4c0310711 0xc41ba48b58062 0x66018801886eb) (w 0xc02467c0311665 0xc400b43018062 0x3e018800e802f 0x29721bbc03106ed)) (q (w 0xc40ec48e78062 0x23f60188d1c83b3 0x29623fdc0310ff5 0xc4693490f8062) (w 0x24be0188d2e9223 0x376a49fc03114c1 0xc46f049438062 0x1a76018869c928f))) (q (q (w 0x95a182c0310609 0xc447b42578062 0x252e0188a2c91ef 0x2a424a7c03116c9) (w 0xc468549538062 0xc60188dee9307 0x16b223ec4ad08f9 0x191a4c4c5d10a8e)) (q (w 0x13424d1c6bf0682 0x1afc32249b58abe 0x2806106826a93fb 0x13da501c54f0edd) (w 0x204a50cc0470096 0x1d343884a1d8032 0x27fe33589fe945b 0x108a518c1010279))))) (q (q (q (q (w 0x1afc6834a45809a 0xf5e2c483d69497 0xfbc35f866b1b39 0x64007882c94b3) (w 0x641d64a5d802e 0xf542278a61802e 0x12342e54a9187b2 0x198c32f893695e3)) (q (w 0x3c00c801a95e7 0x6441a4afb802e 0x17da598c00f002e 0x14a46ec4b338a5a) (w 0x3240fd4b47895a 0x2d4e0c4818d0342 0x2d7e269840b09ad 0x2d9600880091059))) (q (q (w 0x2e36362860b0c99 0x19b45ccc6bf0c8d 0x2ece28e8c4a9737 0x3006484872711b9) (w 0x2da608c1e302b5 0x1bc6084c3180de 0x255428389309823 0x13fc28989328a0f)) (q (w 0x2e1454845078a0e 0x8a612e82289897 0x1b72641c2670c91 0x269a06bc6db01ae) (w 0x26124d3c31503c6 0x3c497498591ce 0x32162c08a90925f 0x3c00b80191045)))) (q (q (q (w 0x32c60f180b6992f 0x1dba66dc01710e9 0x340a2ddc74b0b76 0x12142034d038cda) (w 0x7bc0ee80b69a17 0xf6411f89269a3b 0x249e232858a847f 0x1b52691c7a50809)) (q (w 0x161c5984d27934e 0x1d2c00c4d2f8afe 0xfb42014d418e92 0x3c00c8cda9a8b) (w 0x3536043818e99b7 0x320a6a7c16501d9 0x120c0764c838c1a 0x2082241c4b5024e))) (q (q (w 0x236c6a8c22b0476 0x3b45288d169b1f 0xa426cbc4b5024e 0x36ce0a68d9f83c6) (w 0x46c0b280ed130e 0x50e0a18d9e9b83 0x376639b8d490da9 0xd346b381471309)) (q (w 0xd5c13287371bb7 0x1dee3bd87a69bc3 0x13123d3c1bd0b99 0x2cfc5444ded877a) (w 0x1cdc69b4def8776 0x37ce1d784fa9a6f 0x17246facc6f0725 0x37fe04588409bfb)))))) (q (q (q (q (q (w 0x3ec700c21d0f01 0x15c45468def01e6 0xfac2298caa951b 0x2c242e587450e8e) (w 0x32ae2ce8bd11ad2 0xfc0218ae510a9 0xe9c6b489189c07 0x4400488349c0f)) (q (w 0x38264a989a70daa 0x334a5e7c477179d 0x1fb43e64e0b8b3a 0x1fb60e28d708f9b) (w 0x1aa469d87010579 0x48c58e853b1a1e 0x35c639b8353194a 0x46c1a98d8f0651))) (q (q (w 0x35c66b88737194a 0x63c21f84490b15 0x1b546e080c700c2 0xd4c0a181511a92) (w 0x48c2958e0f8e6e 0x14ea708cd7104ce 0x38441a98e13963a 0x20d411d88d29c23)) (q (w 0x99c1a58e0e9c2b 0x35c66b88e110a6e 0x383e410823b11b5 0x370400d823b11a9) (w 0x37ba708c3530652 0x22544508e178ade 0x1c5457983691136 0x386e1b488889c33)))) (q (q (q (w 0xaf4194821b1c32 0xda444f4e1986a6 0x35c427e8e191c3b 0x229270cc5310a56) (w 0x15bc6554e1f86d2 0xda4703889b113a 0x13f438b853b07ee 0x2092710cd0f08f6)) (q (w 0x388415e4e2386d2 0x38666b88e190c6a 0xaf2710c59d149d 0x386470f4e258e2e) (w 0x8ec00d4e199ae2 0x3872714c22b1c4f 0x241270ccd711c32 0xca46ba821b1bde))) (q (q (w 0x14c447f88f90cc6 0x240c1a984fd0a56 0x38b635289009c57 0x223c45585771c56) (w 0x386448189091ae2 0x8bc12088449ae3 0x35c41328dda9c33 0x35c639b83531a92)) (q (w 0x440b28b17016d 0x30c60228c30962f 0x111c2e782f917c5 0x1ecc0894ddb8726) (w 0x73c66687a11806 0xf9c3f94c03837a 0xe4c2238ddb05ee 0x1ac4601844788ee))))) (q (q (q (q (w 0x2f443b387450e8e 0x11dc1d384a30b3a 0xfc02184e49807 0x38ae0eb81849bb7) (w 0xd32717c2b10d1d 0x203c1694e3197b2 0x13ec52883669c67 0x83419586ff0e06)) (q (w 0xfcc1778d8504da 0xd4c0918531194a 0x370470a832884db 0xda444e88d312a6) (w 0x12ec1a98d7104da 0x38d61b4889c9b0b 0x361471bc6fd0579 0x1ce41364d858d4a))) (q (q (w 0x38944aa426d9ae2 0x36163528d8504da 0xcb44a986fd1c21 0xd4c46a8369113e) (w 0x2c744ab4e118976 0x36166c283531c22 0x24025eccbd91949 0x240c39f826d1452)) (q (w 0x37046a8426d9b0a 0xe7c1a9832911b6 0x242425d8e1f06a6 0x2c744ae4a2984da) (w 0x9b41a98a291aa3 0xec46b280b684db 0xbbc0a8806700da 0xd340a18d9704ba)))) (q (q (q (w 0x48c39c83571a92 0x1bbc3af863a8287 0x355c35583548ebf 0x2c4427d4a298ec6) (w 0x32c26b2c4a10de2 0x78c0a84cb183ae 0xec44864d8580da 0x137c3788764921b)) (q (w 0x384647c8dc187ce 0x357271cca4f1201 0x165427d8d170e06 0x14c46a483f315a6) (w 0x9b41ab8d710e72 0x384e1ab8e129abb 0x36ca71dcd5d04da 0x36ce19681510dfa))) (q (q (w 0x1a944aa81c71139 0x14dc1ab84fd1b66 0x36cc71a4e3d80e6 0x38f42ce807306ae) (w 0x357671d826d1aba 0xca411382371069 0x89c11b88409c77 0x388671d8e210652)) (q (w 0x14dc7104e3d86ae 0x48c08d83571c26 0x35761368d5d0202 0x384e11c8715065d) (w 0x359426283bb120a 0x23e40a1888f0ae2 0x14ac29888ff07e6 0x9b41ab84fd0e72))))))) (q (q (q (q (q (q (w 0x13f47084e219ae2 0x1cc6d94e119202 0x35544474e3f86ae 0x13f40a881b31c7e) (w 0x23fc039859d06ae 0x24042ce8e110a6e 0x35c4483826d1c42 0x8dc4224d559aba)) (q (w 0x23fc38b832f044e 0x46c480859d1c72 0x35746aa81010246 0x6a6aac26d06ae) (w 0x1ce45058d97068e 0x8c446a434786ae 0x14ec38b832f1abb 0xd1e1ab83f3068e))) (q (q (w 0x384611382370035 0x216c45a86770549 0x1cc1ab81511aba 0x35546b8826d068e) (w 0x19dc47382a4868f 0xcbc38b853b1abb 0x46c08f81471c22 0x355442d83470246)) (q (w 0xcba1a3c26d06ae 0x345c27d8d530e06 0x50c45281c70b2a 0x14ac298895d07e6) (w 0xd5c27e87390246 0x374271414392d6 0x8c446d4d558956 0x384629d8717065e)))) (q (q (q (w 0x1cc70f83571b65 0x35c448481431c22 0x36ce1a3826d06ae 0x46c08f8d531ab9) (w 0x384403988671b66 0xd5c6b889090286 0x30520a1c26d068e 0x12142e8426d8b32)) (q (w 0x5540678290868f 0x1ce40918d5d82ae 0x38c408d88349ae3 0x234c37e823b0456) (w 0x18d459082bd0652 0x1a944aa4db39ae2 0xd4c0a18db29c23 0x38861b4889a9b67))) (q (q (w 0x38c61e786710841 0x2d0a71cc3531ae1 0x1a4c3b280b70172 0x259c1bf8a550d2a) (w 0x247419687150702 0x1cfc1a9885b10b2 0x1cfc6ab83290436 0x36cc71c895f06a6)) (q (w 0x58c7154db38286 0x24cc70488d29c57 0x25842b7865f1bde 0x1c544aa89750436) (w 0x22741968b1d0652 0xd4c6b886a506a6 0x22e2704c14306d2 0x38241a98d710d4a))))) (q (q (q (q (w 0xda44514e098286 0x12e62ad84b89c7f 0x382471c8b211201 0x367c0aa4e098286) (w 0x8ec115801b0236 0x38741a988d50652 0x38244b489030e6e 0x1fea6cfc1431b66)) (q (w 0x126c21447fb8246 0x38261228ca49b67 0xa42720c11b02ad 0x282408d815901aa) (w 0x8a4214842707a6 0x390e03983570cea 0x55a6d9c6771b65 0xd5c6b84e45808a))) (q (q (w 0x38f60808e3c9c8f 0x39261ab8e4102ae 0x3482725c10102ad 0x239c18d811f0522) (w 0xd5c7094d2186ae 0xfcc3fd8e489c27 0x2b92724c1431b3e 0x257c4ba83e71c96)) (q (w 0x39244b48957126a 0x50c6cf83570ff6 0xd5c1964e4987e6 0x367c7248e4b8dfa) (w 0x27dc11b82a49c93 0x390c1ab86771a42 0xd5c6a48e4707ea 0x348672481431b3e)))) (q (q (q (w 0x8a41e980490759 0x109c4fb835713b2 0x360433b83571c82 0x348437e873907ea) (w 0x50c6cf83571c92 0x356c1d684d48453 0xcbc6c08047044e 0x26121e9c71702ae)) (q (w 0x1cdc1328d491ace 0x50c72083d30452 0x38ea114cd9f06ae 0x38f450543d386ae) (w 0x141c1ab8dc11026 0x97401844278b3a 0xf4c1ab8427105a 0x1cc0368067008a))) (q (q (w 0x19441f38b7084bb 0x24d44af896712ea 0x384c12e896912ae 0x1cc1f987fb009a) (w 0x9760a18d9f0452 0x97408d829102a9 0x8a403683570286 0x9766cf8e4b1b3e)) (q (w 0x89c11c80ab1ab1 0x19c0228717065e 0x994018406780e6 0x19c12e80ab8e6e) (w 0x50c114804500da 0x24ea033cd9f06ae 0x3822114c4850846 0x86c6c782810236)))))) (q (q (q (q (q (w 0xd4c15e86fd0652 0xf941fc822884bb 0x4040d984e30ba2 0x8a61da815702b6) (w 0x97438a865f12dd 0x2c24114804d057a 0x38e44b284a30ade 0x14540a188c106a6)) (q (w 0x2c2212ec06712d6 0x15bc25185150452 0x25ac723896506ae 0x8a6033814304ba) (w 0x2dc13088b50535 0x56c68f8d5303c6 0x9861ab88671c82 0x44c07e87a30f5d))) (q (q (w 0x13140cd80dd0052 0xf9c27184df098e 0x2ac4b841138946 0x1cc49d81130157) (w 0x25942b7826100da 0xccc09781731ae2 0x9861ab851510ce 0x25941f38b2d15c9)) (q (w 0x24ec05585151ae2 0x8a4036807300ee 0x50c12e835704c2 0x1de033896b10ce) (w 0x2572055c41907e5 0x19e712806700ee 0x1de6ac803709a9 0x206c0a1c4b51a9d)))) (q (q (q (w 0x1c541988241045e 0x12d46b180ec8453 0x904117881904bb 0x98638a8aa10662) (w 0xeec14dc56f0989 0x30721e9c8e911de 0x32741fcc7a105f2 0x168408a87af0f66)) (q (w 0xfc23d86b1074e 0x379c31e8323149a 0x9445388b751302 0x196c6b283d30833) (w 0xfdc1f98067025e 0xeec6b2829a87a7 0xf4c45b88bd0537 0x9861fb83f304c2))) (q (q (w 0x10641e9cd4f10a5 0x8a4120822f0cb6 0x23a45ea88ee8453 0x22f2213c65b0832) (w 0x8a421388b717aa 0x1bf438483310436 0x8a6033812f04c2 0x98638a8e190661)) (q (w 0x1c0c213cb7309f5 0x279410d83310dfa 0x50c13089050776 0xfdc1f9822911fe) (w 0x904117881a8453 0xfdc114853a8a0f 0x1062114c14909fa 0x1e8e47188b11366))))) (q (q (q (q (w 0x22e43fdc6590831 0x4bc3d1853111d6 0x23e429889008f47 0x8a603382290f46) (w 0x90411781431059 0x385a3d1c7150662 0xa6c37e83310436 0x24e44d987a312da)) (q (w 0x258c4ad853107e6 0x8a60a484fd0452 0x29c42708c0311d1 0x2f446b48a4d0de2) (w 0x1d9a14dc59d1bb6 0x1bcc19c8e0b0c6e 0x4bc14d47a39922 0x1e8c45b498589fa))) (q (q (w 0x26124fbc59d1152 0x13f411489f700ce 0x366c455498580ce 0x1674033898511ba) (w 0x9343f949858452 0x15b43b383391417 0x32ac37987450e8e 0x22fc4ad88f11922)) (q (w 0xfdc4c28925129a 0x8a426d859d0a76 0x214a114c4fd00ce 0x90411783d3096a) (w 0x1e721e9c7150662 0x1f5c1c98c7105f2 0x17fc2b685c70ec6 0xeec3108def0dde)))) (q (q (q (w 0x1d8a4c2c5a10b32 0x1a4c34a84011bfa 0xf9439f856f16c2 0x86c198870309f6) (w 0x2b4c2ca8599130a 0x198c47288df106e 0x238c1e988ef0776 0x23ac47485310e6a)) (q (w 0xf4e31a814909fa 0x1c4412284e71671 0x1d9c39e83390d52 0x1cd43028c91149a) (w 0x2ce402483b089cf 0x2cb639a825d09f6 0x1aa45968143075d 0x139c2ca873f0ec6))) (w 0x90411788d30292 0x139e38a8aa10662 0x596c06707a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19948751929819157265170436),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(24,9076626847212990759046),(46,9740205143287027277828),(47,9740205152083120300036),(51,9371954901326381654134),(58,756688309946753156),(59,73752887684684622807498917),(60,12953395364),(61,900812294652502148),(62,819750801170038951),(81,14942214005766452543494),(85,128108541304969),(89,1031441426817523846),(90,14647039066893768007684),(91,95668115996806),(93,4362215433),(107,1153052362330144913),(115,382836206641291283),(137,19608202253824252054042628058886930456),(138,10256777031044749778962),(139,10256777044239291965461),(140,117108659921043),(148,819742003801809042),(149,963870386419859607),(150,963870386419851410),(161,118208037306515),(207,73752740128746430969446552),(227,3579091737048842248221),(234,1947304459941199242945950717706246),(236,869290396399935622),(257,95042092008905096180214940642416841966230317176061958),(261,29620711947609596695445539),(265,396363501955981341),(266,14295769271),(273,148380726074083323128878091581093799051268),(274,436900846807261205),(276,23203903383254975219037563301466197760992475005025),(282,1044961020786090153),(287,8707894651364685750405),(299,8523301091694068703366),(300,10847144907794660253730),(301,2068969203979851894350259825983492),(302,76775866352537745012998291),(304,125906967478336),(305,134705677983913),(309,819750800968704162),(310,4685909893919766388768),(311,1035927981531660455),(312,1035927981531652258),(319,4095645584566042001416),(323,160626238498417080042890779954383341879300),(324,12282306724),(326,12282339497),(327,4353679326865300561939),(328,9076626847212655263888),(330,31435650374687562276347921),(332,1098999269787607241),(333,288589689662018128499502642090539156316184),(343,1058442681066487971),(349,990887036314665093),(350,16376062105),(355,35667112131297494145056841),(371,77380624464303882124443856),(384,869292046472691846),(386,869292046204256390),(388,106114751643782),(389,90716957892709),(395,1112518865903722660),(402,1801469541184978962),(411,3691298838),(415,31434100668023791245598745),(419,941305654609117216),(426,2576128492272046993798200480104454),(442,106115154182278),(443,1153027619761160326),(452,140200014643334),(463,2023608),(465,89070240825411),(470,887298196832829572),(471,109412279795844),(472,950348591616016516),(473,1022406185653944452),(482,11953868503918762827780),(483,11953940561512800755716),(486,574474001664461018863875989637),(489,172874545630487680551503518738962164785223143348682793),(491,972894631258988677),(493,1026937276964864197),(494,604184865318429938479321612420),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(500,179226167279687),(501,179227241021511),(502,179227241136199),(504,14362935495),(505,15436677319),(506,15436792007),(508,66629662852455980773400603277773553669),(524,21103888014941431969727832343294844952),(531,74356870952116172817948790),(540,141302278127799),(541,14942340130748496445506),(542,252565762539074205341745987588),(543,923326993851793540),(546,218258830065735),(547,1237835654360820280514395700397278791760945184),(548,986377388634980484),(549,1058434982672908420),(551,128657491853447),(554,26598175997110092726214678),(561,1153052362061488304),(569,1013431976647647389),(574,1031445275377049801),(575,15772475565),(576,7563957798874498990237),(577,76775866352538295909933203),(582,1513254010118275088),(583,1513262256791060496),(591,1008921229187940496),(604,963886882651070610),(608,628931575111722253332597973132),(616,120960776315076),(620,1728676),(627,2832509099174119262531606876789025770144710711),(633,999917878962077846),(636,1013405584475791494),(643,1031416684718735400),(656,3578997135614587117588),(677,1270067323734286354),(680,9076793500193768792262),(690,4685909893919765954589),(710,123160135106716),(713,1099004218328064201),(722,8032096675049588280127517135863814),(723,609138438938069845619039060134),(725,12953190534),(726,12913288357382577635358),(733,9445881518900173824215),(734,1008928926708973726),(735,1144037465621479582),(736,1144036915530088606),(748,1098997070764351684),(749,15053020595190753755202),(769,4353900032386247475235),(776,1053968771944571042),(790,1062977070777794724),(793,553993337607725124),(803,1071984270166769830),(805,8781690628810659405990),(832,499958389490360388),(833,436897547735506969),(846,1067479020399337635),(850,8523620439),(857,1648386740300103782),(858,1648378493627318318),(859,1648386740300103726),(867,1144045712696983726),(874,12282101894),(875,12953428137),(876,1125988427864604806),(886,797228950245154852),(899,135805525647535),(943,38387933203288546393972774),(947,8523726942),(948,3837319124235667931153),(957,10219793473103403728900),(958,14352044320389790793794),(959,14499438098204019703812),(960,14647012050793696116740),(961,1582191373794258791636246970105860),(962,14794586003383372529668),(963,14794766178158820032578),(964,14610172612439680614406),(965,15089733908562725355524),(966,15089787958356128956422),(969,3252489),(970,3318025),(971,3350793),(972,3219725),(973,14351918195407746891782),(974,14462598659850004201478),(975,3187039),(976,14794640053176776130566),(977,2576158204646452440399927331954743),(978,3763523139640452431888),(979,3579091739248066830367),(980,3219773),(981,3252501),(984,3252503),(986,3350807),(987,3219739),(988,3350811),(989,1013405584475758726),(992,3318049),(994,824253850101850246),(995,3350821),(997,3252519),(998,2679079),(1003,14499618272979467206722),(1004,3252551),(1008,3350845),(1009,89070240825351),(1011,3252549),(1013,3285357),(1014,3579091737048036646929),(1016,32947139744651717431099458),(1017,33551602663466231138893870),(1018,14610298737421724516418),(1019,3246955742287815188500),(1020,3285359),(1021,2576158204646452404358483781427224),(1025,3318097),(1027,89070240825423),(1028,14462679751585358856222),(1031,97318390186118),(1032,990887036516016273),(1033,900808995714924616),(1036,94568872820868),(1037,756693807639068712),(1040,1144003375592931454),(1041,1026909785281298532),(1042,729668911339962396),(1046,1035916984536039526),(1050,963859390498111574),(1056,954852191243370580),(1058,864780198695960640),(1061,1144020417888829534),(1063,140200685731974),(1065,819744202422255670),(1082,729666712316706840),(1085,17113940102),(1097,423386199433338905),(1100,1053962173263609884),(1111,16778535071),(1114,11879587974),(1124,8043699256026075586624),(1127,106114751766662),(1136,52292351196454935610835076),(1139,97318121750662),(1147,95118695833700),(1150,69823435900436328175698054),(1158,73752592523240602730545284),(1159,633902378359527612239668691078),(1160,9408879919619665952902),(1161,1053962173800874068),(1163,8043735291420164317268),(1165,986377389238960260),(1167,138003206545613),(1169,14832853162),(1171,1008927827197329605),(1173,4501537037571811065906),(1175,631420150498008126055739801686),(1183,9445881489759491326086),(1185,9371765741895023837318),(1187,7969957307479965769862),(1189,112161797202077),(1191,7563944286425543966854),(1193,11611168925),(1209,8449599696438547857609),(1210,123159665344601),(1211,64876756525078),(1212,423386749323370518),(1213,436897548205482015),(1214,3579060208551909056537),(1215,64877830266918),(1216,495453140528062505),(1217,783715956098834576),(1218,778596042343679486205485981244397623214440116710046728198),(1219,8265096224152097104026),(1220,7099155351487940967603626408411166),(1221,1062946280693784716),(1222,1049465170437709989),(1223,71335220575939347229286540),(1224,23575861470592067547824134),(1225,9445804950009054306449),(1226,2150158270771006118228631549427716),(1227,9866318133053364789085897089490891231131871526916),(1228,7748326146122650673202),(1229,77077212341178725563400278),(1230,1026915284316102803),(1231,9445746397716004733073),(1232,127558718603437),(1233,9408884439712303358135),(1234,14295769257),(1235,905318643394617489),(1236,436900846807285789),(1237,8707655931444088512657),(1238,4058752127205888016406),(1239,396363501955948564),(1240,47834460299284),(1241,126457260343401),(1242,118761551593565),(1243,1098999269854716051),(1244,9076798002144061595846),(1245,117661167190105),(1246,8634089657919538003996),(1247,35667370430758769427669033),(1248,9224371956933029675167),(1249,9076798002144061595798),(1250,4685909894469522219040),(1251,100065961246871),(1252,9076770979996407218326),(1253,115459056885783),(1254,9003024536647971258525),(1255,1098997070630109253),(1256,1098997070764351557),(1257,2150173131189928875084353894891550),(1258,2150158270771006118235229424582662),(1259,1004422574141300882),(1260,1031434826929193113),(1261,101715093749800),(1262,436895897662758932),(1263,117108324352147),(1264,954858789118541908),(1265,9003033546046450606276),(1266,56631627382820),(1267,8560302678878136615048),(1268,125355668316260),(1269,11879653440),(1270,869289847181066376),(1271,9408839395470833500310),(1272,391859901389021204),(1273,47834460618772),(1274,8707908163813036957892),(1275,35228233702834376184524107828859428904),(1276,1098999270056067285),(1277,9408965511654636404899),(1278,9408947490659057287334),(1279,1148544913740734662),(1280,819750800968704165),(1281,77380661420849021799080155),(1282,1098935486434820104),(1283,62870636635070970534658181),(1284,574469467638996418572978274436),(1285,2251609940124593074092594436579367),(1286,8412580045369423429668),(1287,8486529200179114410020),(1288,8523368657784919367830),(1289,1044936280230928520),(1290,16375980195),(1291,9003074085041173471428),(1292,1108004270019068039),(1293,1062946280693858467),(1294,70730204146716229030150216),(1295,10133889062),(1296,124809335472341),(1297,7859218286896569565320),(1298,1022374296796299300),(1299,50583374045204),(1300,21103969179242167676440714274173747206),(1301,1013420427614150680),(1302,1148553161286107346),(1303,7563957798874499023005),(1304,680091924392255496),(1305,134155788026025),(1306,1099008615502201037),(1307,9003074085041038721187),(1308,117108525678739),(1309,3246874668697624141832),(1310,1859748),(1311,93469629776035),(1312,1745060),(1313,8523395679382683590806),(1314,7969930299079227113481),(1315,9076798002144061079635),(1316,553999935549767716),(1317,1148555359436939479),(1318,8523595827),(1319,51682885672982),(1320,139653010940059),(1321,5571448183400665071686),(1322,59380540940324),(1323,1076457628526428294),(1324,9408879927316784357544),(1325,1099007517265797316),(1326,1053968771273293926),(1327,1108014716520554694),(1328,8634058123378244501636),(1329,74357129233564152391524505),(1330,1040457422299799716),(1331,1004400035360940166),(1332,995382389537726610),(1333,3800358072196287201288),(1334,3800484172986323378212),(1335,64874877435911),(1336,56628540227625),(1337,1040457422434017446),(1338,9076766459352336089241),(1339,328785314464317460),(1340,9261256435132012273865),(1341,35667149065323534627561513),(1342,8707786537483153735837),(1343,6161744002556537618502),(1344,6161744002556537643078),(1345,3136275277845557878804),(1346,3578997135614385790996),(1347,3726656682439263985684),(1348,3726679202636424093716),(1349,31435797948646748888268820),(1350,540385680683159040822131009498866275033094),(1351,3579051192003785310228),(1352,1053968221517553861),(1353,7969961829224420925593),(1354,486445391383535689),(1355,414379550068875332),(1356,17047142519),(1357,9076843046387409543207),(1358,3579051196402905620505),(1359,1099008066954502308),(1360,1876141),(1361,134153371984036),(1362,15369511081),(1363,414379000178352148),(1364,118207836004499),(1365,4353927054535982620742),(1366,70125113957525223174881433),(1367,3247018800379179769876),(1368,3579082729849251667993),(1369,4353895527688249614374),(1370,47832447205401),(1371,35667149065323534627446819),(1372,9076766473646993752159),(1373,1107986675685048359),(1374,1582191373794443236556237485244420),(1375,553993337607725076),(1376,436897548071485460),(1377,16577396900),(1378,3726638666391285735444),(1379,454911396825079828),(1380,792729753295814796),(1381,1876132),(1382,990887036314656913),(1383,71939609662749817773015190),(1384,9039904513445946638473),(1385,8523792478),(1386,7248511027),(1387,4353868500592994476102),(1388,1148552610657673382),(1389,905324691513983121),(1390,120957017759891),(1391,131403183644834),(1392,140203236565190),(1393,129207650459860),(1394,4353827965997123420182),(1395,8707655931444424056965),(1396,3800421139085892444185),(1397,65289927187904618030112904),(1398,109962438172777),(1399,633895425966095133300089233584),(1400,831925026319303464896424378384),(1401,125357748199465),(1402,8560284664479895593158),(1403,131400163344502),(1404,3732359554130909325815017267413062),(1405,1053965472738410592),(1406,1062975419295539364),(1407,9076798002144061104275),(1408,3837377677628765667349),(1409,486442091976237076),(1410,115459392487571),(1411,3691397142),(1412,50583374045252),(1413,9445602257235738886297),(1414,995415378645057565),(1415,9445881510651823202480),(1416,122604070322294),(1417,1153052360249286801),(1418,1013416031379890336),(1419,6420246148357993767059),(1420,14362787959),(1421,945857638855581843),(1422,1745080),(1423,1067476271821963476),(1424,69826908004439),(1425,87971601817740),(1426,123155503587413),(1427,15905800284),(1428,292185285143130409415026720791),(1429,69218936178207302151905319),(1430,12756486923564102810035230607957655944899746612381523290628137),(1431,8523395679932774949014),(1432,1053962173935091798),(1433,77379554490086765215948960),(1434,572024230804463647),(1435,123158724812885),(1437,35666890761363059643064389),(1438,9408902454662783312048),(1439,257522056942901639629253148693),(1440,1058441031597719692),(1441,2576128491667288936085706539925510),(1442,9445804952208077758609),(1443,9002979499001893167261),(1444,1153052361323290800),(1445,1071986469458567338),(1446,8781713156156256133296),(1447,7969898764534040232089),(1448,8191327264457341984921),(1449,67707963330589116440182935),(1450,995408229403304106),(1451,117657945448533),(1452,792728653180133516),(1453,8302034753246343725209),(1454,128657491853484),(1455,9003002017000365564103),(1456,8523710556),(1457,486445941139071012),(1458,126454709936230),(1459,3984965149813551734820),(1460,31435797948646749693878342),(1461,67077457846357),(1462,468418894219214865),(1463,3837386668332527419400),(1465,14966317174),(1466,56628540153878),(1467,1157531217576067100),(1468,9003002017000365596813),(1469,8781695141208057897161),(1470,4353927054535982620710),(1471,73752334255336413428293802),(1472,8744639491584524615813),(1473,7416383839136856023180),(1474,9224480051571094888658),(1475,67103352950441143751065734),(1476,9482689409513252151436),(1477,1144024266716463193),(1478,9408947492308324499622),(1479,999920078253867162),(1480,8264871011734195830873),(1481,123160269373633),(1482,7895936130260004798553),(1483,68009493737162027396333704),(1484,1148545463832068262),(1485,1148544911861424294),(1486,3286111874179291240596150509764612),(1487,9408852908468805566609),(1488,554626153516774707917492453380),(1489,8560302678878136598664),(1490,6494033130150792765585),(1491,117659959255191),(1492,1026943871617933408),(1493,1148547113166889158),(1494,3394597273063909392389),(1495,1582191373794258791633498526580740),(1496,391859898771775508),(1497,116561655046169),(1498,129208120172745),(1499,999917878961684551),(1500,30528623955072464741277704),(1501,274854729019061305799199555590),(1502,1053962173263904832),(1503,414379549934166035),(1504,3837107435809445978117),(1505,119792354467904463218360025467838519214084),(1506,3579064689608527872017),(1507,572024230268092503),(1508,30528623955072462795079700),(1509,4353895527687310065702),(1510,463926291654434857),(1511,30830265051100522454581254),(1512,69827176439895),(1513,2576128492272047016320048250077190),(1514,463926292661215268),(1515,887266307975430180),(1516,74357424232824702296596630),(1517,436895898602283033),(1518,1053962173263822902),(1519,1008892082800304153),(1520,9002839827479523565576),(1521,262470492148165809933201719312),(1522,48380189507591),(1523,436896998315237401),(1524,52292240511490192059736196),(1525,9003074084491283243209),(1526,436899197540278292),(1527,1053962173263708200),(1528,12349448325),(1529,65300374034207100688569364117673099270),(1530,69827176611919),(1531,427891998285537300),(1532,3505277726508231893012),(1533,35736879570961),(1534,144294679174493007316924108101138809782288),(1535,866587045224714681586307809300),(1536,1144019870683160640),(1538,4021804587618616844308),(1539,53332220174368),(1540,75566940622965967837773956),(1541,396363501889232916),(1542,831925026245498467605738160144),(1543,3579082731499056005151),(1544,7969898764533234868369),(1545,48380659310599),(1546,3579091738698311180320),(1547,3837251552646923583513),(1548,31434469602905265302347797),(1549,123156376092768),(1550,468400752277372933),(1551,1125995025672650893),(1552,3246919713490326421521),(1553,134153372098724),(1554,486445941138989091),(1555,9445746397716005068960),(1556,3246811620502199762961),(1557,9445746397716005101728),(1558,71334740861516989100040349),(1559,3579060193705750372372),(1560,905319193217540233),(1561,7231902889800170012805),(1562,3837377657284981891077),(1563,9003074083389556687011),(1564,807172572763133262769930436646),(1565,2393517471826331020040672383205380),(1566,1148552060566462679),(1567,564532698138107373520033136656),(1568,53835762298057024752476861734204940308),(1569,100063477383175),(1570,50583441154115),(1571,53332488683599),(1572,31435318297265438485454873),(1573,75566940555442764249710789),(1574,3837170491702525632520),(1575,31435318265738591692202009),(1576,3579064697305511960584),(1577,628911625031406149845175746576),(1578,572024230805069871),(1579,414381199403425860),(1580,15369511095),(1581,1819489437118480400),(1582,31435797948646747076198405),(1583,15369437357),(1584,1071984270166646947),(1585,1071983718397567139),(1586,21103644603739337658805854290623725574),(1587,386269332112014665571836854288),(1588,2048768509300306193827614299308036),(1589,1153061708850094302),(1590,486447590608248900),(1591,33551602663466231138893873),(1592,499956736397221924),(1593,4501537032622934736915),(1594,436899747295649815),(1595,864791195288895640),(1596,8707732492637753811089),(1597,831925025987217026776547139600),(1598,15504023725),(1599,8523404677778193956936),(1600,633902075020948267349203140680),(1601,9076843046385531412643),(1602,8634107672321068671133),(1603,1031418883742122130),(1604,32644834507276465109377092),(1605,32644723786277426981052457),(1606,1076460377775333538),(1607,1153027619828375712),(1608,69827176415287),(1609,8523595831),(1610,3837386668332997222408),(1611,1053967671761666148),(1612,463918595274367017),(1613,47832447107097),(1614,14499438109751106387972),(1615,1764762774112797123438590556241924),(1616,129203757678755),(1617,262469585527588075253608267780),(1618,1107986124788408470),(1619,69826908110899),(1620,3246811622151735681029),(1621,21103563479053288114964906377971564610),(1622,38387305919409498479984711),(1623,134152768037033),(1624,783714856385847430),(1625,2109625640120602663034315274764292),(1626,9002970490153102508185),(1627,9002979499002228711620),(1628,65289927305007552445276183),(1629,9445602261633785372817),(1630,53330676416537),(1631,35667370430758769427931209),(1632,25088088696799575236804612),(1633,26598175997108993214586900),(1634,436900846740365337),(1635,9002984002601856082053),(1636,9224480056519300014290),(1637,999917878962077719),(1638,2576170576490284032236265043787782),(1639,9003002018649968648388),(1640,572022030170775590),(1641,4353854988144777797702),(1642,1998885),(1643,887268507200036962),(1644,7248568412),(1645,1053962173263577112),(1646,6161744005855139651654),(1647,436900846807261209),(1648,1098995421160382533),(1649,486445941139406916),(1650,554002134774620228),(1651,2150175607069896720337866078683142),(1652,1112523262876360900),(1653,17614096561584326929975633642000613382),(1654,973056536625205464232729034756),(1655,118780098020886115820675078),(1656,148379895306585960579731324446134734209028),(1657,4353827965996116631574),(1658,9408884439712303333544),(1659,1582191373794627758048966672064521),(1660,436900846605959193),(1661,436900846606229529),(1662,3800421132487614603289),(1663,2393542227302386215730607370190868),(1664,2555846082063747991168796903096350),(1665,9445804952208480247977),(1666,1153061709118496927),(1667,1148555359906701527),(1668,69823915659915026832359586),(1669,7711207445555250233352),(1670,12349448361),(1671,8523792494),(1672,923333042709495965),(1673,1108014716520554662),(1674,1744933),(1675,999917328065290387),(1676,1013428127954141341),(1677,4353900032388126613551),(1678,869290396399902854),(1679,972878685253345416),(1681,17282032968886920589289217169884839944),(1682,436897547735506965),(1683,7416415371481341698182),(1684,968391031162069145),(1685,32644834507274265884655636),(1686,486439343197167636),(1687,8634089657922625970262),(1688,16376144025),(1689,124256559333539),(1690,1026937276964839561),(1691,1040432681274597526),(1692,990909029500354713),(1693,74357719596934553291792550),(1694,3578997148809330630676),(1695,70125113957525223174865049),(1696,140204578537635),(1697,7896071203610115440665),(1698,807168341448910074680627986440),(1699,7951019038277249810684646955024390),(1700,135252279746695),(1701,14698250387),(1702,990904628702060689),(1703,115459258237075),(1704,139650325790804),(1706,4353827965996116385811),(1707,69827176489007),(1708,73752887684684622807498884),(1709,950352441181880454),(1710,9076770962951963353238),(1711,633902378359595186578265948374),(1712,69826908110942),(1714,74356870898046587466858579),(1716,572010484896292934),(1717,2150185509078721673959301611405318),(1718,31435650374687562141933576),(1719,120956816351372),(1720,972895729361543321),(1721,3579082729848782200849),(1722,1876152),(1723,9076870068535265927331),(1724,74357535088955371766227094),(1725,9113745520839739326618),(1726,1144042962843959422),(1727,137454725472410),(1729,1144019870683586718),(1730,6789163013784072274065),(1731,8560302670631463493768),(1732,76774906892133191512203390),(1733,125908377075876),(1734,120960776315090),(1735,139649050886270),(1736,130857454854279),(1737,7121204408760111644817),(1738,999920078253867165),(1739,9371954913971772252307),(1740,120960977182860),(1741,572013783833567273),(1742,77077802695573816066187432),(1744,1744480360882367976155257424183302),(1745,1013430872974762131),(1746,8634071639123922493494),(1747,9003069581441411858596),(1748,990898031430869132),(1749,633897239908253892453684551824),(1750,743154968391180329),(1751,16376438917),(1752,7379517314305567694857),(1753,7969898772230621503624),(1754,13540261456164526620678),(1755,3246811622151467221009),(1756,3579064689608527888401),(1757,27448049692),(1758,32039854985043497655468060),(1759,100066900877366),(1761,120957017776285),(1762,436897548071370772),(1763,3984965149813551734804),(1764,486444290798067732),(1765,15771918490),(1766,15369674925),(1767,1507365),(1768,828721712044220508),(1769,31435797948646747076239365),(1770,8117486221324723634308),(1771,2023588),(1772,127005942538384),(1774,14295605411),(1775,9002875899165550084248),(1776,8523373143789608837254),(1777,743153319124181090),(1778,53199119402182096639008866),(1779,6644228134),(1780,35666558697448435058401305),(1781,1026937274548166740),(1782,3394597273064513806341),(1783,257522057127387096415266742308),(1784,7379472308000269312085),(1785,609133602644441503856929685636),(1786,274854729019115365489818738720),(1787,9076820523440733208726),(1788,61029539569711),(1789,531454995149824019),(1791,64079451742694310860136532),(1792,982954919004692093313122091012),(1793,963835197349601287),(1794,864791195691499647),(1795,963840145755930691),(1797,38387748641263419956830278),(1798,125907034775718),(1799,1144005025934229630),(1800,963886877013450836),(1802,963861040839409750),(1803,31435797989180795943198756),(1805,92369446248488),(1806,123155772080193),(1807,139648446742593),(1808,116558702215233),(1809,729668911339962433),(1810,14295687321),(1811,8264920558477996343392),(1812,1008901435360952416),(1813,87421711753356),(1814,963875881897173056),(1815,9224444023324234498221),(1816,8449581680390435315910),(1817,8707642415697001283718),(1818,117658213859393),(1819,16577388697),(1820,118761685704857),(1823,126454307012673),(1826,972878684850667655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2297552,get4 s2297552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2297552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce646b83bb1195 0x157c46b8def1195 0x13f4019823b031e 0x2dc6198821b15e6) (w 0x261431086ef1921 0x233446388cb1672 0x261657988d71066 0x129c19d80dd098d)) (q (w 0x300e622877f193a 0x348610d84fd1309 0x385c6a9c1431045 0x50c4094d638436) (w 0x2dc4690822b1ac6 0x2dc619884fd15e6 0x3486198823b11a1 0x234411581431081))) (q (q (w 0x2dc61988b711a42 0x100c2e4827b0725 0x232c59c89850802 0x165427d83e515e6) (w 0x15544934d2195a6 0x22c0c781850072 0x23de47b8d52924f 0x17141c9827b1bdd)) (q (w 0xeec20084030b92 0x50c4a988129aa7 0x13ec1f288f71aa6 0x34844938ad30b2a) (w 0x37ca690caf30e6a 0x16540a18953124e 0xc9c6908ad311a2 0x14c439a8b710e06)))) (q (q (q (w 0x5240a7814d09fa 0x7c62e432787a6 0x9343c4879300ba 0x9f414281bd039e) (w 0x18825b8c65f0726 0x1bdc64e8d218786 0x36c3d881150676 0x168441a87890f3a)) (q (w 0x234c569823b0456 0x86c5b882f905ee 0x197c48c88551282 0x1fcc16a826a9ac7) (w 0x1a542cc8d3b12a6 0x2b4c35488d30d26 0x1bf4687873f16d6 0xfdc6b183310e02))) (q (q (w 0x14ec48c895512c2 0x18d427e812f064e 0x11ec5dd432787a6 0x29343b387451886) (w 0x327419c43d39922 0x19c59683269777 0x8ec49343278452 0x1fa42b687d6965b)) (q (w 0xfac3a287471956 0x381c7058bd108ee 0x19ac323456d89b6 0x1d9c12283e50d52) (w 0x1bcc378833909be 0x15b4474859d1922 0x1e0a655c3f70c6a 0x359e19c833b021e))))) (q (q (q (q (w 0x3b40c2870d183d 0x13f46554c1f82ca 0x136c29d822900ce 0x139c1144327864e) (w 0x139e19380671152 0x1d8c16f87cb04b1 0x17fc3008de70fea 0x188422e85610dde)) (q (w 0x1f2e1dd86231bde 0x9c25387ab01f9 0x2a24655c4c50fea 0x2dac34986950b32) (w 0x5cc569873f0ade 0x22f432e87cb0776 0x18d445988ad116e 0x8a427e812f09ce))) (q (q (w 0x14c445880671152 0x14ea273c3271172 0x139c26d856d07ee 0x18d427e8327116e) (w 0x2cb446243278452 0x21144a988c489cf 0x53c0a6814309ce 0x93435a44e78292)) (q (w 0x29343b387450672 0x1f6440b859d17a2 0x24041fb8e0b07d6 0x22ac47f84e70a76) (w 0x8a431a832711ba 0x1dfa114c4fd00ce 0x4543d787b307f2 0xc84191819b0d62)))) (q (q (q (w 0x29c46cd8b751302 0x86c310432784a2 0x2dd46f38b2887f3 0x139e12886591b36) (w 0x1924321820d1919 0x19f41e08b42841b 0x188417c82f70ec6 0x379c13e86f316c6)) (q (w 0x1f2e19c8a4d0672 0x6a594c45d0c45 0x2cb44a98c8d983e 0x53c0a488d50662) (w 0x23526c0c229029a 0x353c00d4d9f98fa 0x1c0c46a8b2d12a6 0x5240a7814d1b02))) (q (q (w 0x408a414f8452 0x1e743c48c030f62 0x15b2000cd7318ea 0x1eb407e42298536) (w 0x87c253829b8f0a 0x37bc54484c5043a 0x68c1c647b18776 0x33342e487648347)) (q (w 0x100413b84870726 0x35cc63a87a50806 0x35d43d888ee8b93 0x198c46f88370ade) (w 0x1ec26a7c17311c6 0x249449c8d818ade 0x36026e0c96d10c2 0x23da6edc8230fc6)))))) (q (q (q (q (q (w 0x9741f28ad31aa6 0x8ec39a8d75023a 0xe8c6ed425d8652 0x261411d822b04ba) (w 0x2bcc26d84191b82 0x86c09781731aea 0x16643eb425d8652 0xbdc6a386930d2a)) (q (w 0x1cfc5b58ad305f2 0x242c496893716e2 0xca410d825d108e 0x4bc6a78d75025e) (w 0x211e08e814284bb 0xca411d822b1082 0x13f429d825d11a2 0x25846b1832884bb))) (q (q (w 0x4bc11488eb1aea 0x97429883f709fa 0x23de2ce8c928453 0x14c411488e912aa) (w 0x8a60a7806704ba 0xcb438a8d811209 0x5cc41d88f50cc6 0x23e42988e2c84bb)) (q (w 0x23fc0a7812f04ba 0x15b2114c4fd0452 0xfdc29888b913ee 0x206a12ec8b709fa) (w 0xca442389530476 0x8a412e853b114e 0x1312114c14f00ce 0x2f24580825d8eb2)))) (q (q (q (w 0x24d433183bb16ce 0x34ea29dc4fd12ae 0x139c3e58969048a 0x1c0437e853112be) (w 0x86c196853b1752 0x1aa46ba832912ce 0x24740a7873f0ec6 0x23b445d895710b2)) (q (w 0x53e114890300ce 0x111a114c03507bd 0x111e12683d3039e 0x14ac29dc6a511d5) (w 0x8ec60f88348f97 0x52438b83311bba 0x14ac4698b1d029a 0x1d1c2238338930b))) (q (q (w 0x35a452687670e8a 0x139c223c97b17a2 0x26142ce84fd1c0e 0x22e23e5c52b0f96) (w 0x1f2c4c2c8a911ee 0x38b40a7852b00ce 0x32323e5c14f0a56 0x5245208ddd0476)) (q (w 0x235438b832d029a 0xcda0a7c14f0f96 0x22823e5c03f0082 0x1ec471f89f798fa) (w 0x14c444a86630832 0x15bc5908e351116 0x223441588911136 0x19c1b484fd025e))))) (q (q (q (q (w 0x10660a78e1b029e 0x277260fc7830671 0x282a646c0fb077a 0x1d143a38339090e) (w 0x366c52687670b96 0x2a343f84a0b8eca 0x15c42e884870fea 0x129c60f4a8d8cc6)) (q (w 0x2a340e282130df2 0x19f429888f9191a 0x1d8c48085990b42 0x23d447d86a515a6) (w 0x1cfc5b584fd1076 0x223c47f806711ba 0x10660a784191156 0x1064481814f1c39))) (q (q (w 0x167464c84468833 0x2224448889d112a 0x14dc1b484fd111a 0x19c0a784190a56) (w 0xb7c2ba8ccc888f 0x1d9c50581110672 0x1fb44bc8bd1149a 0x94455945758b3a)) (q (w 0x24042ba88f88fdb 0x20ec46e88ab111e 0x19c22388fb11ea 0x14ac29b814f09fa) (w 0xb7c1e944198832 0x106470e890287a7 0x298c407414f829e 0xcc416986fd0e06)))) (q (q (q (w 0x214c20cc23b0116 0x230c2ca884712a6 0x1cfc5b58ad30d22 0x223441c814f11d6) (w 0x111e590806711d2 0x1d8c2ca86a90b4d 0xcec12286f3149a 0xce22bac735066e)) (q (w 0xbe41c945a785be 0x9044164a0b8366 0x1be46f64a63845e 0x43ce833b193a) (w 0x348a000c7cb1ae6 0x17141c982f904ee 0x8ec4114c1f8b8e 0x92460f8000991b))) (q (q (w 0xcc2000c479049a 0x4042ba4d238476 0x354e1f78b2f1a9f 0xcc4643c22f190d) (w 0x1c544238aa11ad3 0x307c62280009bb7 0x36b43d04001849a 0xf9438182950662)) (q (w 0x45427984f50f66 0x1bcc19181010ec6 0x136c0008339066e 0x168423c85950f96) (w 0xa0c60e805c8003 0x31bc04c824d0f1e 0x1d8c34987f30efa 0x1cfc5b582958d2a))))))) (q (q (q (q (q (q (w 0x1cd4000890b126e 0x1fec28a8af31b82 0x62cc847909b6 0x1cfc5b5865f0529) (w 0xfdc6a9892512da 0x165423c85990002 0x4bc26d87fb15a6 0x6223814f1bb6)) (q (w 0x24aa14ac7fb12b5 0x17241dc8355199a 0x168419c824d183e 0x188433e8d6a8b93) (w 0xc841918b630ec6 0x17223c7c6f30dee 0x4046b984f50942 0xce419d824d183e))) (q (q (w 0x16642ca84db0f1e 0x2a8446845c98b42 0x5140a089268f1f 0xca4198870309ea) (w 0x211c4a9821b1082 0x354c498851f0b92 0x2564569859511a2 0x18d439a878f1bd6)) (q (w 0x214448a893d052a 0x111c0a7812f0002 0x87c690400189b6 0x13cc1f2863c828b) (w 0x9445ba82958202 0x10622e4c5fd0caa 0x211c4a9881b0012 0x2b4c3488595114e)))) (q (q (q (w 0x445b873f16d6 0x16744694001829e 0x191220ccaa115a6 0xb5438086fd04d6) (w 0x358c3f983310cd6 0x1a5434989531266 0x2dac35488d30f62 0x343c32f873f0ade)) (q (w 0x21543fd896112c6 0x2b4c2cc859d1c0e 0x4bc708841912ea 0x2614000844700ce) (w 0x27da000c0670002 0x354c44a86630f62 0x1fec2ca888b1146 0x15bc3528ad31c6a))) (q (q (w 0x20ac448889b0a2a 0x4bc22380011112 0x286a000c369029e 0x3144c844198456) (w 0x1e3e6538338888f 0x9823d9c2d905b6 0x2b4c2ce8901108e 0x360447c492b911e)) (q (w 0x24042e489071aa6 0x197c56985950b3a 0x23d4097892b120a 0x19c28a88dd1076) (w 0x9445be45c991fe 0x22ac0a785c89257 0x93467545c98002 0xce40e281b7098a))))) (q (q (q (q (w 0x172c37887450e8e 0x15c43b28a4d0b9a 0x2dd46f38294838b 0x241214ac2510cb2) (w 0x2a3413081771512 0x1cfc5b587630cfa 0x1cd46a98aff11f2 0x16744808295120e)) (q (w 0x23ec0e285950b32 0x145446e883b11ea 0x71647f857100ce 0x18fc4d683e51995) (w 0x17224c2c2510cb2 0x53c00088ab038a 0x5946bf80168003 0x172633087b0838b))) (q (q (w 0xe24d6c1a902e1 0x129c08a49f780d2 0x139c3fd4a1b8946 0x290411d844a8ff7) (w 0x230c6d2894b108e 0x119441c8369111a 0x12b438b84d309aa 0x2a2619187829297)) (q (w 0x2a364168ddd11b1 0x2a3450883ef1a9d 0x211c5208077006e 0x2a36256871709aa) (w 0x2a3260fc23b1481 0x2a366ed812f0ff6 0x222c55080771481 0x163c451854f1aa6)))) (q (q (q (w 0x134c26a8465151a 0x4bc3fd84ad0e2e 0x2b4a3fdc94b06d2 0x1fea4a5c33b1972) (w 0x1fee000814f00ce 0x229a546caa1114d 0x290401b881b1bba 0x1c5c44484d5108e)) (q (w 0x53c25687fb06d2 0x2f4444e47fb8002 0x207c244878c9973 0x18dc244c6b50fe6) (w 0x137c3b385cf05be 0x1d143a3833912f6 0x167464886f30de2 0x1d3c0e247458a12))) (q (q (w 0x16242c08b311997 0x8ac70a84b109a6 0x333638b88d31482 0x333439f83691971) (w 0x19c3fd853b11ee 0xd9a29dc001029e 0x26d43ad47fb935a 0x262c1658691006e)) (q (w 0x3c1588367128e 0x12c41d883d70116 0xf5e6ee870d095e 0xcc44838d5300ed) (w 0x1654423829504c2 0x237438b84ad15a6 0x40a78e2d1156 0x112214ac0670a76)))))) (q (q (q (q (q (w 0x2aa41b3820f0476 0x15542a988c51482 0x134c26a84650b1e 0x38b438b883d095a) (w 0x14ec000814f052a 0x196427383268003 0x4042768574852b 0x13b67138330864f)) (q (w 0x216414a8d9f12d1 0x251448e88bb025e 0x8ec11583ae8a77 0x1c0c193833109e6) (w 0x100c13a8336864f 0x1bdc1f281010c42 0xc9c4a584f109ea 0x354c59b89350776))) (q (q (w 0x25a442d873515fe 0x251448e8859052a 0x23545698595025e 0x261c0f186d884eb) (w 0x8ec115801b01d6 0x216c381870d0662 0xc9e1b4889f11aa 0x24415f89230b15)) (q (w 0x5042bac1850312 0x8ec00d816501da 0x235419689530662 0x248e1938369113e) (w 0x9ac2bc82d50fe5 0xeec3268b090d02 0x25a448e893507e2 0x257c3548ba912ce)))) (q (q (q (w 0xe4c2bc8c6e928f 0xed40d98b090d02 0x22c0348039165a 0x6b46c1494b8476) (w 0x6c0b280ed06ce 0x24744a989471296 0x23545d4896712ae 0x1bf437f895f1206)) (q (w 0x227c19389230e02 0x9d44af85a306d2 0x259c5d48ad30ec6 0x4bc14a873f0a76) (w 0x216448e8945029e 0x240c45d806711da 0x356213ac00112ae 0x12b46a98327983e))) (q (q (w 0xf5c03b453b8e2e 0x2bea491c7171482 0x6c2c081c50e9e 0x8ec26a84d30792) (w 0x254c52083d71246 0x1c5c42d889f0a76 0xa544b48c7d0e7e 0x4bc4a2891d10b2)) (q (w 0xda4569859511aa 0x23b448182751176 0x6033814f0002 0x1d9a0a7c2ff1591) (w 0x28ca13ac47b08f2 0x1e8c2b643d786ba 0x3142e8453b8b3a 0xf4a2b6c1cf0726))))) (q (q (q (q (w 0x382c3b381cf07ce 0x16743a2853b12f6 0xf4e28a82750f96 0xe4c2e882db088d) (w 0x14ee2d087a6888f 0x131c26283c30535 0x33423a2c6f90642 0x37ba1e9c59d07a6)) (q (w 0x2aaa3d1c5150cba 0x211c40c47a78ca2 0xd741948237044e 0xd7468649239116) (w 0xca411888c4928f 0x36fc194494b86ba 0x251c491498786ba 0xca411888d29247))) (q (q (w 0x248c70383d306ba 0xf4e1b48515130e 0xd9c69981a90719 0x248e37f8701055a) (w 0x403383d31295 0x304468f80b687a7 0xf4c4a388d09297 0xd7458e43d38002)) (q (w 0x26b61ae832c930f 0xf4e000898707a5 0x26d61ae8d0d11a9 0x13521e9c3d30002) (w 0xf3c52080b38166 0xf3c0598a649557 0x18043aa86fa8167 0x3f43d68785184a)))) (q (q (q (w 0x128c5138b090052 0x36c423874512ca 0x8ec4b788210cbe 0x22944a983311542) (w 0x24a4432812f06d2 0x314a532c9ad1182 0x299446d4ac985ee 0x3132532c5150ade)) (q (w 0x300c3c8879d00ba 0x15b40de821f043a 0x197c28a839316e2 0x5943a28998965b) (w 0xaac0d1474581b6 0x22c26089269333 0x1d14410823b00d2 0x254c49d8b2d05ea))) (q (q (w 0x15bc09788a50f62 0x25bc32f87030a2a 0x257446d8a650e2a 0x25ac484806711e6) (w 0xf4c432892912a2 0x19e1e9890906d2 0x13061ae8d0d11b5 0x19e1e980671182)) (q (w 0x35f23d8c3d11041 0x135423285811996 0x5944ef81491b1a 0x254c11d88210962) (w 0xcb445288db1482 0x19c532c71706d2 0x2b22033c3d31212 0x2c9443e43d385f2)))))))) (q (q (q (q (q (q (q (w 0x16643b24ac98a46 0x2ca23a3c747165b 0x22c43a445988b2 0x2dc658b818f1653) (w 0x3652223c4470ec5 0x13c09f4c038e06 0x1b5418a89aa9823 0x17c3cb8804989b)) (q (w 0x2fc60583ff091a 0x145c26685d1027e 0xd544028af09817 0x28a444248058f1a) (w 0xbb617686c69453 0x2bc609f80231815 0x304a012c0251815 0x19846f74c538a2e))) (q (q (w 0x332e1a8832c9973 0xae2666cc9d1875 0x104436f4cd18d1a 0x365c2418543082a) (w 0xb7c5d044158e72 0xcdc37983210ec6 0x3e407881310676 0x2e861268cf68907)) (q (w 0x2012223c53b088d 0x197c3d1869518e2 0x14ec33e8aa11106 0x2dac43687630ada) (w 0x21ac39f856f164a 0x33ae43c8873104e 0x1a441a3c3470dc1 0x1d8c354856f16d6)))) (q (q (q (w 0xbd40e685170e7e 0x19c3bc8ceb197a 0x347e34a875a99d7 0xa12690c6930eb5) (w 0x28a26a7c05b0cc6 0x2a844418d030d2a 0x2b4c3b1856d0d52 0x15bc5928b6b0d22)) (q (w 0x21cc413886d0e7e 0x1d9423c84469453 0x314c39f856f088f 0x9cc5148517039a) (w 0x28a6033877919d6 0x33ae25a812709e9 0x3682608c0f91821 0xe3c514403f807e))) (q (q (w 0x32ac2664a298eba 0x186c34986951957 0xda43a38aa11106 0x21e44368b2516c2) (w 0x1d741c7806710e6 0xd52514c56f1452 0x174433e82f708ae 0x1d8c65e856d188a)) (q (w 0x73428b876516c2 0x734629856f0e7e 0x73428b8c53088e 0x111e2b7873f1452) (w 0x257a28bc455066d 0x28a6080810b0286 0x24438684b70389 0x5945a98d6f01da))))) (q (q (q (q (w 0x28de1178a369a07 0xbe420a8b4312bd 0x15d40d9839305ea 0x8ec638801b02ca) (w 0x1a5433e8c4d0436 0x216442d875d0d22 0x2ea44a986a9123a 0x1056550896704e6)) (q (w 0xb4c589869b15f5 0x58c0b481fb01a6 0x8ec04582bb031e 0x254c1c78d030036) (w 0x15d44cc836681a7 0x1bfc11d801b02ca 0x10541b0832d0652 0x254c069855f16c2))) (q (q (w 0x1d741c7877904e6 0x387456987630d52 0x19c22384bb0e7e 0x111c46a838f0eba) (w 0x7ee0e4879c81a7 0x2a9c34a867d13a5 0x6a20acbf716c2 0x157c0c78d030116)) (q (w 0x6e40e48483082a 0x2b4c48e89450366 0x2a844b3873f0ec6 0x254c194835111da) (w 0x19c59288811c3a 0x1d741c788d50462 0x105622380d31176 0x1a444d58a7d1b55)))) (q (q (q (w 0x22c5ac82ba8907 0x2d842af8d030036 0x10541c982f50906 0x1de470e823112a6) (w 0x19c39f87630d52 0xe3c06988bb11aa 0x206a069c4470eba 0x1056453823b0456)) (q (w 0x8c411382371031 0x141a20ac415088f 0x140416344838472 0x343446b45018946) (w 0x32941f28a7e8a0f 0x266639c812316a2 0x16a434a87690405 0xeec54a83e70b46))) (q (q (w 0x80e4508891113a 0x25841dd8dcf13c9 0x279e33b89e694ff 0x34344654d6387ea) (w 0x35c62978d709ae7 0x30c2686cd0d11b1 0x1eec0aa815b023e 0xf94271411f8a72)) (q (w 0x2640e941558c9a 0x2b365668dd883a7 0x56a55dcabb1795 0x48c1fa4bcb83ce) (w 0x14e403989e702ae 0x4940b080ec82af 0x7143a78016824b 0x36062bf8587038b)))))) (q (q (q (q (q (w 0x21436c87510389 0x35bc0c48d838122 0x20b46cbc1651b02 0x254c5b283310476) (w 0x365e0088d9696cb 0x6226cfc05b0505 0x18726d0c1651b02 0x6126d2c3a50756)) (q (w 0x2d9446c4dab86c6 0x2440e24b659146 0x36fe6c08dad9ade 0x1b626e0c2df0fe5) (w 0x36fc20a4dd983d6 0x36fe44488a70662 0x10542bf84b71b29 0x36fe44483311b7e))) (q (q (w 0x2f1e23d8479178d 0x25026edc06101b1 0xbd436e4bc7978e 0x5c0078a1c9bdb) (w 0x7ee0dc81fa943b 0x379c3eb87c904b1 0x1f2630e8c6d0c02 0x42c19b8a9b09c5)) (q (w 0x1bf438084a30a0a 0xf9c5298aba8a0b 0x2a6e34886da94a7 0x347a53ac73914e9) (w 0x2a844364abb8af2 0x1c5419683531a3f 0x63c045881a9be7 0x187c2618cc29bfb)))) (q (q (q (w 0x159c63785ff18da 0x2362661cabb0eb6 0xa344364e079542 0x382e0398bca9c13) (w 0xca25b8cdc316e1 0x2fdc5fe4e11882a 0x250c1664bf797f2 0x1f5c5fc88089287)) (q (w 0x1d6c30e85670986 0x113c27c4bfd9576 0xb3453e82ab0562 0x2ff42618aae9c27) (w 0x1aac32885fd0c3a 0x2abe39f875b0a3a 0x382a103c2070df5 0x327419d4e0b8a72))) (q (q (w 0x132e37a84ca9c2b 0x8a203ec2e900f9 0xd6c194422988d2 0x320e39b8c8285d3) (w 0x16ea5c6c72f1719 0x1c5451b45bb8e62 0x2b262e18ac8946f 0x2d12675c73919d5)) (q (w 0x7bc6c94b458eee 0x28b63998a2c9b27 0x36ca559c7291565 0x14dc6634db380e2) (w 0x2f3e0218bce9c2f 0x14021ebc71507ad 0x1dcc49f45018e52 0xf3633783cc927f))))) (q (q (q (q (w 0x24aa3f6c72d0fd9 0x1b9c3af46558caa 0x141e1ae85068dcf 0x36223afc3530651) (w 0x3524018492b92a6 0x31a61d58c688063 0x35c2059c7130165 0x10c6324d8986a6)) (q (w 0x35963758d6498cb 0x1222273c72509cd 0x1c9c6a9448988f6 0x359e3968d669aa7) (w 0x20120aac71f02a9 0x1cac32a4805988e 0x2d9e32e8b668cab 0x2dc2289c5131bdd))) (q (q (w 0x1cac4c24b7192a6 0x2616252854c8e57 0x6640cb8a4d0675 0x6666188422832f) (w 0x3022093c1270285 0x12e2526c00f0032 0x13e440840eb81d6 0x204629683f28973)) (q (w 0x329e3938ca71569 0x18426f7c2310661 0x187210bc68d042e 0x36ac6f24e198d2a) (w 0x1f142fe880f09f2 0x220c6a4838106fe 0xcb46f986fd10da 0x34c32c836910d2)))) (q (q (q (w 0x38244354df38e36 0x10431e4df39be6 0x14bc4cc40418086 0x22445a1889c8087) (w 0x24cc4858b429333 0xca408f821b17aa 0x17f455d80410086 0x3232021c5950e36)) (q (w 0x235c19489531b42 0x2e402188a1191b 0x1d943dd80b70d56 0x35241bf83810ec6) (w 0x1c6c069832d0dfa 0x19641b48d751aae 0x1cc6b140438e7e 0x14646c488b91266))) (q (q (w 0x10523ddc4fd0a06 0x79c19488a71b42 0x80c2804d639112 0x368c4114203913a) (w 0x8dc1138a530abe 0xca437e84a30226 0x195c101832d14fe 0x362470181571ae6)) (q (w 0x1eec6ab8bf51ac6 0x35d438d80d30c6a 0x37cc021873f06d2 0x195c32889368087) (w 0x21d40f58b168227 0x8ec1c086d506fe 0x21a443689530652 0x352438d80d306d2))))))) (q (q (q (q (q (q (w 0x20b20abc8850e6e 0x254c0f3823b1b42 0x80e46c88a30652 0x22545b383bb04b9) (w 0xca410d837f023e 0x34c44e84a30a06 0x2ce4262411f8e36 0x2f2c0c785390abe)) (q (w 0xca40f3802f0066 0x40457b81548f77 0x1eec1218d3704ce 0x1c6c46984a30a06) (w 0x2c220aac3290e6e 0x157c40988350776 0x2b346d08d270476 0x1c04194815512a6))) (q (q (w 0x34c08f81e7065a 0x1cdc6a4873f04e6 0x34c1018d710e36 0x323208fc3690e36) (w 0x34c08f88a103ce 0x35d40ab83690e36 0x556120832e823f 0xc20abcd0d117d)) (q (w 0x378413288fd00da 0x1cdc6a48d630e6e 0x16242c081c48063 0x3a3ddcd030407) (w 0xeb247ec57f0b0e 0x181c6d34a53806e 0x124c3518c2c94ff 0x2f2e114818e959b)))) (q (q (q (w 0x30b60858cf31569 0x18a2646c7511521 0x36ac5d24cf38d3e 0x1d3c5c24d03810a) (w 0x34362c484d6970b 0x37da693c68906cd 0x331269bc5950202 0x186c6384d638b3a)) (q (w 0x18de31b83369ae3 0xd8255bc3e9156d 0x142c4e24d898462 0x9541298abc8a17) (w 0x1d924e2c3390676 0x20265fa87d71012 0x47a6d1c0731425 0x21f208fc3530086))) (q (q (w 0x1d741c7806701a6 0xc40ab4da78e36 0x4400488748063 0x614593898a82af) (w 0x2dc5b880850abe 0xe040ab880f09f2 0x369c436895306fe 0x2dc61b488690e7e)) (q (w 0xccc08f83530061 0xccc6d383530086 0x3762018c36916e2 0x8ec43a8da102ca) (w 0x1bfc4a981570652 0xda44368869065a 0xe3c13983611b4e 0x21b41188d108087))))) (q (q (q (q (w 0x18746fc87c8823f 0x168c5848759152a 0x2ca23e4c3bb0cba 0x1a443ac82d30e8a) (w 0xcc43818873104e 0x1fca3a2c86912a6 0x159c594c809013a 0x1f243a2875b152a)) (q (w 0x197428c83bb0d02 0x1d8c569887910e6 0xc3c39f8abb0e36 0x36523a2c86b0462) (w 0x1a6c3ad8cdb0abe 0x125c33b86df0d22 0xcc4381874510ee 0x1654354830f0462))) (q (q (w 0x47c569876310da 0x21a439f886b0b86 0x21bc021871b06d2 0x1a4471740439b4e) (w 0x1c0437f875b17ba 0xcc42af857f0b0e 0x214c045823b031e 0x230c35489531b42)) (q (w 0x223439f81e70ec6 0x2f3208fc3690e36 0x1d1638d8295074e 0x1fcc3df81d30725) (w 0x168c2d4878718de 0x159c62b41d384ea 0x1d8c0e98b288f7f 0x1d646d24b298e36)))) (q (q (q (w 0x1a043df8b29188a 0x2aec56985190776 0x2ca638d873f0ec6 0x204c04588fd031d) (w 0x79c4a98da108fe 0x23f644a88cb1272 0x161c0e9867b16b9 0x354c5ad88d30afe)) (q (w 0x170c44588d903ce 0x38ba5b8c5390b2a 0x161c0078c578d36 0x1bfc5ad882d0afe) (w 0x79c4a98da10e02 0x1e726d5c8a316ca 0x157c64e8b5b1416 0x1abc3ad81450df6))) (q (q (w 0x16a40e986930bfe 0x1cfc3b18abb0946 0x2ca447e8ad30b2a 0x197c13a87cb0e8a) (w 0x2d6a0e9c5c30e36 0x22740f3847f1a5e 0x2dc46d58d5303a6 0x1aa456985951576)) (q (w 0x23f429c873f0ec6 0x9d43e587451652 0x74e2e1871b0cbe 0x354c3ac8b091231) (w 0x74c1d289251b4a 0x165459488fd0a72 0x1f2c3a285c315a6 0x47c38d865f04ea)))))) (q (q (q (q (q (w 0x47e0218da706d2 0x1efc3ac8c451955 0x14641dd8a9517aa 0x17c462b89bc83a7) (w 0x125c0f387010dfe 0x22c44448dbf0a72 0xd746b94745914e 0x86c1ae82a09417)) (q (w 0xed431e89e5048a 0x1cc4f38d8707ca 0x1d1450585390cee 0x2aec2fe86ab03a6) (w 0x74e354873f0e36 0xd747058a131115 0x1d14150c0730cee 0x1aa40e98b2911fa))) (q (q (w 0x9d456987630b2a 0x74e39f871b0b86 0x254c4de8da11bf9 0x22fc444847f03ce) (w 0x197447e82a1114e 0x369c1b481d30ca2 0x10e018811f0086 0x63c2bf8587192d)) (q (w 0x11fc6d088230116 0x22840f388d712a6 0x25b46d3888306d2 0xc44778921052a) (w 0x10c38d885d1292 0x22f428388828063 0x1b7a018c0430062 0x368a021c4970cee)))) (q (q (q (w 0x250a08fc35d0cee 0xd4c3ad89170d22 0x157c2bf858702c6 0x8ec0c781850652) (w 0x368442080090116 0x1d7439f88d112a6 0x21f41b4889b03ce 0xa5601881d39b4e)) (q (w 0x254c46142a19a3e 0x1d161eb8a8c8a0f 0x128c64f8205040d 0x49c608813d11a6) (w 0x20641b082f90722 0x35d46a7828118e2 0x2b2c10d8241045e 0x14741c7812f0ec6))) (q (q (w 0x231c44582730e36 0x198c550873f119a 0x81e55088cb00b6 0x6142c380cb0129) (w 0x5941c981b30312 0x90436f881905ea 0x222c3b18acb0d52 0x34c24b8aa10e7e)) (q (w 0x1c6c1038671146e 0xae41178aca8197 0x5a43a8836705d6 0x32c34f869916ba) (w 0x32e1b48aa11116 0x1c5445382390661 0x2ffa065c0cb1542 0x2fdc4068579154e))))) (q (q (q (q (w 0x170c6108bf90f42 0x147439f8bf501a6 0x76c0c242078e36 0x355c35582068f43) (w 0x1c6c39f876315a6 0x22c11d8e3291fb 0x12e447049438012 0x139c59844b98556)) (q (w 0x1bf432684fb105a 0xd845ee8129065a 0x21405b86d505de 0x112c1d984b9059e) (w 0xe3c40783b1087e 0x1aa4569859504e6 0xebc38d873f0ec6 0x254c0b281631286))) (q (q (w 0x1fd470086208897 0x26f63df868118d2 0x2d0c02a82f90509 0x186c2968c71106a) (w 0x2d8424b84230d26 0xed41dd84c31026 0x4bc2258045137a 0x1d8c5698bf501a6)) (q (w 0xe8c1d780f901e2 0x250c4118abb0cbe 0x32c0b2895302c6 0x1f8c38d851d0e7e) (w 0x254c0b181651286 0x108c2f686e093cf 0x26f41dd8813092e 0xe8c17a865f1576)))) (q (q (q (w 0x304c1c983af1046 0x6cc0e283e300ea 0xaec0c48091010a 0x12ec09789e7031a) (w 0x9cc4a980cb01a6 0x1cfc3b186a917ea 0x3e4078871b0a3a 0x1c0c15f833093cf)) (q (w 0x1d446ca818d06ce 0x2b4c2ca89e702d2 0x5a422549e78e36 0x2b3433583e08897) (w 0x112c505c44f1b22 0x5944a1882d08fe 0x34c25d816902c6 0x1cfc3b186a912a6))) (q (q (w 0x203c167444b8e36 0x62c0f581db11c2 0x2f2433588128317 0xb34382821b0c86) (w 0x1932382c3af06ce 0x1b541b0826b1586 0xecc1d782ab057e 0xd82546c08512a6)) (q (w 0x203c1958aa78702 0xd9c38286ff058a 0x254c1d9818b151a 0x11fc50582bb04e6) (w 0x254c25d8823105a 0x19320c5cdad0576 0xec45b283af0092 0x1c3c3818709096e))))))))) (q (q (q (q (q (q (q (q (w 0x112c15d818b1b2a 0x1aa44f38be511fa 0x4bc56987630b2a 0x1c6c28e80d3071e) (w 0x62e39f89530196 0x3682162c21b13c9 0x112e0088d6f1b06 0x6241988c031c25)) (q (w 0x112c20a881b061e 0x34c15d8ad30b2a 0x2382382c9530e36 0xb344d582b1089e) (w 0x105440d8d11061e 0x5a40b181651286 0x62e4a9818b0e0a 0x177c0c28be90845))) (q (q (w 0x306417a86e10bce 0x31c44098207092e 0x1aa44de861b0776 0x2aec3498ad30ec6) (w 0xebc411865f1ba6 0x12ec09783e30fc6 0x36042c389530196 0x9cc5df8c4501a6)) (q (w 0x1cfc5fa855f16c2 0x250a382c71b0a3a 0x1c143d0c08b0f42 0x28c2382c71b01a6) (w 0x20d421184f3009a 0xe443708b430bbe 0x125c60c82f505f2 0xeec6388813040e)))) (q (q (q (w 0x165435489bd0c36 0x2aec3498ad30ec6 0xebc411865f1ba6 0x58c4a183e30fc6) (w 0x1cfc5b08bf50e0a 0x161c4a980cb0976 0x2efc62280d31b02 0x1c1628e871b0abe)) (q (w 0x2cc402187c91025 0x32443b184fb0d52 0x23845ee81b1035a 0x113c37e870306a2) (w 0x26ac15883310652 0x208c1878abb059a 0x15fc4a9881b075e 0x2fd42af8c450b0e))) (q (q (w 0x34c6c084150e7e 0x1c6c06987a10e36 0x23861b182d08f43 0x1c1420a87a10306) (w 0x34c28e818b1b02 0xd820c5c71b0196 0xcac22787058daa 0x2141b386ff0ea2)) (q (w 0x4bc0c682c90586 0x2d842af8273071e 0x1f1463b47a18d22 0x17f46fa48fd8592) (w 0x63c6f281b30bfe 0x23f44a983a30972 0x113c32f880f0ec6 0x58c0b2800f192e))))) (q (q (q (q (w 0x159c2bc87a102d2 0x4bc39f8b610abe 0x32c38d80d3071e 0x9cc351869b0d22) (w 0x30b408586368f43 0x13ec3268b31105a 0x4bc05b812905de 0x18de22786a9075e)) (q (w 0x23f61b386ff0661 0x157c22584150586 0x1c6c069869116c2 0x1a445b0855f031a) (w 0x1d8c2ca86368587 0xcc45ee86fd1922 0x58c38d80850f8a 0x3c22783b30762))) (q (q (w 0x112e0b2895302d2 0x105422584b90595 0x594007844f101e 0x157c161816902c6) (w 0x1a8c39f8b610f42 0x34c0c586910d36 0x23f20c5c71b0a3a 0xb0e41282ad0456)) (q (w 0x20c225c7050651 0x377a25cc23b0012 0x16cc5c783810e06 0xb4440782b11132) (w 0x2411d84b905a6 0x1c163a78d7e8c6f 0x1a4c0e48d7118cd 0x1d6c1c98191137a)))) (q (q (q (w 0x157c17a880f177e 0x8ec25c863705a6 0x34c1c7812f0012 0x2aec4158891112e) (w 0x228432f8dd304e6 0x22643b185450196 0x1c6c28e873f0e0a 0x18f417c8c648393)) (q (w 0x81c3f9824b1832 0x186c3fa8c710f02 0xeec2af875b0d26 0x12dc63489bd171e) (w 0x16540e482c301b6 0x22642a28ad30ec6 0x2aec4158891112e 0x228432f8dd30e7e))) (q (q (w 0x1c1438d851d0196 0x203c55383288393 0x2411d808f05a6 0x12e6139838f025e) (w 0xcb4076834306c1 0xafc1b386ff0e1a 0x224008838f0896 0x72425c82c304e6)) (q (w 0x33c430e4637825e 0x1e863df8c690c42 0x228c44689cb16e9 0x19ac2ef84b519d6) (w 0xbe45a686e11332 0x31c41038c1905ea 0x2b4c3b185950d52 0x157c3ad86930c36)))))) (q (q (q (q (q (w 0xed41dd8471112a 0xb0c06d86370f42 0x34c0e484930972 0x2aec4158891112e) (w 0x228432f8dd30e7e 0x72638d851d0196 0x4c20c81a9101d 0x6a405b4207904a)) (q (w 0x20c194836106fe 0x238425cc23b0012 0x9cc1c7812f0476 0x14b42f846378392) (w 0x2b4c6ab85951332 0x32433d847f1146 0x24c44c85910172 0x125c39f882b0e36))) (q (q (w 0x14b4273889c8f8b 0x165433585f11146 0xbcc569888d0dbe 0x2240fb80b706fe) (w 0x1c6c1c787c508da 0x1f1624b8011101e 0x19ac06c80ab09e5 0x1b7c4cc85e70bbe)) (q (w 0x16543548c711692 0x1d6c3498ad30ec6 0x226405c84710abe 0x86c15582b1016e) (w 0x125c3e282d3059e 0x203c1da83bb112a 0x3a40b5816f0f42 0x18dc103801101b6)))) (q (q (q (w 0x4bc32f8dd30392 0x224444b80d30976 0x32c4508abb1056 0x1c6c28e818b0e7e) (w 0x1f2427d889c8157 0x10c336889507e6 0x1d8c5c786a9169a 0x16cc0d6888d15a6)) (q (w 0x226437e870306a2 0x23c1988329016e 0x225c38d80090106 0xaac169873f1122) (w 0xc3c11882cd0562 0xa241c640e99112 0x8c43ae8093014e 0xcc43818b048393))) (q (q (w 0x440e48089016e 0x34c1c780e90586 0x1cfc06588a11576 0xb3415582d30e36) (w 0x3a6444830f0462 0x23c05b816d1131 0x2262047c0090106 0x5ac0b780b70112)) (q (w 0x3a404782070022 0xb4c16682ab0562 0x2ac4448231061e 0x13645c740ab8316) (w 0xd9c1608ad30b2a 0x1a445b0855f0e36 0x1a6c35188990ea2 0x248c1a0821881d3))))) (q (q (q (q (w 0x8ac19883290e02 0x2d620e4c825055a 0x203c11d82730972 0x1d740b781c90012) (w 0x3a40b6812f071e 0x81e34d86a31132 0x228c33b8a951129 0x23c1778263053e)) (q (w 0x244078691005a 0x1a6c351889902da 0x1414521889c811f 0xf6c55786771146) (w 0x18c5038b810366 0xb2c15580b7093a 0x271c6488763011e 0xcc41948351111a))) (q (q (w 0x225c38d80d30b86 0x1cfc44880cb1142 0x8ec2ad85590d22 0x5bc0e48009101e) (w 0x4bc1c784bb0eba 0x1a8c44c80e902da 0x2ac10388890d36 0x15fc5ae408f8316)) (q (w 0x13e405b8189010e 0xd0440c8ca10026 0xd8458d838106fe 0x2ae19883290e06) (w 0x641b080870da9 0xd9c37f8751065a 0x90c009820f1b96 0x108a055c38f0156)))) (q (q (q (w 0x1d3c59c86d90096 0x2d741f180750f42 0x17940f585e1177e 0x6142af857f0b0e) (w 0x12ec09780ab031a 0x231c4198bf501a6 0x374c139873f1576 0x147406588d70cbe)) (q (w 0x20422540758e36 0x2d72055c0090066 0x161c0f586d90e9e 0x2ac0c681850afe) (w 0x4bc13980750012 0x1d638d80d3071e 0x62405385870129 0xd9c17581a3071a))) (q (q (w 0xcc419486ff06a2 0x2ce458488d28157 0x62402181270abe 0x29c0f5831b071a) (w 0xa4c19640438152 0x1b6445a86ff0dbe 0x2542c384930312 0x443b186a90086)) (q (w 0x1c6c3ae80ab082a 0xf946164043914e 0x2ae296842511a6 0x32c069838f0085) (w 0x23c38d80750e7e 0x1b6400888188087 0x7ac5ae874f1b96 0x6340c2857f0b0e))))))) (q (q (q (q (q (q (w 0x23c38d80d30086 0x19dc0558ba28087 0x2c244e940ab892e 0xb40558b390f7e) (w 0x19ec0c8855f006a 0xae41c68189030a 0x230c1758c910346 0xca437f835106ce)) (q (w 0x10c00682370662 0x1d741c78075114e 0x231c5fa80d30b86 0x23c06588d71576) (w 0x3638d851d0e7e 0x632021c74f1a4d 0x157c02186a708de 0x32c006869116c2))) (q (q (w 0x2d0c5fe400d811e 0x23642fe86511aae 0x1a3c369869118c2 0x1d8c2ca86a9133e) (w 0x2e4054838d15a6 0x206404a82b70c1e 0x34c2e1875d071e 0x2aec463883317ea)) (q (w 0x19ec38d851d0e7e 0x37c43f940758e9e 0x230c1b085670156 0x1a441bf8b610ec6) (w 0xb5435e82b50d1e 0xcc419480b70e02 0xcc0408035005a 0x19ec3a780750012)))) (q (q (q (w 0x34c1c7812f16ba 0x32c46b8abb118e 0xb638d851d0e7e 0x14b446c84e711a5) (w 0x2ce438086fd1a76 0xd846e987a1065a 0x34c1c7812f114e 0x2aec463883317ea)) (q (w 0x147439f80cb11ae 0x28fa03ac8c30e36 0x17c403a80ab844e 0x230c2ca864f01ce) (w 0xbbc1798ad30dbe 0x260c15982e506fe 0x11bc043808d1032 0x60c0bf802d0926))) (q (q (w 0x5a40ae871b01a6 0x1ad2016c16502c6 0x205416a8d330616 0x159c0c787d709f2) (w 0x1a3c3488b610abe 0xadc30787630d52 0x1cfc55d8bf50026 0x21e3a7867b0e36)) (q (w 0x3645fb82f51831 0x2ce430d806518e2 0x20cc5fa865f0f42 0x7446b8abb118e) (w 0x1cfc3b18ad30172 0x234a032c71b0a3a 0x1bf4381808d89ea 0xbe419680751686))))) (q (q (q (q (w 0x4bc45383610cbe 0x2aec4638833071e 0x2b4c2ca80cb11ae 0x1c6c39f87630d52) (w 0x23643488aae80eb 0xcc438082630d1e 0x271c0738075046e 0xb541bf82ef1186)) (q (w 0x4bc0d984f90726 0x19ec5fa815d0b86 0x2b4c1b180090e9e 0x21c40c87630d52) (w 0x34c46380cb11ae 0x1c6c39f802d02ca 0x125c03280b681d3 0x2f541b088cb06fe))) (q (q (w 0x236410d8237082a 0x1c043058331065a 0x2efc3ad86910d1e 0x1aa4074818f0abe) (w 0x206400483630ec6 0x4bc33d874f010e 0x1c6c28e80d3071e 0x231c39f816502c6)) (q (w 0x19601680cb11ae 0x130c37d86150eb5 0x1a4c2618b60810f 0x197c6e98bc30f42) (w 0x20cc5fa88a700ea 0x32c46b8abb118e 0x1c6c28e83930e7e 0x271c07380ab1186)))) (q (q (q (w 0xacc1bf82ef1186 0x4c0fe84f905aa 0x57438d80d3025e 0x295466140758366) (w 0x86c01b84710d22 0x232055c65f0a3a 0x1b841da85ed1612 0x2abc348875908e2)) (q (w 0xd840558328811b 0x2ae463812f114e 0x1c0c131808d11b1 0x2ac11b83310dfa) (w 0xe4c46189c70b2a 0xdfc1798ad30ec6 0x206400484f9116a 0x124c0c781b300ea))) (q (q (w 0xb40328b5d0b0e 0x34c2e1838f025e 0x1cfc5fa816502d2 0x32c46b88c70e36) (w 0x23c445808f001a 0xb603880d8801b 0x2fd2006c3690019 0x31a431040658e7e)) (q (w 0x234c56f8d0680eb 0x2272046c8db11aa 0x229444f88a31496 0x2ae20a8330811f) (w 0x2612065c5951125 0x2752074c7430ace 0x36ba0b6c91910aa 0x1d0c37d417f8e2a)))))) (q (q (q (q (q (w 0xcb46c483308317 0x2dc2c38d4c8347 0xacc15b801909f2 0x81e2ac89d68393) (w 0x301a131c71f19a5 0xa4e4a28289839a 0x2502016c8e70059 0x5b2159c47719a6)) (q (w 0xff41f4416d9282 0xaca15ac6410c76 0x15642de42b788f2 0x73462942c18356) (w 0x5c52642c390b2 0xb9625284c685ab 0x63216ac44f05a9 0x30aa164c2c902ce))) (q (q (w 0x1dbc35d82d50b0e 0x11b4296898e8617 0x124c37285f50bee 0x30f455086108637) (w 0x292c35d831b125e 0x106439885b50ede 0x309c29f85f28637 0x112e33b899287fb)) (q (w 0x11b66a483511061 0x11be185857f133d 0x11ba25cccef17e5 0x1dbc361887b09f2) (w 0x36e4544446f8e9a 0x42c55a897b066e 0x125c2da8b3289b3 0x1654527455b8ee2)))) (q (q (q (w 0x179e3968c2c8bcb 0xfca307c81109e9 0x13ea308c4fb1af2 0x3dc5d8460f8c1e) (w 0x1c0c37e860e8c6f 0x19061f58ae48c1f 0xd8235ec71512d9 0xfe4198472d8706)) (q (w 0x18c119803887f3 0x1f2666c861e8f8b 0x3b4408c3870255 0x102c27d485582ca) (w 0x344440c48e193de 0x24009844f082a 0x11cc2378c6b0022 0x206247ec2730b6a))) (q (q (w 0x248e00880090026 0x248c27c8b9f10f5 0x1c42497cdef070a 0x3ae343804301d6) (w 0x1a1e473830f1245 0x16e42ea80eb0dc2 0x15fc16a8c6b0d76 0x1db422540eb8b0e)) (q (w 0x37bc491887b08de 0x23f4075892f0a7e 0x3ae3b884bb025e 0x1ccc1988855088d) (w 0x4bc07587090e62 0xb56396832c81d7 0x2dd2225c12f071e 0x3ac225446f8216))))) (q (q (q (q (w 0x634064818881d7 0x112e57182b88193 0xd9c1c2887b0192 0xcc4113844702ca) (w 0x4bc16a89230976 0x128455c476d871e 0x374c66084c690ab 0x4bc6f782d491cf)) (q (w 0x3ae075876d071e 0x15bc16acaf10999 0xbee3e982fa8edb 0x1c8419b8e1505b2) (w 0x16d444988d291fb 0x2384469492f8b2a 0x161c1da83db1612 0x18c0c780390abe))) (q (q (w 0xe1c43d81290102 0x13e438a87030976 0x248c40c86fd070a 0x97c10c4985888e) (w 0x1c04239860f0392 0x7242bf80c888e7 0xcdc122821906c6 0x4a423988d30216)) (q (w 0x111c4c28983014e 0xe1427c8701025e 0x248c07588c3125e 0x4ac26d808c8393) (w 0x5940768367070e 0x3409781c9002a 0xe0c2e180eb0e06 0x13e41868d02811b)))) (q (q (q (w 0x15fc22741c9816e 0x16c46ca44738b0e 0x11cc0c68091089e 0x183a239c2b106c6) (w 0x2ec02f460f8b6a 0x7ec09c813d01f2 0xc8412a84b90f22 0x42c55a8ae9066e)) (q (w 0x20b430788350946 0xa5c51744b98a3a 0x12e45c68649089e 0xd9c0ae816901ce) (w 0x12c42f883908e6 0xec42688430092 0xe1c09481c90012 0x1c040978329070a))) (q (q (w 0x3ac38a87030dfa 0x8c46cb895304e6 0x2e5a046c383011a 0x131460c8b3905ea) (w 0x235c660865f098e 0x2e428e88a7119a 0xbc0c7855f0393 0x86c461801d0066)) (q (w 0x4bc1c783610652 0x3343b885f4803b 0x169444940cd831e 0xa1446983c105ee) (w 0x13403d8ad1098a 0x374c3c081c91982 0x229c46688d70cbe 0x311405c87cb025e)))))))) (q (q (q (q (q (w 0x60c00c867b0a3a 0x39c066855f0b0e 0x4a41b3815d02d2 0x90c00a81fd041e) (w 0x21ec194821b003a 0x24bc1c284f9070e 0xe3c09788c306c2 0x248c04680eb0e2a)) (q (w 0x2af45ba401d8706 0x306456c82f7105a 0x1d641dd84c71026 0x1bdc1908b630c42) (w 0x374c5fd8cc11876 0x201c1d187210cbe 0x8ec20a88531046 0xe141358c770436))) (q (q (w 0x1c5428e838f025e 0x741c18d9712a6 0x150a00ec0eb011a 0x165446989ef11c2) (w 0x4bc2b78cfb1612 0x235438186fd0976 0x2040318039076a 0x4bc22381291032)) (q (w 0xd9c2258b5280c7 0x4bc031816501da 0x18e38184bb071e 0x1e8c63d86f90671) (w 0x2af400387ff05b2 0x2efc07c8cef11fa 0x15bc3b688c711ae 0x73428e83930e42)))) (q (q (q (w 0x21ec05c806303fa 0x1c541398385070e 0xa4c161892301d6 0x7446a851d1186) (w 0x13141dd8c7a80c7 0x30446668cc10ffe 0x15bc45388c711ae 0x2e439081cd0a3a)) (q (w 0xb0c149806310f6 0x147446a89231186 0x18e00e80eb0e2a 0x91435f866d0c89) (w 0x1bcc4e2833912d2 0x157c696875b01f2 0x2e9434883630192 0x2dc05c830d1356))) (q (q (w 0x1bf4380891d10b6 0x215a040c387070a 0x1c0c37e804b09f6 0x11241da87c4811b) (w 0x3b43788b1f098a 0x1a441b18b6b0192 0x2dc04289ab174a 0x23f4080810b011a)) (q (w 0x165417a876d01f2 0x33ec1c9856d188a 0xa4c04081cd0ade 0x147425d87210586) (w 0x8c413989530e06 0x31ea040c387070a 0xf041dd877d0ffa 0x1d6c3788741098a))))) (q (q (w 0xd8c0648b1f0a8a 0xc344d58ba50d22 0x23bc2b780b70172 0x23b441c88df11ca) (w 0x1c5428e84bb0102 0x3ac1c383850462 0xe4a040c063003a 0x2c5c19b81b308aa)) (w 0x254c45d801b1452 0x19b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76775054551657472173531254),(3,19948751929819157265170436),(6,69824693149721),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(14,77078245385865698189254681),(18,1967621538213660038748085652979725),(22,515043811100873989199422914694),(24,8412670130557251231768),(31,212949262803023434589264822288),(32,531481937547378695),(33,15906726042),(46,9740205143287027277828),(47,9740205152083120300036),(49,631424984614659402805524570137),(50,8523792463),(51,1144037463540572278),(58,17282012691426659095524608977703845892),(59,73752887684684622807498917),(60,12953395364),(61,900812294652502148),(62,100067035119783),(64,631424984614645892006642458649),(67,302093036623936572578303721493),(70,1103503964563890262),(71,75563619677574955384094748),(81,14942214005766452543494),(85,16375758888),(89,8523427205130032324742),(90,14647039066893768007684),(91,95668115996806),(93,4362215433),(100,120956816408721),(101,1004350551364132889),(102,2497920327510770009921297810412310285777297433),(105,1008876143438897217),(107,1153052362330144913),(116,51683154108442),(117,77078245471434091109294105),(137,125357748199527),(138,10256777031044749778962),(139,10256777044239291965461),(140,117108659921043),(143,110512529809561),(146,945856537733341331),(147,118209782194323),(148,819742003801809042),(149,963870386419859607),(150,963870386419851410),(161,118208037306515),(162,3837377684775725506565),(167,788225053888381068),(170,134155788025989),(171,89070643503128),(182,529870376669163829950157144080),(191,1876101),(197,531478638207057970),(203,572022027553333275),(204,534852968530387177594783252633),(207,73752740128746430969446552),(209,1098983874409898136),(226,981896880563921043),(227,3579091737048842248221),(233,954832945628586008),(234,1947304459941199242945950717706246),(236,869290396399935622),(253,118477608307068424572575750),(257,995412627248357523),(259,122606016749714),(261,29620711947609596695445539),(262,609136625549358428175966994597),(265,396363501955981341),(266,14295769271),(267,126459139874987),(273,148380726074083323128878091581093799051268),(274,436900846807261205),(276,125357748953229),(282,1044961020786090153),(287,8707894651364685750405),(299,8523301091694068703366),(300,10847144907794660253730),(301,2068969203979851894350259825983492),(302,490940743599931460),(304,125906967478336),(305,423386749323616326),(309,819750800968704162),(310,4685909893919766388768),(311,1035927981531660455),(312,1035927981531652258),(314,1040463),(319,4095645584566042001416),(323,160626238498417080042890779954383341879300),(324,436897547668693017),(326,12282339497),(327,4353679326865300561939),(328,9076626847212655263888),(329,1008854700344746009),(330,1026937271796375576),(332,1098999269787607241),(333,163418362088262686699541282820),(336,954846692409614360),(343,1058442681066487971),(345,7895737939986670592079),(346,807172572984494191654444777481),(347,963835197349601359),(349,990887036314665093),(350,16376062105),(352,123160269340827),(353,1008853050137452551),(354,90716622331972),(355,35667112131297494145056841),(356,71636972365942648028242067),(362,240188176162224694735036162068),(370,414381199403425812),(371,77380624464303882124443856),(372,12953354393),(374,1144045712696983723),(381,1765437995051450384),(384,869292046472691846),(386,869292046204256390),(388,106114751643782),(389,42540468498610616692500909568696778909),(395,1112518865903722660),(397,23386869882630172507725210990989317560750933524566),(402,1801469541184978962),(403,73752887684684622807498925),(411,3691298838),(415,31434100668023791245598745),(419,633897239908037660842060873760),(426,2576128492272046993798200480104454),(442,106115154182278),(443,1153027619761160326),(452,140200014643334),(463,2023608),(465,89070240825411),(470,887298196832829572),(471,109412279795844),(472,950348591616016516),(473,1022406185653944452),(482,11953868503918762827780),(483,11953940561512800755716),(486,69823436044571310682349701),(489,5152044032257279179542126351687710),(491,15369314457),(493,1026937276964864197),(494,604184865318429938479321612420),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(500,179226167279687),(501,179227241021511),(502,179227241136199),(504,14362935495),(505,15436677319),(506,15436792007),(508,1098935490461843524),(510,633893310382813301946463813784),(522,11074158632),(524,129754184655011),(531,74356870952116172817948790),(540,141302278127799),(541,14942340130748496445506),(542,252565762539074205341745987588),(543,923326993851793540),(546,218258830065735),(547,11342749842),(548,986377388634980484),(551,128657491853447),(556,468429892825489444),(561,1153052362061488304),(566,135252212244520),(567,463918594066292761),(574,1031445275377049801),(575,15772475565),(576,7563957798874498990237),(577,125905155538984),(580,18445188629502782599727253331441336326),(582,1513254010118275088),(583,1513262256791060496),(591,1008921229187940496),(608,139649319379070),(613,445906946349367316),(616,120960776315076),(620,1967611635298140824012763588403204),(627,572013783363805225),(630,9003020009405420814432),(633,999917878962077846),(636,1013405584475791494),(640,463922444504834121),(642,606660745470301217837006905369),(643,100066498158646),(645,4685909894469454659609),(649,31435797989182994966454308),(651,26598397394068873771425814),(656,3578997135614587117588),(669,4685909894469522038815),(677,1270067323734286354),(680,9076793500193768792262),(685,1148541614467653792),(690,4685909893919765954589),(694,436899747295928337),(698,67707668097119942616522906),(710,123160135106716),(713,1099004218328064201),(723,531485782616457263),(725,12953190534),(726,12913288357382577635358),(733,1153061708313092311),(734,1008928926708973726),(735,1144037465621479582),(736,1144036915530088606),(740,137490194991707618019397394700318451892230),(748,1098997070764351684),(749,15053020595190753755202),(754,122601385664534),(755,396364600662482969),(769,4353900032386247475235),(775,9408942985959515545750),(776,74357535124988017411506326),(790,1062977070777794724),(793,553993337607725124),(795,47834460299289),(800,807172572689278726433300611094),(803,1071984270166769830),(805,8781690628810659405990),(810,495452590638030889),(832,499958389490360388),(833,436897547735506969),(835,11879653534),(846,1067479020399337635),(850,8523620439),(857,1648386740300103782),(858,1648378493627318318),(859,1648386740300103726),(862,134705610276964),(867,1144045712696983726),(874,12282101894),(875,12953428137),(876,1125988427864604806),(883,4686026994657910317094),(886,797228950245154852),(898,15772000410),(899,135805525647535),(917,67103352950386161659338793),(918,1148523470512259224),(930,15369183272),(931,69826908004443),(943,12282265753),(947,8523726942),(948,3837319124235667931153),(950,29319698135439691074445332),(957,10219793473103403728900),(958,14352044320389790793794),(959,14499438098204019703812),(960,14647012050793696116740),(961,1582191373794258791636246970105860),(962,14794586003383372529668),(963,14794766178158820032578),(964,14610172612439680614406),(965,15089733908562725355524),(966,15089787958356128956422),(967,572022031244517414),(969,3252489),(970,3318025),(971,3350793),(972,3219725),(973,14351918195407746891782),(974,14462598659850004201478),(975,3187039),(976,1159776239023060614091099775593485391796158468),(977,3726679202636424093732),(978,3763523139640452431888),(979,531485236082286662),(980,3219773),(981,3252501),(984,76774648763836190732468350),(985,572022027553480751),(986,3350807),(987,3219739),(988,3350811),(989,67707705076180880800809107),(991,50033685340228),(992,3318049),(995,3350821),(996,486445941139406884),(997,450567),(998,2679079),(1003,14499618272979467206722),(1004,3252551),(1008,3350845),(1009,89070240825351),(1011,3252549),(1013,3285357),(1014,3800484190580187258921),(1016,32947139744651717431099458),(1017,33551602663466231138893870),(1018,14610298737421724516418),(1019,3246955742287815188500),(1020,3285359),(1021,1126019765019836562),(1025,3318097),(1026,1416241615949024695872086655212401595296907270),(1027,89070240825423),(1028,21103969179243074333889424598728458270),(1031,97318390186118),(1032,1148535564938707095),(1033,900808995714924616),(1036,94568872820868),(1037,756693807639068712),(1040,1144003375592931454),(1041,1026909785281298532),(1042,729668911339962396),(1046,1035916984536039526),(1050,963859390498111574),(1056,954852191243370580),(1058,864780198695960640),(1059,118208037331091),(1061,1144020417888829534),(1063,140200685731974),(1065,819744202422255670),(1066,9076766467046702309459),(1082,729666712316706840),(1085,17113940102),(1097,423386199433338905),(1100,1053962173263609884),(1111,16778535071),(1114,11879587974),(1124,8043699256026075586624),(1127,106114751766662),(1136,631423777164772998001934770326),(1139,141574248008756772039078759794170803683344),(1147,69825498636343),(1150,163424709723650972742169182212),(1158,73752592523240602730545284),(1159,633902378359527612239668691078),(1160,9408879919619665952902),(1161,1053962173800874068),(1163,8043735291420164317268),(1165,986377389238960260),(1167,138003206545613),(1169,1409159),(1171,554661217051602066314928128133),(1173,9371936876480968237182),(1183,1148524020200898694),(1185,1062944630419726469),(1187,11611218073),(1189,534850852282905445654659661958),(1191,7563944286425543966854),(1193,11611168925),(1209,8449599696438547857609),(1210,123159665344601),(1211,64876756525078),(1212,423386749323370518),(1213,436897548205482015),(1214,3579060208551909056537),(1215,64877830266918),(1216,495453140528062505),(1219,14295572633),(1220,7099155351487940967603626408411166),(1221,1062946280693784716),(1222,1049465170437709989),(1224,23575861470592067547824134),(1226,2150158270771006118228631549427716),(1227,9866318133053364789085897089490891231131871526916),(1229,77077212341178725563400278),(1230,1026915284316102803),(1231,9445746397716004733073),(1232,127558718603437),(1233,9408884439712303358135),(1234,14295769257),(1235,905318643394617489),(1236,436900846807285789),(1238,16375947417),(1239,396363501955948564),(1240,47834460299284),(1241,126457260343401),(1242,123156644962400),(1243,1098999269854716051),(1244,9076798002144061595846),(1245,117661167190105),(1247,35667370430758769427669033),(1248,9224371956933029675167),(1249,9076798002144061595798),(1251,100065961246871),(1252,9076770979996407218326),(1254,9003024536647971258525),(1255,1098997070630109253),(1256,1098997070764351557),(1258,2150158270771006118235229424582662),(1260,1031434826929193113),(1261,101715093749800),(1262,436895897662758932),(1263,117108324352147),(1264,954858789118541908),(1265,9003033546046450606276),(1266,56631627382820),(1268,125355668316260),(1269,11879653440),(1270,869289847181066376),(1271,9408839395470833500310),(1272,391859901389021204),(1273,47834460618772),(1274,8707908163813036957892),(1275,7416473913328426647685),(1276,1098999270056067285),(1277,9408965511654636404899),(1278,9408947490659057287334),(1279,1148544913740734662),(1280,819750800968704165),(1281,77380661420849021799080155),(1282,1098935486434820104),(1284,574469467638996418572978274436),(1286,8412580045369423429668),(1287,8486529200179114410020),(1288,8523368657784919367830),(1289,1044936280230928520),(1290,16375980195),(1291,9003074085041173471428),(1292,1108004270019068039),(1293,10256772556582583205911),(1294,1053962173263970376),(1295,10133889062),(1296,124809335472341),(1297,7859218286896569565320),(1298,1022374296796299300),(1299,50583374045204),(1301,1013420427614150680),(1302,1148552060566388919),(1305,134155788026025),(1306,1099008615502201037),(1307,129757943210147),(1308,117108525678739),(1309,3246874668697624141832),(1310,1859748),(1312,1745060),(1313,8523395679382683590806),(1314,7969930299079227113481),(1315,9076798002144061079635),(1316,553999935549767716),(1317,1148555359436939479),(1320,139653010940059),(1321,887299847174111366),(1322,59380540940324),(1323,1076457628526428294),(1324,9408879927316784357544),(1325,1099007517265797316),(1326,1053968771273293926),(1327,1108014716520554694),(1328,8634058123378244501636),(1329,1035953819450753126),(1330,1144031413609152577),(1331,1004400035360940166),(1332,995382389537726610),(1333,3800358072196287201288),(1334,3800484172986323378212),(1335,64874877435911),(1336,56628540227625),(1337,1040457422434017446),(1338,968375087236694169),(1339,328785314464317460),(1340,9261256435132012273865),(1341,35667149065323534627561513),(1342,8707786537483153735837),(1343,1099007517265797284),(1344,6161744002556537643078),(1345,3136275277845557878804),(1346,3578997135614385790996),(1347,3726656682439263985684),(1349,31435797948646748888268820),(1351,3579051192003785310228),(1352,1053968221517553861),(1353,7969961829224420925593),(1354,486445391383535689),(1355,414379550068875332),(1356,17047142519),(1357,1153052362061512813),(1358,3579051196402905620505),(1359,1099008066954502308),(1360,1876141),(1361,134153371984036),(1362,15369511081),(1364,118207836004499),(1365,9003042551046480666758),(1366,70125113957525223174881433),(1368,3579082729849251667993),(1369,463926292795432998),(1370,47832447205401),(1371,6612357716075587688611270137028643),(1373,67076987985997),(1374,1582191373794443236556237485244420),(1375,553993337607725076),(1376,436897548071485460),(1378,3726638666391285735444),(1379,454911396825079828),(1380,116558433886297),(1381,1876132),(1383,71939609662749817773015190),(1384,9039904513445946638473),(1385,8523792478),(1386,7248511027),(1387,4353868500592994476102),(1388,1148552610657673382),(1389,905324691513983121),(1390,120957017759891),(1392,140203236565190),(1393,129207650459860),(1394,4353827965997123420182),(1395,8707655931444424056965),(1397,65289927187904618030112904),(1398,109962438172777),(1399,633895425966095133300089233584),(1401,125357748199465),(1402,8560284664479895593158),(1403,131400163344502),(1404,3732359554130909325815017267413062),(1405,1053965472738410592),(1406,1062975419295539364),(1407,9076798002144061104275),(1408,3837377677628765667349),(1409,486442091976237076),(1411,3691397142),(1412,50583374045252),(1413,9445602257235738886297),(1414,995415378645057565),(1415,9445881510651823202480),(1416,122604070322294),(1417,1153052360249286801),(1418,1013416031379890336),(1419,6420246148357993767059),(1420,14362787959),(1422,1745080),(1424,69826908004439),(1425,87971601817740),(1426,123155503587413),(1427,15905800284),(1429,69218936178207302151905319),(1430,572024230804987995),(1431,8523395679932774949014),(1432,1053962173935091798),(1434,572024230804463647),(1435,123158724812885),(1436,1026930677746671685),(1437,35666890761363059643064389),(1438,9408902454662783312048),(1439,257522056942901639629253148693),(1440,1058441031597719692),(1441,2576128491667288936085706539925510),(1442,1071986468787331217),(1443,9002979499001893167261),(1444,1153052361323290800),(1445,1071986469458567338),(1447,7969898764534040232089),(1448,8191327264457341984921),(1450,995408229403304106),(1451,117657945448533),(1454,128657491853484),(1455,9003002017000365564103),(1456,8523710556),(1457,486445941139071012),(1458,1099004768015925276),(1459,486444290798067748),(1460,31435797948646749693878342),(1461,67077457846357),(1462,468418894219214865),(1463,3837386668332527419400),(1465,14966317174),(1466,56628540153878),(1467,1157531217576067100),(1468,9003002017000365596813),(1469,8781695141208057897161),(1470,4353927054535982620710),(1471,73752334255336413428293802),(1472,8744639491584524615813),(1473,7416383839136856023180),(1474,1108014716319080658),(1475,67103352950441143751065734),(1476,9482689409513252151436),(1477,1144024266716463193),(1478,1148547113099509926),(1480,8264871011734195830873),(1481,123160269373633),(1482,7895936130260004798553),(1484,1148545463832068262),(1485,1148544911861424294),(1486,3286111874179291240596150509764612),(1488,1582191373794627735529869023584265),(1490,6494033130150792765585),(1491,117659959255191),(1492,1026943871617933408),(1493,1148547113166889158),(1494,3394597273063909392389),(1495,1582191373794258791633498526580740),(1497,116561655046169),(1498,129208120172745),(1499,999917878961684551),(1500,30528623955072464741277704),(1501,118781315506006526395465732),(1502,1053962173263904832),(1503,414379549934166035),(1504,3837107435809445978117),(1506,3579064689608527872017),(1507,117656267997263),(1509,8412706199493961580701),(1510,463926291654434857),(1511,3763460089245669244944),(1512,69827176439895),(1513,2576128492272047016320048250077190),(1514,463926292661215268),(1515,887266307975430180),(1516,74357424232824702296596630),(1517,436895898602283033),(1518,1053962173263822902),(1519,1008892082800304153),(1520,9002839827479523565576),(1521,262470492148165809933201719312),(1522,48380189507591),(1523,436896998315237401),(1525,9003074084491283243209),(1526,436899197540278292),(1527,1053962173263708200),(1528,12349448325),(1531,144295509941990372889344758557740498059280),(1533,35736879570961),(1536,1144019870683160640),(1538,4021804587618616844308),(1540,75566940622965967837773956),(1541,240188176051341563911030865924),(1542,831925026245498467605738160144),(1543,3579082731499056005151),(1544,3247009785483343634437),(1545,48380659310599),(1546,3579091738698311180320),(1547,3837251552646923583513),(1549,123156376092768),(1550,468400752277372933),(1551,14295605381),(1553,134153372098724),(1554,486445941138989091),(1555,9445746397716005068960),(1556,3246811620502199762961),(1559,3579060193705750372372),(1560,905319193217540233),(1561,7231902889800170012805),(1562,3837377657284981891077),(1563,9003074083389556687011),(1564,807172572763133262769930436646),(1565,2393517471826331020040672383205380),(1566,1148552060566462679),(1567,564532698138107373520033136656),(1568,53835762298057024752476861734204940308),(1569,100063477383175),(1570,50583441154115),(1571,53332488683599),(1572,31435318297265438485454873),(1573,75566940555442764249710789),(1574,8707687456641480106118),(1575,31435318265738591692202009),(1576,3579064697305511960584),(1578,572024230805069871),(1580,15369511095),(1581,1819489437118480400),(1582,31435797948646747076198405),(1583,15369437357),(1585,1071983718397567139),(1587,386269332112014665571836854288),(1588,250093812170447533423001124868),(1589,1153061708850094302),(1590,486447590608248900),(1591,33551602663466231138893873),(1592,499956736397221924),(1593,4501537032622934736915),(1594,436899747295649815),(1595,864791195288895640),(1596,8707732492637753811089),(1597,831925025987217026776547139600),(1598,15504023725),(1599,8523404677778193956936),(1600,633902075020948267349203140680),(1601,1044962120432017571),(1602,8634107672321068671133),(1603,125905625456786),(1604,32644834507276465109377092),(1605,32644723786277426981052457),(1606,1130532164700119237),(1607,1153027619828375712),(1608,69827176415287),(1609,8523595831),(1610,3837386668332997222408),(1611,1053967671761666148),(1612,463918595274367017),(1613,47832447107097),(1614,14499438109751106387972),(1617,262469585527588075253608267780),(1618,1107986124788408470),(1619,572017631654502425),(1620,3246811622151735681029),(1622,38387305919409498479984711),(1623,134152768037033),(1624,783714856385847430),(1625,2109625640120602663034315274764292),(1626,9002970490153102508185),(1627,9002979499002228711620),(1628,250093207781369743351019282468),(1629,9445602261633785372817),(1630,53330676416537),(1631,35667370430758769427931209),(1634,436900846740365337),(1635,9002984002601856082053),(1636,9224480056519300014290),(1637,16376062121),(1639,9003002018649968648388),(1640,1022412784468844706),(1641,4353854988144777797702),(1642,1998885),(1643,887268507200036962),(1644,7248568412),(1645,1053962173263577112),(1646,6161744005855139651654),(1647,436900846807261209),(1648,1098995421160382533),(1649,486445941139406916),(1650,554002134774620228),(1651,2150175607069896720337866078683142),(1652,1112523262876360900),(1653,999917878961954963),(1654,973056536625205464232729034756),(1655,118780098020886115820675078),(1657,9003056068993060806852),(1658,9408884439712303333544),(1659,1582191373794627758048966672064521),(1660,436900846605959193),(1661,436900846606229529),(1662,3800421132487614603289),(1663,2393542227302386215730607370190868),(1664,2555846082063747991168796903096350),(1666,1153061709118496927),(1668,69823915659915026832359586),(1669,7711207445555250233352),(1670,9002970490153370943645),(1671,8523792494),(1672,923333042709495965),(1673,1108014716520554662),(1674,1744933),(1675,999917328065290387),(1676,1013428127954141341),(1677,4353900032388126613551),(1678,869290396399902854),(1680,67077390770268),(1681,16375980165),(1682,436897547735506965),(1684,968391031162069145),(1685,32644834507274265884655636),(1686,486439343197167636),(1688,16376144025),(1690,1026937276964839561),(1691,9076820519591300816919),(1692,990909029500354713),(1694,3578997148809330630676),(1695,70125113957525223174865049),(1696,140204578537635),(1697,7896071203610115440665),(1698,807168341448910074680627986440),(1699,7951019038277249810684646955024390),(1701,14698250387),(1703,328789163828871193),(1704,139650325790804),(1706,4353827965996116385811),(1707,69827176489007),(1708,73752887684684622807498884),(1709,950352441181880454),(1710,9076770962951963353238),(1711,633902378359595186578265948374),(1712,69826908110942),(1713,572010484828921881),(1714,9076766467046702571603),(1715,1764762774113129236898307928883204),(1716,134155787927698),(1717,2150185509078721673959301611405318),(1718,31435650374687562141933576),(1722,1876152),(1723,9076870068535265927331),(1724,74357535088955371766227094),(1725,9113745520839739326618),(1726,1144042962843959422),(1730,6789163013784072274065),(1733,125908377075876),(1734,120960776315090),(1735,139649050886270),(1737,869287647083937937),(1738,999920078253867165),(1739,123706669244563),(1740,120960977182860),(1741,572013783833567273),(1742,77077802695573816066187432),(1743,3837251556495415623705),(1747,1008922873286893592),(1748,990898031430869132),(1750,990911776400056467),(1751,16376438917),(1752,7379517314305567694857),(1753,972888033719558289),(1754,13540261456164526620678),(1755,3246811622151467221009),(1756,3579064689608527888401),(1757,27448049692),(1758,32039854985043497655468060),(1760,33551602663466231138893863),(1761,120957017776285),(1762,436897548071370772),(1763,3984965149813551734804),(1764,486444290798067732),(1765,15771918490),(1766,15369674925),(1767,1507365),(1768,828721712044220508),(1769,31435797948646747076239365),(1770,8117486221324723634308),(1771,2023588),(1773,62870636594534725597626501),(1774,14295605411),(1777,743153319124181090),(1779,6644228134),(1780,35666558697448435058401305),(1781,1026937274548166740),(1782,1153052362330144817),(1783,16375980201),(1789,531454995149824019),(1791,64079451742694310860136532),(1793,963835197349601287),(1794,864791195691499647),(1795,15436914790),(1798,125907034775718),(1799,1144005025934229630),(1800,12349227048),(1802,118781315506006525321723908),(1803,9002970490153102155909),(1804,468429893161033796),(1806,123155772080193),(1807,139648446742593),(1808,116558702215233),(1809,729668911339962433),(1810,14295687321),(1812,1008901435360952416),(1813,87421711753356),(1816,8449581680390435315910),(1819,16577388697),(1820,118761685704857),(1823,126454307012673),(1826,972878684850667655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2297552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304427d84d91069 0x4bc0948415075e 0x39e0e687030dfa 0x4f407c827711f9) (w 0x3b40808337151e 0x15b42ca80e702ca 0x15bc67d8393188a 0x31dc11d80cd039a)) (q (w 0xe3c09782c30526 0x3364a987030a3a 0x31ec31e84451001 0x1c742fe8b0104ee) (w 0x23c4547813d09b6 0x32f456c81010256 0x214c471816501da 0x2e410d823b0f46))) (q (q (w 0x15bc05b865f18ee 0x20e445488ef039a 0xe1c13580cd11da 0x14741c7812f070a) (w 0x2044a987150e06 0xe0c00e80eb00c6 0x18e5fd8c3a803b 0x206190800716c5)) (q (w 0x1f5a066cc75007d 0x1e6c612859b0d26 0x1ffc3fe83c10f02 0x2c0463d84c51002) (w 0x2efc67d827b00b6 0x39e17b851d0ade 0x1fa426480231939 0x379c19c82b50df2)))) (q (q (q (w 0x23c4c882db05b2 0x42c44b882b1122 0x4fc09c80bb020e 0x170c390851d001a) (w 0x3ae1b4839304e6 0x42c44e8a4b0c1d 0x2ec17d415d8202 0xcdc09e8e1505b2)) (q (w 0xe4c415889102ba 0x147407580f90662 0x222c11882730e42 0x371c45040eb86d2) (w 0xc6c32b86910d42 0x23c2ad8895070e 0x2234085815d113a 0x22820aec7710b86))) (q (q (w 0x8c32786730102 0x131c264829f0eb2 0x91437c8323009a 0x57419b833b0276) (w 0x20ac448851d061e 0x8c4139888d0e42 0x3ac0d9800d1116 0x1412040c369111a)) (q (w 0x954451808f0cda 0xcc470a833703f6 0x3ac04080f90262 0x20ac448800d0462) (w 0x2234390888b112e 0x145a040c5c306d2 0x2fec1c982f7157a 0xe443c1833e811f))))) (q (q (q (q (w 0xc8c190808f0372 0x228432f8dd300c6 0xd844448c5f17f6 0x224428e838f025e) (w 0x3ae4468721112e 0x228c14f86511501 0x150c5688a431af2 0x227427d89ef07ca)) (q (w 0x1c0c45081010216 0xcc455088fd0dfa 0x1db42b6859501f2 0xe4c2b78cfb05ea) (w 0x8c40408bdf113e 0x223439080eb04e6 0x224428e84bb025e 0xe0c1b4888b1056))) (q (q (w 0xe3200ec74d003a 0x53c27c818502c6 0x208411d808b18ee 0x2064a988671b2e) (w 0x208420584171865 0x13d40a184fb0a86 0x23f4080810b12ca 0x68c07c86fd0e06)) (q (w 0x12ec460876d0462 0xe4c4a9892910ca 0x16542b7856d039a 0x236c040896b19f6) (w 0x74479812f071e 0x18a075c51d001a 0x3ac608808f0642 0x2a64040896b039a)))) (q (q (q (w 0x25441c7812f11e6 0x3446d851d1252 0x335c01c4063803a 0xb2c34880d119b2) (w 0x161c6be82b105a2 0x61449581690abe 0x1b5446081eb0cbe 0x5fc194896f06a2)) (q (w 0x365c410823b0116 0x31ea040c95310ce 0x322c3788cef0ffe 0x2194696875b184a) (w 0x15bc006801d1252 0x4f2047c51d0cbe 0x2fdc67380e7019a 0xbdc04786930d2a))) (q (q (w 0x32f45fd8bbf19f6 0xa34460865f1ba6 0x7342b78aa112de 0x18c199808112d6) (w 0x24a44a8886511b6 0x387c28e800d003a 0xd9a006c01d001a 0x2bea00ec3850572)) (q (w 0x2e6a031c5890b02 0x2a44679408184ca 0x135464284d2811f 0x39e2c08d98819b) (w 0x2342075c1690311 0xe146684131801a 0x89c223816506ce 0x1d3444587111482)))))) (q (q (q (q (q (w 0x1c5c256873106d2 0x20444ef415d8262 0x222c520844702ca 0x4c4097815d06d2) (w 0x11ec6da86b68263 0xf9c32b863c82bb 0x347403341b98e3e 0x14d40ad41c983e2)) (q (w 0x7f638b8cca83f7 0x332213dc34313bd 0x4941d642938e92 0x19444114125815a) (w 0xdc1984297905a 0x235c4f288d8853f 0xae635f864c856b 0xae2161c0471c89))) (q (q (w 0x59400e42fb8e5e 0x4c4436401d8e9a 0x90c4c382430706 0x14d44e6431b9482) (w 0x37c37d433f8e2e 0x7c07f80e101bf 0x2f3a070c139027a 0xe4627084df0222)) (q (w 0x105e220844d0d4d 0x28ca222c72f13f9 0xdbc0ec444b86a2 0xac446782ce88ab) (w 0x12e604285aa88e7 0x1c4226cc4ad1b19 0x1d0469044f98e9e 0x242439180008a0b)))) (q (q (q (w 0x145e60080668003 0x32322adc7a906d5 0x1eec422459b8e9e 0x241a2d2cddd1a46) (w 0x183e35486bf0caa 0x2eb2353c65b1b3d 0x344212472381f2 0x1f161f28a448edb)) (q (w 0x2b92274c4e907e1 0x2982087c3eb021e 0x16aa408c3d10792 0x13da44bc3a103de) (w 0xf8a467c4b5023a 0x98a01ac03508d2 0x279448343e38a06 0xcc408e821b1422))) (q (q (w 0xed470b8ddd108a 0x231438b84ad09aa 0x14ac26a83cf120a 0x94450f48fd8e2e) (w 0x34a439888dd09ee 0x9cc48383f30002 0x145a000c52b0b86 0x439a85c30526)) (q (w 0x16242c08bbd11fa 0x38e438b852b09a6 0x1cbc14940018a56 0x24be68a8a0e91fb) (w 0xf3c47c8de70371 0x23f44838251125e 0x16242c083b5177a 0x237438b84d309aa))))) (q (q (q (q (w 0x2f2a497c9010706 0x2c74388814d0c0a 0x1c5c2c0874b09ae 0x63a4c1c72f0a6e) (w 0x135c58e8469029a 0x1a3a4c2c7170b12 0x2e346af807d0da6 0x1d2430586c51756)) (q (w 0x26144c1872f177a 0x23e41f88c99120e 0xe0c46e892f0a6e 0x4480871f00ce) (w 0x2112000c5c304e6 0x12c438b8ddd1a46 0xfa000c001118a 0x2d8201fc7a504a2))) (q (q (w 0x2312369c62319c2 0x170c38b80010b4a 0x2aec1dd87a08003 0x174406282848b4b) (w 0x33e202ac1cb00aa 0x15bc40283550376 0x24be6388762900b 0x1e8430d8055100a)) (q (w 0x374c55d85050b4a 0x2efc55089050cbe 0x1c6c39f806710e2 0x20ec47d88f51212) (w 0x23fc2b785150b86 0x4dc60648058002 0x26543c08bed1002 0x2efc13e8285048e)))) (q (q (q (w 0x289c680424780aa 0x172c2e8813717da 0x156c3ff48018a2a 0xb641408801091a) (w 0x15bc02a809d048e 0x6ec60642478a2a 0x1f443ea879b1006 0x17440dd88008ab7)) (q (w 0x4dc60747d18a2a 0x2f8c3fe8bed0f36 0xbf414287d1091a 0x186c02a82470ab6) (w 0x145432f8bbf0f42 0x2a8448242478ade 0x23d443882470ab7 0x23fc0b9883b11f6))) (q (q (w 0x91e402875d0002 0x8ec4a181d7124d 0x2d43de406980d2 0x3043c181d10502) (w 0x12142e585d1032a 0x23ec47a860f0dbe 0x2b5c480419585ea 0x191c4ca83e507de)) (q (w 0x29b41228249120e 0x1c84307819504fa 0x1e8430d838911ba 0x23d44a9884501b6) (w 0x5cc41d883d11f6 0x269c09788050ade 0x197c2e1869100d2 0x145447c8aa1120a))))))) (q (q (q (q (q (q (w 0x205a034c00111fe 0xa0435b80bd016a 0x2d61288a6d18e2 0x87430d8cb30989) (w 0x2d632a8251016a 0x241a0cac83d0711 0x2374034866b016a 0x2a84482865f032a)) (q (w 0x20ec123812f134e 0x447f856f0a2a 0x1a647c88050eba 0xf0c10f8b3f1515) (w 0x447f856f0a2a 0x1a5403440b58cbe 0x1a62ad8693016a 0x14540b9812f0b91))) (q (q (w 0x2efc2d240b58ade 0x2d44388dd30eaa 0x1a43318aa1120a 0x145441d88fb11ea) (w 0x1a600088ff0ade 0x5942218ae31ba9 0x145c130817f003a 0x23120cac715057a)) (q (w 0x1cb46ba406980d2 0x241432f899683af 0x2efc26280f903ae 0x1bc43a087431a5a) (w 0x21c45b0890916d6 0x9cc41d88fb11ea 0x447f856f0a2a 0xf046de41d780d2)))) (q (q (q (w 0x1bc43a08743098a 0x5cc47d88f516d6 0x23fc2b7851500d2 0x1bc0a840698002) (w 0xcc41178194848f 0x1a448287151542 0x62e1800103ae 0x3a034c69d186d)) (q (w 0x29720cac6990d3e 0x20b20ebc7510e9e 0xcc4130c23b0456 0x5408d8bd88a2f) (w 0x183e1b489068ab7 0x236234ec38312e1 0x23623dec5c30f76 0x228c3de87d18a2e))) (q (q (w 0x19c4ad871706d2 0x1a743ae871b01a6 0x1f4234ec9070b86 0x298c19547bd8e2e) (w 0x221401883530e2a 0x241c3de895b001a 0xd4c6ba403192e2 0x38fa3fec8850f7b)) (q (w 0x1ff414a84b1067e 0x1a744b48907110a 0x2d92018c03112e2 0x344ad871706d2) (w 0x241c018869d12d2 0x251c46c40318706 0x1a7663887f2867f 0xc23fec5051329))))) (q (q (q (q (w 0xf0c3c0403186da 0x20163bb89689003 0x23624c1c5711561 0x1af419649858626) (w 0x263e36b88d8930f 0x1e6c3be8c550b59 0x114c1e387e50f3e 0xffc05f81070046)) (q (w 0x2fb455f85cd1306 0x3dc09f813913ba 0xf1e2b8851d0e42 0x1a7235ec6bd1a61) (w 0x1a4c56987630b32 0x1c8432f8b6b0d2a 0xcfc45f469d8e7e 0x2494174821b0d3a))) (q (q (w 0xc447888850d7a 0xcfe196871712b6 0x218c19f893f12e1 0xc2219fc805073a) (w 0xdcc4b8469d86e2 0x218c2d546bd8e7e 0xcfc4c288968f37 0x2b6a19fc863110a)) (q (w 0xeec19c8939048a 0x1e6c26384cd0df2 0x147401888f10e42 0x1e7e19f80f70af6) (w 0x197c3cd80b911cd 0x15ec07b879f117e 0x147401888f1129a 0x9243fe479b867e)))) (q (q (q (w 0xce44a6892510c2 0x37023cfc7210df2 0xa8a3fec7630a0a 0x32ec038876b0c22) (w 0xdf4398884f060a 0x1e7c45f87fd12e2 0xce449c8101048a 0xf041dd83c30676)) (q (w 0x258c25086f9094a 0x218c51384c7099a 0x1c845df86bd124a 0x76449f43058a3a) (w 0x2052308c86306f6 0xb7c35a86fb193a 0x2d843b185050c2a 0x2494430861112e2))) (q (q (w 0x131418280f90d7a 0x1052308c51d0e42 0x4cc4b182810286 0x184419b81010216) (w 0xc14194821b1602 0x23c419f879b1146 0x2c5446c41438062 0x50c2b7896903da)) (q (w 0x22fa0a1c79b1146 0x50e0a1865f131e 0x50e0a18b1d12b5 0x261a182c2d90f49) (w 0x1fcc3b141438286 0x41c0da8138867f 0x1fa41268cec8c23 0xa1a3cdc3eb179e)))))) (q (q (q (q (q (w 0x1e6c27186f90956 0x184453b813b009e 0xa1e08587211852 0x752255c1bf1b6d) (w 0x1a445b040c18182 0x2d143cdc55f03ab 0x1aa41cb85ab133e 0x25c456987630b2a)) (q (w 0x1c8443186bd06e6 0x1ddc0a1803111e2 0x1ff635e875a8f3f 0x1ff2402c6910abe) (w 0xb2428b48158d22 0x105a164c7171482 0x135c52082c90c4e 0x256c4518717095e))) (q (q (w 0x25a440a856f0aee 0xb2652e88050f3e 0x105e34885770ff9 0x20542b985631b79) (w 0x2494164867b082e 0x1e7c4b4838f129a 0xb2435188d88593 0x1b841b786c68593)) (q (w 0x12141b988d90626 0x228c0e185770ba2 0x22143cf89690a46 0x110c164814306b6) (w 0xb3c17686e0882f 0x121446c80910626 0x58458b45178886 0xb3c13082eb030a)))) (q (q (q (w 0xb24048831314fa 0x17440d988d9082e 0x22143cf89690a46 0x19e20b0c14306b6) (w 0x12b45a384d707aa 0x157c2b7895b0e2e 0x25a40a1835902c2 0x67a1eac4170f3e)) (q (w 0x5842b7895b0e2e 0xb9c230849108be 0x16744b1851707aa 0x50c1ad879f12d2) (w 0x25c420b84430592 0xc4478872115a6 0x9fa0b0c37312e2 0xed43d286310436))) (q (q (w 0x101c38a8607080a 0x126c49c867900b6 0x1b74370864f090a 0x1d8c35285a10d52) (w 0x16ac4b880b915a6 0x22fc43186bd06e6 0x1e7c4b4852306b2 0x50c390835b110a)) (q (w 0x2614164803111e2 0x126c703867884ff 0x16ac17686dd0dc2 0x29740b4837306ce) (w 0x218c0eb898504fe 0x584164814306b2 0xe5457b86e082c3 0x12141b989710e7e))))) (q (q (q (q (w 0x228c0e185770ba2 0x23c439082c902c2 0x1e7c4b485230062 0xe640a1835b110a) (w 0x72c3c641438286 0x12243f985730ba2 0x1ad440f85990b42 0xbe01780d882c3)) (q (w 0x75e3a185630eb5 0x15d213fc2f713a9 0x25c444283851962 0x984069800d02ca) (w 0x236458e832912b6 0x241c43183691146 0xc447887210286 0x269c43d42618b86))) (q (q (w 0xd7445f80b51272 0x34c0068971110a 0x1c84492886310c2 0x9842e1803111e2) (w 0x228c46c8aa112da 0x34e0a1890706d2 0x4641c28cb1162d 0x1c5c0d187d100ce)) (q (w 0x228c46c80d312b6 0x50c483886306d2 0x170c01888f10e42 0x34e0a1860e8063) (w 0x344ad871716c9 0x241c0188969110a 0x376a130c0d30286 0x22c43d849d062a)))) (q (q (q (w 0x1c5c14a882d12e2 0x2d9455089531b2e 0x98409781e711b2 0xc44b480d31146) (w 0xc60a1890710c6 0x39c0b480331ba9 0x14ac26940338882 0x80c0c440d3895a)) (q (w 0x1a741d0414382ca 0x2baa164c45504c3 0x14c40ad42e78a62 0xbb60f2835f00e6) (w 0x309a1eacb7310cd 0xd141cf44178eee 0x29521cfc839068b 0x86c42f8b430d2a))) (q (q (w 0x11b45208dcd17f6 0x219c421803b1246 0x211400689e10706 0x4c008800906da) (w 0x1d9405280af015a 0x1c6c3b186ab1aae 0x11b61c188670e7e 0x135c42f821b17ad)) (q (w 0x1c0438786051482 0x191c326864f0bf6 0x20942c2846d10c6 0x1d8c42d86a906d2) (w 0x55c00689e117a2 0x2bc05680a50096 0x211439f88570e36 0x4c008800906da)))))))) (q (q (q (q (q (q (q (w 0x3294024838310ce 0x109a236c0470092 0x55c00689e1095a 0x211438d846d194a) (w 0xe0c433839f06da 0x4c00480470022 0x2b4052804b0092 0x219a1cfc839015e)) (q (w 0x13cc2ca85b515a6 0x145442b885b084f 0x11c00888410a06 0x1c8402580130012) (w 0x2112236c4fd073e 0xb0c1ad848986d2 0x13f40a981e7104a 0x440098045008e))) (q (q (w 0x1cc41ea45178012 0x2e541eac9c909e6 0x2402380110a2e 0xe7c390804b0026) (w 0x34a28bc46d09fa 0x1bf439885bf0a9e 0x142442b89c909e6 0x11b428b801b1722)) (q (w 0x24023801109fa 0x11b6056804b0026 0x217c4f282b910c5 0x124520821b1542) (w 0xed438489230096 0x1c5c51084d109a6 0x248c382844e8573 0xae42c485810302)))) (q (q (q (w 0x54c1ad806703f2 0x29402280470586 0x6061cf8721015a 0x13cc1da8b0910ad) (w 0x21242ca84850846 0x15bc05a85cd0ba2 0x114421803b008e 0xd74418846d0096)) (q (w 0x2a8442f40b58586 0x7e449180b50573 0x210405680a50366 0x24008801b0302) (w 0x11402381530026 0x2d41ad82c2816b 0x6062b7801a816b 0x42c09c85c712f1))) (q (q (w 0x11c1ea41f9873e 0x15bc42042c38096 0x24008801b0586 0x1c0c27b42c38026) (w 0x440c043d58dfa 0x3fa0c0c0130012 0x1e143d681810aee 0xc8c2e3813d003e)) (q (w 0xec55a8cc50642 0x215c1cf810b1086 0x4c00480110036 0x6c161885703f2) (w 0x2d40ab80090022 0xe7c390846d0026 0x1e043ed836a8303 0x210c01d81f98642))))) (q (q (q (q (w 0x145e55a82c3873e 0x5c60b88a6913f1 0x6c1b98d6310cd 0x55c1cf80090022) (w 0x17422bac013016a 0x15d441e45c78396 0xe4c16c879c8aeb 0x7c05f83371c2a)) (q (w 0x25ec09c813d0ba2 0xec0858575039a 0x4400d8843109a 0x4c05a81570012) (w 0x6041cf872108da 0x16fc2a781888aeb 0x2bb4140460f94a2 0x4dc41884230f06))) (q (q (w 0xd6410d83b50052 0xcb419884c5098e 0x210438184a1177e 0x183c39889c909ee) (w 0x2b40228843109a 0x12140dd81cb0366 0x20940e6883d0b96 0x13cc2ca85cd0386)) (q (w 0x11b40c0804b008e 0x6c05a8157073e 0x215c00480110026 0x358c1cf40b58aea) (w 0x2954015861c826f 0x217c552883c8057 0x8c09c8621039a 0x86236801f0042)))) (q (q (q (w 0x6061cf86f91569 0x8d470681311089 0x196414b8831079e 0x4c00480110c9e) (w 0x18d41cf83330092 0x17440bd80e0852f 0x38605f87ad0272 0xe7c421884d1741)) (q (w 0x218c3378b988aeb 0xe7c025804904aa 0xfac3e6825884ab 0x1e140e580e084b3) (w 0x96414b8021173a 0xc8c2ba883104aa 0xcdc37986f70642 0xfdc421803b156a))) (q (q (w 0x25f409b88210976 0x14f40c084e10b3e 0x42c05a84db0a82 0xe7c390846d02ae) (w 0x4c00480110036 0x7341b9883c8043 0x20840858021027a 0x11b400d8157026e)) (q (w 0x4c0048011073e 0x386583839e8043 0x4de42f8a7310c5 0xd6418c86770545) (w 0x4da0c0c049008a 0x4de024865f0cb2 0x30ea12aca71073d 0x218c539885f1ba6)))))) (q (q (q (q (q (w 0x604418813704aa 0x210c42685291082 0x1c8423680b50092 0x20f40e5802110ae) (w 0x24008801b039a 0x6060098157073e 0x16240c78469033d 0x2e4c27d41cb8e2e)) (q (w 0x86c53588630e6a 0x212402580471482 0xe7c4d28831095a 0x2d42a1802110ae) (w 0x4400d81cd107a 0x95600981570012 0x67c04a8aa10451 0x72c12a8581031e))) (q (q (w 0x4d40c085430e2e 0x6cc0e1882501c2 0x24008801b014a 0x2560098157016a) (w 0x353c53583050501 0x122c68a80e180b6 0x16c62884070806 0xf7c552883115da)) (q (w 0x4400d819f076a 0x11b400981570012 0x2d42948849073e 0x110438b802110ae) (w 0x606241885e826b 0x72e00886630cba 0x95600884471061 0x1e0c01f80290805)))) (q (q (q (w 0x95469e805b17f6 0x40c0838a410396 0xce419d839305b2 0x210c4268135108a) (w 0x55c00480110036 0xe7c390846d0026 0x2d42948849012a 0x1b7a01fc02110ae)) (q (w 0x1a441988313131a 0x20f45b086c71af6 0x13ec1b488670e6a 0x29a42a788251336) (w 0x127c01f855f0b02 0x12c0238441089a 0x4405780ad014a 0x14a425680130012))) (q (q (w 0x1c5c0108857016a 0x4d602d8b6e807f 0x72c1ac82559062 0xcc419680310436) (w 0x17342ca84fb0e6a 0x12b402580470abe 0x215c05a85291092 0x11b40ab87170042)) (q (w 0x24008801b073e 0x4d420a42598026 0xe7c00887350062 0x60214bc1cb0436) (w 0xe7c008813513ca 0x217a0c0c1cb0436 0x1afc570864d144a 0x67c1da818110c6))))) (q (q (q (q (w 0x72c14b84fb0b7e 0x12c02480470436 0x14a442484ad015a 0x1c5c0108857016a) (w 0x290412c801302ae 0xd8201fc03f012a 0xe7c199832d088e 0x96652080110e2e)) (q (w 0x19c442f403f807e 0x3e41da8c69084a 0xec26384c50df6 0x2efc0258045109a) (w 0x19dc5388830852f 0x2a8440c42a3873e 0xcc410d89e510be 0xc41518425076a))) (q (q (w 0x115c14b84a11486 0x4439f8b610b32 0x1140098009008e 0xe7c390846d0096) (w 0xa5e24285950ade 0x193c41880551875 0xcb4212821b06b2 0x131407c83b50662)) (q (w 0x1cc427d84a1098e 0x121404682971042 0x15bc67c85d10b2a 0x114421884d008e) (w 0x25401088570096 0x3441e80b50a86 0x1c84236803f1082 0x4400d8157073e)))) (q (q (q (w 0x2b0201fc0130012 0x24bc5ce409588da 0x20c409b856f00aa 0xcc4196821b06b2) (w 0x150c41e809501f2 0x55c05a84bb001a 0x1bcc42b872108da 0xfc19183210df2)) (q (w 0x4400d85a1073e 0x165404680130012 0x1d8a04ac0470042 0x121c5ce89950d5a) (w 0x3fc0e185d10916 0x2400887850f5a 0x210c426803b0026 0xe7c19183210de6))) (q (q (w 0xa40c08a40826f 0x171469280fe8303 0x6043c281370f5a 0x11b40ab88430076) (w 0xfc19183210e42 0x6c2d08599073e 0xc400980090022 0x11c25684fb0e6a)) (q (w 0x14a4424804b0b2a 0x2bc056809513c2 0x8442b80b5014a 0x1d8c3588b9c826f) (w 0x4409f805100ae 0xc8437980130012 0x95202bc39f0646 0x20f452089a50436))))))) (q (q (q (q (q (q (w 0x195c09b8057039a 0x13ec42487350062 0x2544f084ad0a52 0x12c02385950b42) (w 0x2d400480110036 0x1c84236801302ae 0xe7c01f802110ae 0x1d9405680a5015e)) (q (w 0xe7c01f86f30e42 0x72c310885e80af 0x6044318a410c0a 0x3fa04ac0270052) (w 0x2543c287ad19be 0x1c5c27d87110b2a 0x21242a184bb095a 0x12c421803b008e))) (q (q (w 0x11b40ab80b50036 0x1cc419183210dee 0x20843a6802110ae 0x4c004801100ae) (w 0xb0a04ac39f007e 0x3e437c8bdb001a 0x14a4420839f0646 0x55c05a801b012a)) (q (w 0x24008802110ae 0x2782010c03f0026 0x84560809584b2 0x24008801b0df2) (w 0x2bc01f846d0026 0x20841b980ad014a 0x4c004801100ae 0xfe1ad8b1c8043)))) (q (q (q (w 0x162422740578042 0x24449141378b02 0x63c0c48169089e 0xcb40a68e23026e) (w 0x20c464c8863171a 0x14dc424804b0092 0x1c5c05a852b10ae 0x44422802100ce)) (q (w 0x1c8402b80130012 0x8e418d4137873e 0x4dc1ae83290462 0x4402b884500ce) (w 0xe7c39080130012 0x2f402e40578042 0x1e04124827d0502 0xe7c421803b0f26))) (q (q (w 0x9f405e8280826f 0x11c1ad8150817b 0x9560f28181808a 0x359c30d86f316d5) (w 0x14c442b897b1612 0x217c10f85c91092 0xcc41ae87151062 0x213401d821b0652)) (q (w 0x15b409780b51086 0x2114010856f08da 0xe7c02b88410036 0x96600480110026) (w 0x131c26280290535 0xec37c83210646 0x248a14bc39f1086 0xa6e3c18831128e))))) (q (q (q (q (w 0xe7c421884d01ba 0x2b04253829a8547 0xe7c421884d0546 0x248c1e182b88537) (w 0x32e442f42a3899a 0x251c55088491062 0x2c2442b89230a62 0x11b42b78021016a)) (q (w 0x4400d80571082 0x2d612c80130012 0x31d414d80290545 0xa5c19d8339016a) (w 0x15bc010812f0ada 0x11b442280571082 0x4c00480110036 0x209412a839f0e42))) (q (q (w 0x4c00880090042 0x3cc07d87a0816b 0x217c32f8abb13ba 0x20644f68aa11062) (w 0x114421884d0076 0x2d400d846d0092 0x4400480571082 0x15c423686330026)) (q (w 0x15c420801b016a 0x96600980110012 0x1cc42628855038d 0x21140338b0910ae) (w 0x1c84025804704b2 0x15c4010846d073e 0x15c420801b016a 0x71e00980110012)))) (q (q (q (w 0x4400484890169 0x4dc20a42598026 0x109407987f50c9e 0x2344248a270b2e) (w 0x114c2ca83bb0786 0x173442f8505090a 0x6cc10d87150ba2 0x11c0a88329065a)) (q (w 0x12c0228843109a 0x210405a8571025e 0xd6c0e383b500ae 0x6c23682590042) (w 0x8600980090022 0x20a401081f30301 0x105c57640578c6e 0x3e428b839e816b))) (q (q (w 0x55c2af8bbf144e 0x24008882504aa 0x11b41c780570026 0x12ec1fe8020826f) (w 0x55c449859509b6 0x7b43bb839f0026 0x15c4128255026e 0x8400480110026)) (q (w 0x445158e2280af 0x4de00680130012 0x12c5708a710061 0xf9c53d4181873e) (w 0x2b840c080310dee 0x1c8409b88490096 0x5441ae8831073e 0x114023802103ce)))))) (q (q (q (q (q (w 0x21140068829104a 0x4c00480111042 0x17ec38083f88303 0xeec3f6886305f6) (w 0x12c024818110be 0xd7441881371092 0x11c01081e702a2 0xe7c1b48825008a)) (q (w 0x15c422800d1052 0x4c00480111042 0xa5455089228303 0x2bb40c0800d0976) (w 0x20940f3815106ba 0x114023813706d2 0x211400688290042 0x4c008800900ae))) (q (q (w 0x7cc1ad815880af 0x4de02280470a5e 0x606025804707a9 0x71e39a8d9b0061) (w 0x71c27b84a1135d 0x60419683591062 0x12c02384f30b2a 0xef43c14181873e)) (q (w 0x213407082810806 0x71e02d839f1086 0x11c37e8d65135d 0x40c0e342558096) (w 0x72c4188c2914ee 0xcb419883590436 0x60429688490c22 0x55c1b9886701ee)))) (q (q (q (w 0x11b41cf8013026e 0x954010805710ae 0x11b41b9886701ee 0x15c42b813702ae) (w 0xc2a0c0c0130042 0x2344cd84fb0e1a 0x20842da87310eea 0x4c00480470022)) (q (w 0x71e0f688570096 0x12c0248047159d 0x2bb409a886315ee 0x11c279852d1092) (w 0x1cfc198821b0096 0x71c19683591062 0x15c42b813702ae 0x20941cf87210042))) (q (q (w 0x2400880130302 0x16544254137907a 0x1d7405281370397 0x440c08825038e) (w 0x15c41e80130012 0x4de1cf87210042 0x1d7409b81cb0119 0x20f40c08825038e)) (q (w 0x4c00480470022 0x841cf8721014a 0x14bc213408d80ae 0x215c046800d1052) (w 0x1c84025804700ae 0xe7a02bc021073e 0x11c27985951926 0x286439888670096))))) (q (q (q (q (w 0x15c4f08527095a 0x8405280af015a 0x7cc1ad81fa811b 0x42c2368978826f) (w 0x15c4f0813702ae 0x8405280af015a 0x215c1cf8013008a 0x2dd41434181811a)) (q (w 0x11b4421884d0076 0x17da0e3c39f0216 0x1ddc2998497072e 0xcb409e805b1092) (w 0x27b441881c702ee 0x1c5c23680491032 0x215c08581810b2a 0x278409b8157011a))) (q (q (w 0xe7c010804500ae 0x209405680a5015e 0x20f400480110026 0x4f40608284838f) (w 0x329c19b8c710aea 0x2d443385a9156a 0x86c1ac83731062 0x213401d8a41163a)) (q (w 0x6040b9859508da 0x55c04688570216 0x170c0098045026e 0x161441e81ed073e) (w 0x2b402b89e1038e 0xee01080a5015e 0x29405780ad0129 0x15c01d812f071e)))) (q (q (q (w 0x2b40088170811b 0xe3417d8862812b 0x134451083b513ca 0xe3c199804b0092) (w 0x217c38b83310436 0xe7c01d88191542 0x4c00480210a6a 0x278404688290022)) (q (w 0x29405780ad00ae 0x15f42c1844e8077 0x2440c87050076 0x79c04a80110026) (w 0x14d4022804702a6 0x1c5c010808d1052 0x2bc056805713c2 0x159c1724009814a))) (q (q (w 0x4e31a873a8023 0xfca010c6650061 0x18d4363403b8c6a 0x11e31a83f4808b) (w 0xc2024c6050061 0x1afc018404b8c16 0x236321803080af 0xc204ac6490061)) (q (w 0x191c01840a58c8a 0x2be3268030815b 0x9ba05ac63504e1 0x19ac01840c18c6a) (w 0x54e3338030826f 0x19e20abc7370061 0x19a401841718c6a 0x71e33680308303))))))))) (q (q (q (q (q (q (q (q (w 0xc20e5c7350061 0x99401841fb8e5e 0x966306803084ab 0xc2132c6b90061) (w 0x1b04018426f8d8a 0xa1e1f7803084e3 0xc2133c2670061 0x9a4018425f84be)) (q (w 0xa5e508803084d3 0xc214dca730061 0x27ec01842a395b2 0xb0e58780308573) (w 0xc2182c6351365 0x318c018430b9756 0xe7e59e80308637 0xc21decbeb0061))) (q (q (w 0x2b8401843d598fe 0xfce682803087df 0xc21faca9f0061 0x2ed401843f99a26) (w 0x105e684803087fb 0xc2213ccf50061 0x243c018444796f6 0x11a663e8030889f)) (q (w 0xc2236c9110061 0x11fc01844838c96 0x127e6ce803088ff 0xc212bc2570061) (w 0xf3401844f7965e 0x145e6418030879b 0xc229ec9a30061 0x27fc018454394b2)))) (q (q (q (w 0x15d650b80308ae3 0xc2106c20d0061 0x35dc01840b38166 0x171652f80308b53) (w 0xc2040c0810061 0x18d415a4445888a 0xa4e1498030856b 0xc217dc2fb0061)) (q (w 0x18d410b403191fa 0x156e31a855a842f 0x241d68d191c45 0x6c0e6850a8b93) (w 0x2094486855f0b0a 0x24006884106d2 0x353c282827e8c0b 0x2a8410d84151046))) (q (q (w 0x166422b848b1482 0x17342e888131032 0x157c2948b610a76 0x6c0e6890d09aa) (w 0x1f8c1d183ad0b92 0x3442083b1100e 0x1c5c0048605106a 0x206213fc00d1082)) (q (w 0x28b4097838f0346 0x208400483b30762 0x2e444e68e228b93 0x1c5c09783b109fa) (w 0x1816004800d1082 0x3442087170b91 0x302213fc60504fe 0x172600488530e66))))) (q (q (q (q (w 0x1732302c52909e1 0x2232305c5a1166a 0x2efc4ca45078a0e 0x180a306cdd30022) (w 0x2405b460387d2 0x16ae00485aa816f 0x1b62307c0090da9 0x2453346278012)) (q (w 0xc2600483088c6b 0x203a321c00914ad 0x2442746458012 0x1926004887a8c8f) (w 0x22d21c4c0090711 0x241ba464b8012 0x19360048b8686eb 0xec221fc009087d))) (q (q (w 0x2450443b18012 0x112600484488ccb 0xeb21d9c0090765 0x2418043ad8012) (w 0x199e004891a8603 0x30221bbc00906ed 0x240ec46698012 0x113e004844e83b3)) (q (w 0x356a236c00908d9 0x2449f466b8012 0x95e00482568cdb 0x3472337c009129d) (w 0x2455546798012 0x1ab6004894a8d3b 0x3132059c0090165 0x2401646b98012)))) (q (q (q (w 0x1af60048896805b 0x32c235fc00914a5 0x2440846c18012 0x12e600484b88d8b) (w 0x11ca22ac00908a9 0x240e444738012 0x98600482608393 0x1fea004c0090591)) (q (w 0xb2600a82ad12a6 0x323c35e81dd0601 0x1b1e082813a83bb 0x1dba36ac529052d) (w 0xd4c0aa46d980ae 0x1cbe399855a82ab 0x36a239ac287119d 0x1cde44f85ab010a))) (q (q (w 0xd8c00d823b1749 0x254c0428185162e 0x16ac0f4837106de 0x124222473b913e) (w 0xd7c55647938042 0x1e9661e8a908f3f 0xdec1f98309089d 0x113e2dd83f087e7)) (q (w 0x7be33681ef0c8d 0x1c3425684af1abd 0x1f461ac832c8f9b 0x4c23fdcdcf14a9) (w 0x39c57d47fd8706 0x22c57382cb0d12 0x1eec00d40e791aa 0x39c344c8d512a6)))))) (q (q (q (q (q (w 0x387446a830f1a22 0xe3c097800d12ae 0x39c119868881cf 0x4bc00689571c3a) (w 0x34fa073c38f11aa 0x26d444047bb8cee 0x189c0c440e781ce 0x1b5c46a48058192)) (q (w 0x2da073c0e71206 0x240a17fc30d05fe 0xd6c0f7480f86da 0x25d42518af89023) (w 0xa1c1ea8b83018e 0xfdc09b820d07ca 0xc4c407895701ce 0x240c1ad832911aa))) (q (q (w 0x3ec2d2420d86d2 0x83449a8b37150e 0x1bf41b786790b56 0x6c06d8d310e02) (w 0x247442c835b17e2 0x259c38d88bb128a 0x2ea43ad86910832 0x15ec39f80e708d2)) (q (w 0xda4481831312ae 0x27419f420d91aa 0x3dc31b80111012 0x14141068881164a) (w 0x247423489671576 0x1cfc4ab857b11aa 0x1fa461c409d8e36 0x18343eb820d8496)))) (q (q (q (w 0x4426685050776 0x23b219fc4c70dea 0x1c54611867d137e 0xcfc4b38c1b0fe2) (w 0x44263845b0dea 0x2c9407b8637099a 0x251448e88591102 0x39c45d86590af6)) (q (w 0x1743ca87d487ab 0x29b414080b905fa 0xca410d85ab17aa 0x51412886550d62) (w 0x203c4b388ed0bfa 0xf54097835b18be 0x1c6c04e86590eb6 0x15ec07388bb0e7e))) (q (q (w 0x23541b4890312ae 0x2741b9896a813b 0x6a04ec3691206 0x29f40c2823b02ca) (w 0x23544a986a30122 0x12e625c88d487ab 0x6140c781690b15 0x227c22a83d50972)) (q (w 0x235404e89030626 0xf564ab8881001a 0x304454180f10b49 0x16961b680668973) (w 0x27446a83130e75 0x8ec03089268e77 0x19243608b170036 0x23544a98387070a))))) (q (q (q (q (w 0x240c0978da712d6 0xf5404e889f0e76 0xf561ad8bf0813b 0x27239dcb1d0139) (w 0x11bc4af47959482 0x202644080e71176 0xed4162c2c50661 0x14a4256871709aa)) (q (w 0x2744b388ed1012 0x203e37e8ce89013 0x1e564f2821b0f29 0x22ec3e686a90ca9) (w 0x1cea40ac09d01ce 0x135440a806706b6 0x1c5c3ca83b5101e 0x27447688090a6e))) (q (q (w 0xcba404c9670e3a 0x1c5c1a9872f1c52 0x39c04e88d50b4a 0x348c34445a58e3a) (w 0x23541b4889f0e2e 0xdb4344c903013a 0x29aa397c8090b4a 0x27438b88ed19aa)) (q (w 0x24d407388bb00b6 0x85434448098e5e 0x202604e88811012 0x257c29584ad064d) (w 0x20242d288ed0fda 0x259c07388bb11aa 0x27438b872f126a 0x29ac1fd8bcc864f)))) (q (q (q (w 0x1b9424d85aa87f7 0x19c41e789f48b4b 0x20266e688d48e5f 0xc9e1938815813a) (w 0x2354350872f0139 0x13541da87948e5f 0x14a439789670e2e 0x2792397c09d095a)) (q (w 0x27468a83fb87f6 0x22ec476872f126a 0x20244b3472f81ce 0x10e2397c09d0e5e) (w 0x2743978327042a 0x85427388ec8873 0xda4481877312d6 0x257c19380e71176))) (q (q (w 0x135a193c09d0872 0x6c1da84b10406 0x1c5c10d823b13ca 0x2354193889f1bba) (w 0x27438b8331013a 0xc9c5508966864f 0x11fc031432791aa 0x10e439b88d48873)) (q (w 0x2354193809d02e6 0x86c6378d4e8873 0xd6c19885451102 0x1aa434a8b490b1e) (w 0x1c6c3b1875b0a0a 0x323c1b9896b0e7e 0x259c19388bb123a 0xc4c49a80e7102a))))))) (q (q (q (q (q (q (w 0x10e62af843911aa 0x10e4397c3970e75 0xf7c22f80d88873 0x16ac3978c1f00f6) (w 0x8a4189809d01ce 0x10e40cf88d5102a 0xd6c0ee419f813a 0x67e46a819f03bb)) (q (w 0x14ac0a482c113bd 0x7ec3a68d590ede 0x6c03384b100ae 0xcc4476823b0e42) (w 0x235439d8a15057a 0x67c40a8327013a 0x13520cfc19f0d12 0x14f421342c18812))) (q (q (w 0x1d3450186c4884f 0xd8429b84d508fe 0x1cec2138b5f11aa 0x2743e680e7026e) (w 0x67c19381fb00ae 0x19c34444398706 0x19e21c896b0e36 0x12c436986910b49)) (q (w 0x307c198801b0436 0x39c40a8ba912ce 0x25ac50a8313026e 0x235404e8327033e) (w 0x1044160443980ce 0x7ec3e684270586 0xc4c39d843900ae 0x23540cf813700ce)))) (q (q (q (w 0x19e193809d01ce 0xcc20cfc49b0c91 0xb062b885fb1bc6 0x2d7c031c0631c39) (w 0x1b7c348869b0582 0x259c04e88d5033e 0x15c07388151752 0x1dcc4818327026e)) (q (w 0xc4031419f80ce 0x240c193809d16be 0x9aa031c0670ee6 0xc0c03180ad0712) (w 0x15c073819f062a 0x235450a8327026e 0x18c25884ec80c7 0x18e04e88d5142a))) (q (q (w 0x39e03387730d11 0x199c57d836316fd 0x4640a4864513be 0x6c2588d590062) (w 0xcc439d8a150476 0x27446a806301ce 0x1cea00dc815064e 0x19c00d87790732)) (q (w 0x2d0c25483908037 0x12ac3b18c710fe6 0x1c5c00d40638216 0x11ec31c401b813a) (w 0x15bc623406788ee 0x39e49e8515013b 0x31220cfc50d058d 0xc643cf42c18a4a))))) (q (q (q (q (w 0xa262918288858f 0x11e423b850909bd 0xe461b988fa864f 0x109e28a856f0b95) (w 0x10e626f86f500cd 0x11dc23a865316d1 0xb0633182c08953 0x2392276c06512a1)) (q (w 0x3c403453d8706 0x6a2d2c019002e 0x7b400d45338a66 0x194e3ba801a83db) (w 0x6a29ac5350035 0x1ddc00d45df8bbe 0x174e2e9801a8d13 0x6a0f5c1eb0035))) (q (q (w 0x161400d41e783ce 0x1cbe3b8801a8b0b 0x6a2c3c5870035 0x124c00d45838b06) (w 0x16d62da801a8927 0x6a2d8c5b10035 0x16e400d45b38b66 0x16de2db801a8b73)) (q (w 0x6a2eac5d50035 0x126400d4497892e 0x17a62f4801a8933 0x6a24ec49d0035) (w 0x177400d45eb8bd6 0x175e2eb801a8bbb 0x6a2f1c5e30035 0x14b400d45398a72)))) (q (q (q (w 0x14be297801a8a5b 0x6a2f6c5ed0035 0x7cc00d45278a4e 0x17862f0801a83e7) (w 0x6a2bec57d0035 0x16bc00d457f8afe 0x7860f0801a8b5f 0x6a0efc1df0035)) (q (w 0x7d400d41db83b6 0x7c60f8801a83eb 0x6a2fcc5f90035 0x17cc00d45ef8bde) (w 0x17d62fa801a8be7 0x6a2f8c5f10035 0x170c2c6401b8bee 0x16f62e185bc8b1b))) (q (q (w 0x15022dfc5c30b7d 0x170c2c545418b86 0x163e2e1858e8b17 0x8d22e1c5c30ef1) (w 0x2a40e442358ce6 0x72629887348153 0xb2163c677058d 0x1c9c0cb402d814e)) (q (w 0x23e220808e832f 0x4d2019c5810065 0x1ca40cf41358cb6 0xf1e0e183c6833f) (w 0x17de29c81f30bf1 0x2dc18482710dc5 0x14cc14488788cb7 0x11dc1f147358a6e)))))) (q (q (q (q (q (w 0x19745b4473788f2 0x146423b84750e77 0x23ec00688788ee3 0xcac61183530eeb) (w 0x1dde2da816c8657 0x10e23bcc4970dc9 0x10e6394847908ee 0x3562f980d50bdd)) (q (w 0x13b23cac2870c09 0x10e23cfc71f07de 0x10e23cfc79f0cae 0x20445947cd8cba) (w 0x42c4a8805b11ca 0x1f342728065080a 0x1c7c3cf89490cba 0x250443c892d07e2))) (q (q (w 0x13f429385350a66 0x101623c847708ea 0x137c20084a1139d 0x1c5c23c847708ea) (w 0x1274323479f8a1a 0x101432e879e9013 0x124c2c185ee902b 0x20a625684d2903f)) (q (w 0x15f42d28c6b09d9 0x20540b681cb1052 0x10b4050809f0136 0x1c5c40f84350866) (w 0x20564968949080a 0x31ac02b85bb0b49 0x1c6c38f895102da 0x27c04d88150e32)))) (q (q (q (w 0x10d4219842d0142 0x2bba38cc405103e 0x17bc00d857d0c96 0x101438c8137092e) (w 0x17f438e80668e33 0x252438c88158ca2 0x296c2be85a48e33 0x125c1e786710bde)) (q (w 0x1c643898405103e 0x12bc2be8d8c8e33 0x25042868438905b 0x31ac0fd87310cae) (w 0x9d44a8882d0b4a 0x1c644968405103e 0x1c661178806880b 0x362a416c27512a1))) (q (q (w 0x2a4411a48318472 0x1944a885b10262 0x239447d88790e42 0x10141a8835906ba) (w 0x1c4c339823914fe 0x1ddc4a841319062 0x27c04d871b0e3e 0x10d4219842d0142)) (q (w 0x11dc23a82c0846b 0x143421c83ee8ce7 0x25442da894107e2 0x198c1fb823500ca) (w 0x4c620281311166 0x10e62a78557099d 0x16942c189e30b25 0xf3c3388a5b0872))))) (q (q (q (q (w 0x24b2267c7130a66 0x4c620284cf0262 0x42c4a8837911c9 0x11e423b84e500ca) (w 0x17f403344cf8a22 0xb0c32288cc80cf 0x1944a885b900ce 0x8d40988949092e)) (q (w 0x1e7c4964557880a 0x250420282350aae 0x254404088e48aaf 0x22cc27280650216) (w 0x21e449687cd0ce6 0x13f429a853309d2 0x11e423b89410aae 0x101411a81311292))) (q (q (w 0x13962da84ec8103 0x20620282350102 0xa1c1fe86c50841 0x13a624b85330b5e) (w 0xa2e371828b0159 0x99405b85b30b49 0x10a41e4828b04e2 0x14cc2028db30842)) (q (w 0x160c2fc428b892e 0x2dc21c81a50b4a 0x14cc2028071081e 0x1b142a789f880e3) (w 0x101413880710856 0xa2c24b85330e2e 0x1c4362842a8793 0x1b8c34383070b66)))) (q (q (q (w 0x14cc38b84050792 0x13b2038c28b092e 0x99437186870b72 0x22cc496849700e2) (w 0x193c32f865d0ca2 0x8d409889490102 0x1243d24071880a 0x2542018c4ad0062)) (q (w 0x1c4040c2750e5e 0xc41f883ee80e3 0xf3c49687130cae 0x147c03289510802) (w 0x11d41da83cf125a 0x2502018c07108ee 0x135c25084ad09be 0x11dc23a85cb0abe))) (q (q (w 0x5b2098c07108f2 0x26c27e85090bb2 0x10cc21680a1013e 0x4c411ac071086a) (w 0xc6389803104eb 0x34e2145cc4700e1 0x194403343078abe 0x1c414483908793)) (q (w 0x4c21c8c06512a2 0xc1c14544058e2e 0x8d2145c39110f2 0x101211ac28b0e2e) (w 0x1c411a892d0a3e 0x134c25083268517 0x15c4223840b1282 0x24b42af8057026e)))))))) (q (q (q (q (q (w 0x358420085cb12a2 0x11ec23b84750792 0xc44a4807108f2 0xc1e38b828b076a) (w 0xec436282650b51 0xf4438484b1095e 0x134c39a88fa864f 0x311c38b855f134a)) (q (w 0x1944459892d064e 0xc1c327865f0cba 0xa2c018894900e2 0xff42a886c4860f) (w 0xf24193c1cb050e 0xc44a4871709a6 0xa2c28f892d09fa 0xc1c284816d095a))) (q (q (w 0x27c216843300e2 0xa2e21a809b0142 0xf2429483271441 0x9d414580311292) (w 0x311a13ac28b0e02 0x1c429b89b70abe 0xa2426788fa860f 0x964403830710f2)) (q (w 0x142411a83d10792 0x252403882751282 0x8d614587010062 0x4c413ac3b50801) (w 0x8d4496851f0cba 0xc44a4828b0e02 0xc6038847708ea 0x1c6c390853d12a1)))) (q (q (q (w 0x27449e40318062 0x1cbc27640718062 0x14bc71c413180e2 0x23ec0068879046b) (w 0x25440b688e50ca6 0x4c438d871f0e42 0x28404f809b00e2 0x24f421a8433085a)) (q (w 0xc407341318062 0x4c428a808081cf 0x1262040c031127a 0x2dc6188429084e) (w 0x11e423a84f70242 0x14c41438031127a 0x30c424c84288243 0x39c29885b7016e))) (q (q (w 0x12422382f10242 0x4860a982870536 0x2502098c50319a5 0x11e423b812107c6) (w 0x24f2090c031127a 0x23ea144c0310e6e 0xc449e800d0a86 0x21e4144816d04e6)) (q (w 0x27c21684330242 0x20b421a809b0142 0xc1e39080648517 0x12d41d883cd0b49) (w 0xc2c2da84f10966 0x39c296830712a2 0xa6c12b825f11ca 0xa240b681cb050e))))) (q (q (q (q (w 0x10b4050809f0136 0x23ec0a984350866 0x24f40908879001a 0x48614588b30062) (w 0x15c1f7844f0329 0x112c472830712a2 0x60411c83dd0c56 0x1c5401880490102)) (q (w 0x90438c41818242 0x95c010862e84af 0x14bc2da83b515fe 0x21e40fd82b70802) (w 0xc1c33980e712a2 0x12423b84750e42 0x1c54018893d0a32 0x24b40c088b30cc6))) (q (q (w 0x308c3ba425f8242 0xc449e83dd02aa 0x11d413a42898e2a 0xc449e851908ee) (w 0x24b40c088b30cc6 0x1d2c41641818242 0x1a7c2d284b70e22 0x95c0c08a5b0c52)) (q (w 0x23940ab80210512 0x124090871504be 0xc43b8893c8243 0x14b424b84208303) (w 0x14b4210425f850e 0x11e41598275850e 0x125c09b8031127a 0x97c0b6428980e2)))) (q (q (q (w 0x27c04d85030a2a 0x10d4219842d0142 0x97e09b8031127a 0xe24248876d08c5) (w 0xa1c1fe85bb0b4a 0x25440b688e500ae 0x26c38d871f0e42 0x10cc21680a1013e)) (q (w 0xa2e09b8081086a 0x14b42fc86350bdd 0x1cfc5e38771125a 0x1b9402b827112a2) (w 0x24f423284670db6 0x4844a480810062 0xade13189408567 0x11e423b8429050e))) (q (q (w 0xada183c031127a 0xf6c69a83070a5a 0x24f423c84770566 0x24b2159c1210062) (w 0x1c415981370302 0x24b2038c1211292 0x11d4327813716d2 0x2524018893d08ee)) (q (w 0x2a6c30e42b38242 0x24b402b865d0776 0x1ba438d828b12a2 0x25240408031127a) (w 0xa2e15980710242 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,864777446627999785),(3,19948751929819157265170436),(4,140750441873565),(6,5704785945),(7,128657491853445),(8,50033685340180),(9,1144050109400924263),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(14,9408893414473548931219),(16,15638241382),(18,1967621538213660038748085652979725),(21,3984965150914137309189),(22,7674750851107746095244),(23,62870636617056572025176197),(24,1744975),(25,986405427926573213),(26,125358554259597),(29,13423403111),(31,14295769241),(32,531481937547378695),(33,15906726042),(34,1144045712696524903),(35,14362927207),(36,15369789542),(37,15772442726),(42,257520848017082000808675057681),(43,17114718310),(46,9740205143287027277828),(47,9740205152083120300036),(49,52250896869659252645304639634833558783894118415700138407844061190),(50,8523792463),(51,531481937547403343),(52,73752924587170621149184163),(56,936857031234224207),(58,17282012691426659095524608977703845892),(59,73752887684684622807498917),(60,12953395364),(61,900812294652502148),(62,100067035119783),(64,2105423),(67,302093036623936572578303721493),(70,9076870068534930620518),(71,73753109117679898526916813),(74,9076843043636752203878),(78,53332220223567),(81,14942214005766452543494),(82,9076870068534930358374),(84,1144002826306986102),(85,16375758888),(86,1071984267951915110),(87,9076870065234516426854),(89,1031443076219478118),(90,819750800901554279),(91,11678236816),(93,4362215433),(94,468396903785332753),(96,819750800968704103),(100,120956816408721),(101,1004350551364132889),(102,73753109104161951946784925),(105,1098999269787607193),(106,9445732885817342435424),(107,1153052362330144913),(111,4501537032622733172755),(112,17281708413190526589696146536373886992),(115,794703),(116,51683154108442),(117,120960977207453),(135,6612357715470571326941598606352403),(137,125357748199527),(138,10256777031044749778962),(139,10256777044239291965461),(140,117108659921043),(143,110512529809561),(144,15368765519),(146,63475874371180876157657220),(147,118209782194323),(148,819742003801809042),(149,963870386419859607),(150,963870386419851410),(152,531476438915391558),(154,3800358072196287201305),(155,15638012006),(161,959361839124422803),(162,3837377684775725506565),(167,788225053888381068),(169,128108474212454),(170,1099004215441956997),(171,16577388646),(174,38085258972452033805811718),(176,1416248423091947456284086491555451633177665542),(182,529870376669163829950157144080),(184,1049464070926041191),(191,1876101),(192,6778642505),(197,531478638207057970),(202,130307497607301),(203,69822679605275),(204,534852968530387177594783252633),(207,463922444504809545),(209,1098983874409898136),(220,463924643527991334),(226,981896880563921043),(227,15637749862),(228,9076766468696171503718),(229,16577650790),(233,954832945628586008),(234,15905841244),(235,7248552027),(236,106114550341789),(237,88521357631584),(238,140750441783449),(239,88521357598816),(240,106113677910112),(243,88521223381088),(245,88521223315552),(246,106113677893728),(247,140200686059673),(248,88520954880096),(249,106113677860960),(250,106113677795424),(252,163427430028155577436897067012),(253,17114783846),(254,14295687337),(257,995412627248357523),(259,122606016749714),(261,29620711947609596695445539),(262,7950996749916597936591788721905699),(265,396363501955981341),(266,14295769271),(267,125359560679527),(273,148380726074083323128878091581093799051268),(274,436900846807261205),(276,125357748953229),(282,118209782161504),(287,8707894651364685750405),(291,7416419867933875028113),(298,100616656707686),(299,125905155539023),(300,15235047526),(301,2068969203979851894350259825983492),(302,490940743599931460),(303,905331284086825039),(304,140750441873568),(305,423386749323616326),(306,16040943718),(307,100616522457190),(308,100617059360870),(309,819750800968704162),(310,4685909893919766388768),(311,140203773485158),(312,16040452198),(314,70125630574459423805980768),(317,959368437737668755),(319,729663412841750553),(323,118210990497894),(324,7416473888036236230735),(325,936814150280740943),(326,12282339497),(327,4353679326865300561939),(328,9076626847212655263888),(329,9408947497256395358310),(330,1026937271796375576),(331,7969961829224621981798),(332,1098999269787607241),(333,1031442525658071142),(335,16376176773),(336,954846692409614360),(337,1148552608644120678),(343,1058442681066487971),(346,1026915279953231908),(348,9408965511653226733670),(349,990887036314665093),(350,16376062105),(352,360328107062009881),(353,9445881498006969516134),(354,134147331629124),(355,905329639316308121),(356,137453584621731),(362,240188176162224694735036162068),(370,414381199403425812),(371,64987179224166896868991112),(372,12953354393),(374,7933005281334423429273),(381,1148542163082330214),(383,97318390276254),(384,106114751766686),(386,109962437927015),(388,12953460894),(395,1112518865903722660),(397,1071967224515027046),(402,1801469541184978962),(403,66801121495539135792324710),(405,1098978925398892623),(411,3691298838),(415,723415726737427240252475918386475002393769549397905014790),(418,2023607),(419,633897239908037660842060873760),(426,2576128492272046993798200480104454),(442,12953510032),(443,140750441865376),(463,9408902454660233035878),(465,89070240825411),(470,108312768168068),(471,109412279795844),(472,116009349562500),(473,124805442584708),(478,9003074083390160969830),(482,11953868503918762827780),(483,16617317553994381932070272602103554054),(484,64878099079247),(489,5152044032257279179542126351687710),(490,106114483167365),(491,15369314457),(493,1026937276964864197),(494,604184865318429938479321612420),(495,1026932878649892996),(496,1026937276696404100),(500,179226167279687),(501,179227241021511),(502,179227241136199),(504,14362935495),(505,9445881521096713838694),(506,1099008066819752038),(508,1108014716520022118),(509,3800484182882397790244),(522,11074158632),(523,69218936178212807294337126),(524,129754184655011),(541,14942340130748496445506),(542,252565762539074205341745987588),(543,112710814679172),(546,1148545463496261734),(547,8781695138458540515430),(548,120407396073604),(554,12953329821),(556,468429892825489444),(561,1153052362061488304),(564,15369347174),(566,1148528418851520614),(567,463918594066292761),(569,1062978717629128844),(574,1031445275377049801),(575,15772000358),(576,7563957798874498990237),(577,8781618563517892575334),(580,864780198695960605),(582,1513254010118275088),(583,1513262256791060496),(585,14027432032),(587,14027399264),(588,114912455172192),(590,14026940512),(591,77077802695555673788579942),(596,3800484191130748575817),(597,3246811620502199779345),(604,1360487031358295631337547246395140042488225798),(608,139649319379070),(613,445906946349367316),(616,120960776315076),(620,120960776331477),(626,1004420922323238991),(627,572013783363805225),(628,70125925753896397955711072),(630,17046618191),(633,999917878962077846),(636,1108019664524165330),(640,463922444504834121),(642,7181475932),(643,100066497314844),(645,4685909894469454659609),(649,31435797989182994966454308),(651,1044943977483362406),(656,3578997135614587117588),(659,119311441764448),(662,119311441666144),(663,119311441272928),(665,119311307448416),(666,119311307055200),(668,119310501748832),(669,4685909894469522038815),(672,977398780306587745),(673,9408807862025627959398),(677,1270067323734286354),(680,9076793500193768792262),(685,9076622335366153789543),(690,4685909893919765954589),(694,436899747295928337),(696,1148542163283918950),(698,9003074085041038983270),(702,121510733455456),(703,121510732996704),(705,121510330736736),(706,121510330343520),(707,121509793472608),(709,995415378645057633),(710,121510263226465),(711,995415378107793505),(717,138004078960837),(723,531485782616457263),(725,1581200),(726,12913288357382577635358),(727,122610245099616),(728,140202699612256),(729,122610244640864),(730,140202699579488),(731,122609976205408),(732,140202699120736),(734,1004422578033639521),(735,1144036915529629793),(736,1144036915530088606),(737,141304291393633),(738,1108014716520284262),(739,3579082729849251635217),(740,77078245471436843982553142),(745,122610379333728),(746,122610379268192),(747,122610110832736),(749,15053020595190753755202),(750,121510599204960),(751,141302077005920),(752,121510598811744),(753,141302076940384),(754,122601385664534),(755,396364600662482969),(756,141301808504928),(757,119311038685280),(758,141301808111712),(759,9445732885817342951520),(760,8191345279406278180960),(761,9445732885817342558304),(762,9445732885816805687392),(763,77379369959587935748825184),(764,9445723876418527690848),(769,807172572763133256171920867363),(770,74357129229059453252870342),(773,38387896309796549945917471),(774,79328117748178285105774232786702210681469707072208902),(775,1499280),(776,3246874671996763054100),(787,137449759260816),(790,1062977070777794724),(793,553993337607725124),(795,47834460299289),(800,807172572689278726433300611094),(801,131403519107230),(802,11879686302),(803,17114341520),(804,2089104),(805,1450145),(806,8191327264458147430550),(810,495452590638030889),(813,77379812681441304382668902),(818,70125667436400930001584260),(819,120407396147332),(820,9224480056514400370820),(821,116009819480210),(822,140200686059680),(823,923333042776555660),(825,43435608580121),(828,106114550341785),(832,499958389490360388),(833,436897547735506969),(835,11879653534),(836,17248559200),(846,1099004217657041097),(850,8523620439),(851,3800358068347996520473),(854,65289410679065606159016072),(857,1648386740300103782),(858,1648378493627318318),(859,1648386740300103726),(860,1062950128984555677),(862,1153027619828400281),(863,108312969625746),(864,95668317429913),(866,1053962173867958469),(867,3247018783885699997704),(873,604179122219364580645621506084),(874,7933059333877948137574),(875,12953428137),(876,9445881521099733975142),(883,4686026994657910317094),(886,797228950245154852),(898,15772000410),(899,135805525647535),(913,3394597273063909433349),(917,67103352950386161659338793),(918,1148523470512259224),(919,17249067104),(925,3726638666391151517766),(930,15369183272),(931,69826908004443),(943,12282265753),(947,8523726942),(948,3837319124235667931153),(956,9445795942808189010016),(957,10219793473103403728900),(958,14352044320389790793794),(959,14499438098204019703812),(960,14647012050793696116740),(961,1582191373794258791636246970105860),(962,14794586003383372529668),(963,14794766178158820032578),(964,14610172612439680614406),(965,15089733908562725355524),(966,15089787958356128956422),(967,572022031244517414),(969,140203101831270),(970,74357129229059453252870246),(971,3350793),(972,3219725),(973,15906611327),(974,14462598659850004201478),(976,1159776239023060614091099775593485391796158468),(977,3726679202636424093732),(979,531485236082286662),(980,3219773),(981,3252501),(984,76774648763836190732468350),(985,572022027553480751),(986,3350807),(987,3219739),(988,3350811),(989,7416419876731041906841),(990,15369429145),(991,50033685340228),(992,3318049),(994,7969930299079091871753),(995,3350821),(996,486445941139406884),(997,450567),(1000,16376144041),(1003,14499618272979467206722),(1004,3252551),(1008,3350845),(1009,89070240825351),(1011,3252549),(1013,3285357),(1014,3800484190580187258921),(1016,32947139744651717431099458),(1017,33551602663466231138893870),(1018,14610298737421724516418),(1019,3246955742287815188500),(1020,3285359),(1021,101162318356581),(1022,1148512474321395737),(1024,982954919705794484847643869190),(1025,3318097),(1026,137453718708378),(1028,140201759875168),(1031,135804183290052),(1032,17114341529),(1033,900808995714924616),(1034,6913040463),(1036,94568872820868),(1037,756693807639068712),(1039,9445732883618118344800),(1040,1144003375592931454),(1041,1026909785281298532),(1042,729668911339962396),(1044,1098999269854732501),(1050,963859390498111574),(1056,954852191243370580),(1058,864780198695960640),(1059,118208037331091),(1065,819744202422255670),(1082,729666712316706840),(1100,1053962173263609884),(1111,16778535071),(1124,8043699256026075586624),(1136,631423777164772998001934770326),(1147,69825498636343),(1161,1053962173800874068),(1163,8043735291420164317268),(1167,138003206545613),(1173,9371936876480968237182),(1185,1062944630419726469),(1187,11611218073),(1193,11611168925),(1209,8449599696438547857609),(1211,64876756525078),(1212,423386749323370518),(1213,436897548205482015),(1215,64877830266918),(1216,495453140528062505),(1220,7099155351487940967603626408411166),(1221,1062946280693784716),(1226,2150158270771006118228631549427716),(1230,1026915284316102803),(1232,127558718603437),(1234,14295769257),(1235,905318643394617489),(1236,436900846807285789),(1238,16375947417),(1240,47834460299284),(1243,1098999269854716051),(1244,9076798002144061595846),(1245,117661167190105),(1247,35667370430758769427669033),(1248,9224371956933029675167),(1249,9076798002144061595798),(1251,100065961246871),(1255,1098997070630109253),(1256,1098997070764351557),(1258,2150158270771006118235229424582662),(1260,1031434826929193113),(1261,101715093749800),(1263,117108324352147),(1266,56631627382820),(1268,125355668316260),(1269,11879653440),(1272,391859901389021204),(1273,47834460618772),(1275,7416473913328426647685),(1276,1098999270056067285),(1280,819750800968704165),(1282,1098935486434820104),(1286,8412580045369423429668),(1289,1044936280230928520),(1290,16375980195),(1293,10256772556582583205911),(1294,1053962173263970376),(1296,124809335472341),(1297,7859218286896569565320),(1299,50583374045204),(1306,1099008615502201037),(1307,129757943210147),(1308,117108525678739),(1309,3246874668697624141832),(1310,1859748),(1312,1745060),(1315,9076798002144061079635),(1316,553999935549767716),(1322,59380540940324),(1325,1099007517265797316),(1330,1144031413609152577),(1334,3800484172986323378212),(1335,64874877435911),(1336,56628540227625),(1338,968375087236694169),(1339,328785314464317460),(1340,9261256435132012273865),(1345,3136275277845557878804),(1346,3578997135614385790996),(1352,1053968221517553861),(1353,7969961829224420925593),(1354,486445391383535689),(1355,414379550068875332),(1356,17047142519),(1358,3579051196402905620505),(1360,1876141),(1361,134153371984036),(1362,15369511081),(1364,118207836004499),(1369,463926292795432998),(1370,47832447205401),(1371,6612357716075587688611270137028643),(1373,67076987985997),(1374,1582191373794443236556237485244420),(1375,553993337607725076),(1376,436897548071485460),(1378,3726638666391285735444),(1379,454911396825079828),(1380,116558433886297),(1381,1876132),(1385,8523792478),(1386,7248511027),(1390,120957017759891),(1394,4353827965997123420182),(1395,8707655931444424056965),(1399,633895425966095133300089233584),(1401,125357748199465),(1402,8560284664479895593158),(1403,131400163344502),(1406,1062975419295539364),(1408,3837377677628765667349),(1409,486442091976237076),(1411,3691397142),(1412,50583374045252),(1413,9445602257235738886297),(1414,995415378645057565),(1416,122604070322294),(1417,1153052360249286801),(1419,6420246148357993767059),(1420,14362787959),(1422,1745080),(1424,69826908004439),(1425,87971601817740),(1427,15905800284),(1429,69218936178207302151905319),(1430,572024230804987995),(1432,1053962173935091798),(1436,1026930677746671685),(1437,35666890761363059643064389),(1439,257522056942901639629253148693),(1440,1058441031597719692),(1441,2576128491667288936085706539925510),(1443,9002979499001893167261),(1444,1153052361323290800),(1445,1071986469458567338),(1447,7969898764534040232089),(1448,8191327264457341984921),(1450,995408229403304106),(1451,117657945448533),(1454,128657491853484),(1456,8523710556),(1459,486444290798067748),(1461,67077457846357),(1462,468418894219214865),(1465,14966317174),(1466,56628540153878),(1467,1157531217576067100),(1468,9003002017000365596813),(1470,4353927054535982620710),(1471,73752334255336413428293802),(1472,8744639491584524615813),(1473,7416383839136856023180),(1474,1108014716319080658),(1476,9482689409513252151436),(1477,1144024266716463193),(1490,6494033130150792765585),(1491,117659959255191),(1495,1582191373794258791633498526580740),(1497,116561655046169),(1499,999917878961684551),(1500,30528623955072464741277704),(1501,118781315506006526395465732),(1502,1053962173263904832),(1503,414379549934166035),(1504,3837107435809445978117),(1506,3579064689608527872017),(1510,463926291654434857),(1512,69827176439895),(1513,2576128492272047016320048250077190),(1514,463926292661215268),(1517,436895898602283033),(1518,1053962173263822902),(1520,9002839827479523565576),(1521,262470492148165809933201719312),(1522,48380189507591),(1523,436896998315237401),(1526,436899197540278292),(1527,1053962173263708200),(1528,12349448325),(1533,35736879570961),(1538,4021804587618616844308),(1541,240188176051341563911030865924),(1543,3579082731499056005151),(1544,3247009785483343634437),(1545,48380659310599),(1546,3579091738698311180320),(1547,3837251552646923583513),(1550,468400752277372933),(1551,14295605381),(1553,134153372098724),(1554,486445941138989091),(1556,3246811620502199762961),(1559,3579060193705750372372),(1560,905319193217540233),(1562,3837377657284981891077),(1565,2393517471826331020040672383205380),(1566,1148552060566462679),(1567,564532698138107373520033136656),(1568,53835762298057024752476861734204940308),(1569,100063477383175),(1570,50583441154115),(1573,75566940555442764249710789),(1575,31435318265738591692202009),(1576,3579064697305511960584),(1580,15369511095),(1581,1819489437118480400),(1582,31435797948646747076198405),(1583,15369437357),(1587,386269332112014665571836854288),(1588,250093812170447533423001124868),(1589,1153061708850094302),(1590,486447590608248900),(1591,33551602663466231138893873),(1592,499956736397221924),(1593,4501537032622934736915),(1594,436899747295649815),(1596,8707732492637753811089),(1600,633902075020948267349203140680),(1603,125905625456786),(1604,32644834507276465109377092),(1607,1153027619828375712),(1608,69827176415287),(1609,8523595831),(1610,3837386668332997222408),(1611,1053967671761666148),(1612,463918595274367017),(1613,47832447107097),(1614,14499438109751106387972),(1617,262469585527588075253608267780),(1620,3246811622151735681029),(1622,38387305919409498479984711),(1623,134152768037033),(1626,9002970490153102508185),(1627,9002979499002228711620),(1630,53330676416537),(1631,35667370430758769427931209),(1635,9002984002601856082053),(1637,16376062121),(1639,9003002018649968648388),(1642,1998885),(1645,1053962173263577112),(1646,6161744005855139651654),(1647,436900846807261209),(1649,486445941139406916),(1650,554002134774620228),(1651,2150175607069896720337866078683142),(1653,999917878961954963),(1654,973056536625205464232729034756),(1659,1582191373794627758048966672064521),(1662,3800421132487614603289),(1663,2393542227302386215730607370190868),(1669,7711207445555250233352),(1670,9002970490153370943645),(1671,8523792494),(1672,923333042709495965),(1674,1744933),(1675,999917328065290387),(1677,4353900032388126613551),(1681,16375980165),(1682,436897547735506965),(1685,32644834507274265884655636),(1686,486439343197167636),(1688,16376144025),(1690,1026937276964839561),(1691,9076820519591300816919),(1696,140204578537635),(1697,7896071203610115440665),(1698,807168341448910074680627986440),(1699,7951019038277249810684646955024390),(1701,14698250387),(1703,328789163828871193),(1704,139650325790804),(1706,4353827965996116385811),(1707,69827176489007),(1708,73752887684684622807498884),(1710,9076770962951963353238),(1715,1764762774113129236898307928883204),(1716,134155787927698),(1717,2150185509078721673959301611405318),(1718,31435650374687562141933576),(1722,1876152),(1726,1144042962843959422),(1730,6789163013784072274065),(1734,120960776315090),(1735,139649050886270),(1737,869287647083937937),(1738,999920078253867165),(1741,572013783833567273),(1750,990911776400056467),(1751,16376438917),(1752,7379517314305567694857),(1756,3579064689608527888401),(1757,27448049692),(1761,120957017776285),(1762,436897548071370772),(1764,486444290798067732),(1765,15771918490),(1766,15369674925),(1767,1507365),(1768,828721712044220508),(1769,31435797948646747076239365),(1770,8117486221324723634308),(1771,2023588),(1774,14295605411),(1780,35666558697448435058401305),(1781,1026937274548166740),(1782,1153052362330144817),(1783,16375980201),(1789,531454995149824019),(1791,64079451742694310860136532),(1793,963835197349601287),(1794,864791195691499647),(1798,125907034775718),(1799,1144005025934229630),(1800,12349227048),(1802,118781315506006525321723908),(1803,9002970490153102155909),(1804,468429893161033796),(1807,139648446742593),(1808,116558702215233),(1810,14295687321),(1813,87421711753356),(1816,8449581680390435315910),(1819,16577388697),(1820,118761685704857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2297552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60609081811291 0xa2c0c082891259 0x27424b407180e2 0x1c60388031127a) (w 0x11d4038873b1259 0x2524018893d08ee 0x16dc32140718242 0x17bc2fc86db0dca)) (q (w 0x10a469a846508ce 0xa1c09b849704be 0x145428c816d125a 0x26c03884fd0a06) (w 0x10cc21680a1013e 0x204018893d086a 0x50419740718242 0x13c4381832a813b))) (q (q (w 0x14b4018893d0e72 0x68404e81288243 0x27424b801a813b 0x13cc0408703096a) (w 0x13b204ec1210a5a 0x1c7404e84f10e62 0x19a04ec52d00e2 0x95c45989490cbe)) (q (w 0x1cc427884b50cd6 0x1c438e806512a2 0x95c1e4894880cb 0x14b4032809c80cf) (w 0x1c438e806680cb 0x27640a807080cf 0x27461f87150655 0x28404f809b00ce)))) (q (q (q (w 0x24f421a8433085a 0x19e2968ceb0062 0x48624c81f50035 0x50632c82510c7d) (w 0x1c438e847b08ee 0x48432384ec82db 0x14b4038871d0102 0x6863a282948303)) (q (w 0xc449e800d10f2 0x10242c885ee84af 0x182461e862f0796 0xa9417180b50d5a) (w 0x1c5411c867513b2 0x19c032852d0102 0x21e4459835d00e6 0x1c4018893d001a))) (q (q (w 0x60447d825712a2 0x239404e8c3f0282 0x26c23d847700ce 0x10cc21680a1013e) (w 0x196038871d086a 0x239439583d71165 0x3443c852f16a2 0x12a461f803b08f6)) (q (w 0x24f4032892d0a32 0x10b4219809f0062 0x1c421a809b0142 0x11dc66e8e0c80cf) (w 0x12a461f865708f6 0x24f4038871d0a32 0x10b4219809f0062 0x20621a809b0142))))) (q (q (q (q (w 0x21e4472852f16a1 0x204459867302da 0x24b401d806711f6 0x1c74272807100ca) (w 0x4c44a0406580e2 0x11e4018893d00ca 0x39c038871d08ee 0x19611c89e88063)) (q (w 0x19e436800d1189 0x2afc2828abb0c19 0xc432f851d0ade 0x129c22e87a080e3) (w 0x231c41984c91a56 0x6e2040c0310cbe 0x18f204dc6f7066a 0x2af204ec6f7066a))) (q (q (w 0xc4111409f8062 0x2d601887888143 0x2eba073c0310fe9 0xc405141318062) (w 0x506018879c8147 0x176a0b6c0310f19 0xc43eb41818062 0x88e01887868373)) (q (w 0x10ea12bc0310ef9 0xc43f8425f8062 0xa2e01889d48513 0x328a152c0311875) (w 0xc43c142b38062 0xc1e0188d46856f 0x33da185c0311ad5 0xc46b3432b8062)))) (q (q (q (w 0xe460188c688713 0x265203ac03100e9 0xc43d043c98062 0xf460188be2879b) (w 0x5821e3c031078d 0xc419f41618062 0xc601884b8867f 0x19240c180610071)) (q (w 0x254c0e287051082 0x244c14a887d12ba 0x2bc20683da87c7 0x9ac52a83e3014a) (w 0x1c0437e86910d0a 0x348c1688383070a 0x21040c1895d0476 0x245c3828959052a))) (q (q (w 0x9cc5508953038a 0xed467243ef9226 0xb4434883e30eb6 0x86c4ac8deb0306) (w 0xfbc55089170e0a 0x244c2af827311a2 0xf8e2c285870afe 0x9fc0c1823b1681)) (q (w 0x254c0e289170e0a 0x15f45ee43ef9226 0x27940fd43fd8b06 0xf143f380e68803) (w 0x72c2568794880b 0x37545bc818c8813 0x10360fd86d88817 0x13a2207c1570e21)))))) (q (q (q (q (q (w 0x72c1438605026e 0x2e2c4b28427895a 0x10ce4e789e4885b 0x10d62c1857d1af9) (w 0x10e61e7847d14b6 0x10ee257857d12e5 0x1a240fa81e10cb5 0x10a457a8d348897)) (q (w 0xa1c22582750bf2 0x113e24b81370a5a 0x1b7a22ec06f06e9 0x11a4468447584e2) (w 0x11de13986591bd6 0x11e62c3857f07dd 0x11ee3a881691009 0x6240c781651bfd))) (q (q (w 0x192c165447d92a6 0x33c05b4491922e 0xb2c23382ab1702 0x58c248864b05a6) (w 0x210411d82bb0116 0x254c23d847d1b5a 0x323c0fa85aa8577 0x11f634386e288cf)) (q (w 0x244a248c6770ef1 0x6a254c6a30d36 0x125c21444b7893a 0x9dc11888b68853) (w 0x2b2419b8393027a 0x2c5c16981b303d6 0x192443e80850c8a 0x2b5419d44b9870a)))) (q (q (q (w 0x157c46884b90d22 0x40432487210192 0x2ad44aa40c981da 0xf6c3ad88e10de6) (w 0xb4c01c869108d6 0x32442081290476 0x33c56485cd0b2a 0x6140d9864b03d6)) (q (w 0x23a40538085071a 0x157c550895310fa 0xaac38186fd0576 0xe3c0d186ff06ce) (w 0x3b46ff40a791a2 0x2dc31381ad030a 0x254c1b382ab014e 0x23440d187030dfe))) (q (q (w 0xbfc1b040a7871e 0x210411d82cb0652 0xd8c0d481650306 0x23444a982bb014e) (w 0x7544a140a7871e 0x142c4aa81271082 0xa540c281b303d6 0x21415d8aa10abe)) (q (w 0xe0c1bf895d016e 0x612064c9530702 0x2574324808503c6 0x2a84053812f052a) (w 0x6a646880c98192 0xe41f184650b15 0x210445b823b00c2 0x254c15d8085128e))))) (q (q (q (q (w 0x594053812f11a2 0x322053c1a902d2 0x16bc2f741a982ca 0x2ecc2918955092e) (w 0xf8a0eac4fd0a22 0xc342c588b707de 0x8ec1688ba508d6 0xaec0b280851082)) (q (w 0xdcc1b188ff1c42 0x19242ac874d0592 0x226c23c82ba85a3 0x25742df829506d2) (w 0x6ae2ac8aa10356 0x23fc1b68c9111d1 0xb444ae81ab0e7e 0x1c9c5b941ab8b2a))) (q (q (w 0xdcc4ae836d11d2 0x7840fa80b685a3 0xda4064889a85ff 0xc3632286e08193) (w 0xb4447f81ab0191 0xb4638d8ad28357 0x23fc1c180a70c91 0x23fc053ce2106e6)) (q (w 0xd14009438d86e6 0xa02009c38d09b6 0x29c46ab819b0656 0x22dc1288d9b16ea) (w 0x8f411882951bd6 0x23a439f8dd70436 0x245400989550e72 0x2102009c38d12ba)))) (q (q (q (w 0x12cc25a82c91a46 0x4041f284fb0e1a 0x29c45ba8955013a 0x11dc38d88e909ce) (w 0x14b401d432b916e 0xd544aa8ceb1a2e 0x29545fd86951686 0x8ac4208959052a)) (q (w 0xcc410d823b047a 0xb443b186ab0656 0x355c38d8851122a 0x6ac6f7873f116e) (w 0x4e1c6895d0026 0x1a4457389531081 0xaec2af875b0352 0xee1878e210e7e))) (q (q (w 0x250c04588af1645 0x1d6c0d486911082 0x226c4a982bb0abe 0x1cfc00986ff06d2) (w 0x226a009c38d12ba 0x5a406441a98576 0xda444d8d111226 0x11a423f8deb0462)) (q (w 0x1ae41b040c98026 0xbdc1aa42d18652 0xb4410d8055197a 0x11e40e68ac90b9a) (w 0x1a4434a803b116e 0xaec2af875b0a0a 0x1cfc1c78851122a 0xa540648e21025e))))))) (q (q (q (q (q (q (w 0xe344ae846912b2 0x2c5c42040138026 0x11541b8836f1286 0xaec2af875b0d22) (w 0xe344ae873f12a6 0xc3201dc01311fe 0x16ac3b1849d0d52 0x1aa41a340c986e2)) (q (w 0x3243b181c30a46 0x1cfc06485770626 0x23a4393869105a3 0x21f41c6895d06da) (w 0x226c00988ff03ba 0x1c9c168432b8076 0x77443e836d11d2 0xe344ae801311fe))) (q (q (w 0x17ba1a2c03b1136 0x42c24b89550a5a 0x7543fb81391262 0x157c2bb817902f6) (w 0x5e64ae873f0eb6 0xd64233857716c1 0xd142548179116e 0x21f401d889b0656)) (q (w 0x23fc1b688e903ba 0x6ac1c6895d0026 0x72c14385508027 0x71c187829c8077) (w 0x5e6118835104aa 0x6a009c01311a1 0x17420bdc1e10b6e 0x16c420641ab87a2)))) (q (q (q (w 0x7861ad8d7483ab 0x32fa12ac1eb016d 0x1b5c46d432b8cae 0xd1e0548290868b) (w 0x48c1a3438d82a2 0xd1448442e785ce 0xb7c340815c868b 0x2acc31c87690336)) (q (w 0x17f41dd850115ca 0x1a24647415d87ce 0x221c0068344868f 0x161445243458982) (w 0x1c5c6f788da87c7 0xf7a1a2c34512ba 0x2c6c684d70a66 0x12046be43ef8e2e))) (q (q (w 0xc040c2836302d2 0x2141b781d906e2 0x1a6c23941d98b56 0x79c29c85f88603) (w 0x87c5e04473892e 0x2084045830088ef 0x764221844d038a 0xf041e441c592a6)) (q (w 0x1d6c377861d028a 0x82a0ecc505184a 0x1e041c8821d0642 0xf0c26581448417) (w 0x92419c430181f6 0xf24105820908f3 0x14140ec869501ce 0x40c124877e83b3))))) (q (q (q (q (w 0x82664e8e150672 0x2d404f87d90c05 0x229204fc10b020e 0xd5205ac8db038a) (w 0xce405c867d05be 0x12062d58ad30ec6 0x172a17cc2f91929 0x19f435a40c38186)) (q (w 0x30e06185cc8953 0x276c438835910d5 0xaee15d88d08967 0x39a25ccb1d1135) (w 0x290443e44c18fb2 0x6000888e8997 0x1b6a267c2450671 0x280418b44df892e))) (q (q (w 0xc5e02480ad011a 0x32634886890191 0x1cfc55d80870799 0x1c8468740878cbe) (w 0x1a24130888e89cb 0x23dc1ad81f3071e 0x2c7462f829489d3 0x11a414a44ed825e)) (q (w 0x1d6c34a87f289e7 0x197c2af8c710a0a 0x86c41288a1136e 0x290460f8a151542) (w 0x139c27985350e2e 0x168c276835d1112 0x223c56987631116 0x224447b872109d2)))) (q (q (q (w 0x2d3a273c73f025e 0x1cfc06444e98a72 0x168c27040c9911e 0x116437a85ff0446) (w 0x197c66a84598c3e 0x1386288810b0e42 0x13844448359195d 0xdac3ee8aa11142)) (q (w 0x23dc39080c916c2 0x139c434888f1122 0x68c44544e19116 0x139c19984e1071e) (w 0xd645bb846689c3 0x3447b888b111e 0x21a427087171136 0x3c467f44f389ce))) (q (q (w 0x1f743c084590646 0x2d84612836b0fb6 0x197c6e9888b0192 0x228400684f31112) (w 0x138438b87151136 0x20ac44888f70e42 0x139c434810b0a22 0x17d407585c08193)) (q (w 0x7b41b885ab093a 0x1166344858501d7 0x17e2270cdc30611 0x13de29984f3892e) (w 0x136c3ae868901d5 0x14f624e85aa81d7 0xe82075c8f701d5 0x14fa270c35b09c2)))))) (q (q (q (q (q (w 0x14fe2fa85f3092e 0x155e101847b1b59 0x15660f884990035 0x2da2c8c4b10761) (w 0x3620efc1f103be 0xe0c1a24593893a 0x4bc1eb8b1d052a 0xa34462435786ae)) (q (w 0x5621abc36d06ae 0x19445be415983e2 0x1cc29c84288b4b 0x1c5c38a82948853) (w 0x16de1a98d5c8b53 0x144e32f856f0a25 0x2d9c4b284a304b9 0x86c28c85130a5e))) (q (q (w 0x46c6c7425d8776 0x55c12e85b70a27 0x16da12ec21b17aa 0x383a2ddc5131c6e) (w 0x46c57283e50a2e 0x4dc1c6871f0202 0x55c38f893b06a6 0x51c134834c871b)) (q (w 0xd4c0ab838d1862 0x24ec298896509fa 0xbd417986de828f 0x30c420e841f050a) (w 0x38dc1484269809a 0x144c1a981510152 0x51c52a869104d2 0x16ec29889650e3e)))) (q (q (q (w 0xe0410d825d1276 0x562054c8c10cbe 0xd2c17780b71862 0x2a6054875e828f) (w 0x354405487bd12dd 0xfc405740a986a6 0x8f4117881882b3 0xc3c3dd415582aa)) (q (w 0x9a633b842884bb 0x1362148c04b0d1d 0x69c2ae434b8a4e 0xb624d802c834f) (w 0x197c32c80b311ad 0xe362c28828869b 0x16fa1bac0b906e9 0x4b4511441d835e))) (q (q (w 0xd7403781e3133a 0x9cc51c8414825b 0x192409683610256 0x2d1c1498b5c8257) (w 0x1ff41b0412d895a 0x14dc4368373118a 0x4aa20fc383163a 0xe0c58e838706e6)) (q (w 0x4b420f80b30257 0x1612096c0330e2e 0x29245e844298d4a 0x1bbc57b8b4a8a27) (w 0x1c6c31186210d22 0x1b1420a820f069a 0x134425883b50d7e 0x1c5c05988d709a6))))) (q (q (q (q (w 0x14ca059c0330436 0x83e21480b30d4a 0x2cc0d785bf0b09 0x12b414382971372) (w 0x236c10788d30a52 0xad2059c033025a 0x4b621488d313a2 0x4b426883b513c9)) (q (w 0x12b4095412d91ae 0x236c15a83b509aa 0x86c38b869d025a 0x107c46d40b38166) (w 0x14cc29488d30d4a 0xf3c15a40b38166 0x83c21484d7076a 0x2cc384821b0e2e))) (q (q (w 0x236a096c52911a6 0x4ae294812d0256 0x4ac11c837306c1 0x14dc09688db0e66) (w 0x234a095c0b3163a 0x10040e588db041e 0x203c46b83b5056a 0x1c5c059812b0d3a)) (q (w 0x183c1b040b38436 0x63c0f381ed03d6 0x13441da82290a26 0x232c46b865d0852) (w 0xbbc500412b91a6 0x230c1fd812d85f6 0xfc409588db0706 0x12c4256866b082a)))) (q (q (q (w 0x1c5c46b80770e1e 0x2cc4658b1d0436 0x72c1f883168257 0xd9c461868b16ea) (w 0x312c08083490e0e 0x277c02186250b36 0x12c40b284d5019a 0x8bc12088a71032)) (q (w 0x2c7401987170472 0x4b2021c12b0166 0x232c1c188c30fda 0x1c3c1f888d311ae) (w 0x33625884150cd6 0x1bec27180e50615 0x27941f386ab0496 0xa0412280af0bfa))) (q (q (w 0x168c43686a900b6 0x1cfc56985350ec6 0x13f438f88330d4a 0x105406688db0cba) (w 0x1c3c25087090962 0x235c02188cb0436 0x33605983f111a6 0x2dc55a837f1185)) (q (w 0x1bdc0b181eb10da 0x1884205818f0a6a 0xed401b82290a26 0x234c10d842909ae) (w 0x39646588d70cba 0x745ae86bf1a19 0xcc0fd82930572 0xd74436412b8e9a)))))))) (q (q (q (q (q (q (q (w 0x1fb41f388a70bce 0x236c1c188c30256 0x1c5c46980cd01ca 0x235c02184fd163a) (w 0x9fa066c0b31196 0x23141b08165046e 0x85c108837306ce 0x1d34398812b0e22)) (q (w 0x12b458e87170706 0x2f4c2e340e590da 0x182c2cc86b10516 0x1cfc56987630d26) (w 0xed41dc84d70abe 0x231c41989e514aa 0x12c27c412b8e36 0x5946388414825b))) (q (q (w 0x2b4c3b1869302c2 0xdc311840b0e7e 0x2d742c484d7076a 0x1c6c09581cb025a) (w 0x149c43680e511b6 0x197406684ad0a56 0x1c5c463883311ae 0x2cc46580330436)) (q (w 0x2e12066c04309fa 0x16242a08b5d09d6 0x277c20581490b0a 0x90440c84b102ca) (w 0x2cc02180cd045e 0xce38b8b1d0066 0xa1c14b841d1371 0x12ec1eb82948087)))) (q (q (q (w 0xda444540b3801a 0x3963af8066819b 0x2cc095c38311b5 0x2ce4628067114e) (w 0x552096cd751339 0xa5409541558e2a 0x341a9812d02aa 0x39405982730976)) (q (w 0x51a059c8c500ce 0xcc52040e58a72 0x2cc095c8d10067 0x1d9a059c8c5019a) (w 0x1ac41278d570dce 0x51e019888a825b 0x556256852709a5 0x17d20b0c527199d))) (q (q (w 0x83e3b9837b05fe 0x84622d8457080d 0x10e25685290085 0x2ca10bc6890921) (w 0x198c60b40b386da 0x9062bc8c048473 0x83e2da8809041d 0x15d40328659114d)) (q (w 0x235c38a864f0c5a 0x1960328afc849f 0x26fc149c0210ae9 0x1c541278065114e) (w 0x2cc46186910e42 0x1a4c46b867d0cfe 0xcfc2278b3880cb 0x1c844638833099a))))) (q (q (q (q (w 0x184c05988c30976 0x19c34488d30cbe 0x14b42fc424f825e 0x7b40408b39092e) (w 0x93c2af857b1116 0x184c09780670d12 0x206469865f18ba 0x1c45e283210549)) (q (w 0x1c632f8c5d0e42 0x2b1c085846f0c81 0x1c8414480710102 0x230c12080e70fb2) (w 0x1c641988c70166 0xf0c60581c306d5 0x1f7c0068dc50ade 0x231c144807104be))) (q (q (w 0x7b41d0424f8482 0x13342bd83591116 0x93c34482171672 0x229c14489eb0c26) (w 0x3434888c700e2 0x1c6120812f00ce 0x36542fa849316b9 0x15ec344888b03da)) (q (w 0x37142ca84a10abe 0x1c843b084c9099a 0x4bc03380b31186 0x234c2af820e842f) (w 0x4bc03389f1099a 0xed410b88db1b8a 0x19ec3a0867d00ca 0x194008807080cb)))) (q (q (q (w 0x7cc1ad866c80cb 0xc8c40084c880e3 0x230a107c6f90642 0x361210bc0b3160e) (w 0x4340b6424f86ba 0x317412682490792 0x2e412788a70cbe 0x85c08083390c92)) (q (w 0x1c446283691116 0x604032886d0e42 0x9040738289041e 0x2cc46188db0022) (w 0x120a038c833118e 0x92412988a700ae 0xce405988c3048a 0x129c46988cb0f02))) (q (q (w 0xa241dd83c30df2 0x37145608a2701ce 0x231c41980110482 0x236c05988c30e42) (w 0xe82038c0710ade 0x2ce46e2868903e6 0x2314436835f13d6 0x9041448613052a)) (q (w 0x12ec0328011118e 0x133c163410d80e2 0x39c107886d021a 0x184c14a88c51066) (w 0x4446382410512 0x19405988c30e42 0x762086c0710976 0x20cc2b78ac1094e)))))) (q (q (q (q (q (w 0x197c62e8011118e 0x5b605988c30e42 0x125c29c8b110035 0x129c1e6420f8e42) (w 0x83c4658b39158a 0x31740b6868903e6 0x231408688a70cbe 0x9041448613052a)) (q (w 0x20cc038873f0022 0x12ec05988c3118e 0x31ca038c06510da 0x1c54314410d8646) (w 0x230c390876282db 0x1c433e87410166 0x1c8432c89be841f 0xb8c323831e8483))) (q (q (w 0x1e4c01086dd01ae 0x236a06bc72f00ae 0x235c34880d7041e 0x19f445382410d26) (w 0x2cc46180710cfe 0x37141da816c81af 0x904024802101ae 0x1a4405988c3114e)) (q (w 0x1a4c46b867d0cfe 0x19443683d700e2 0x196038869311ae 0xf74038c21b0471) (w 0x29422382451196 0x1aac01081cb0092 0x5fc11187630d52 0xdac46b87dd0e2a)))) (q (q (q (w 0x1cfc07588d30102 0x19c006837311b6 0x4425d88c710da 0x222c2b785790abe) (w 0x229c3908d2d0af6 0x20603280b31186 0x2960f3868909c1 0x5942d48d690529)) (q (w 0x12ec0528189118a 0x2040f3812f0abe 0x34b42b7857b1116 0x2b746b440d780ca) (w 0x235c075c7151116 0x11cc4658dc902db 0x79c06b88db0e5e 0x15bc2bd888b0102))) (q (q (w 0x2060328d2d0abe 0x15ec2f981e71115 0x19c2978d2d0abe 0x1cbc03285b506e6) (w 0x11cc3a28b3881af 0x157c2bd89f31116 0x9cc03280671a5a 0x35c469872f0102)) (q (w 0xc643978b0a82ff 0x14fa107c08102fe 0x21b4513855f0196 0x12ec05988c3041e) (w 0x35e06b88d30e5e 0x5fc06b837b05fd 0x222c2bd8b6081af 0x14f42fa417f83da))))) (q (q (q (q (w 0x157c107cad30b2a 0x2cc461872116c2 0x236c032817f0d12 0x340d0417f81ae) (w 0x236c0bf88c500ce 0x20413984bb01ae 0x7ba032c0651606 0x19407b886d06b2)) (q (w 0x4746c985aa8103 0x1a2420a88f711a6 0x20446d86bd00f2 0x2cc46180f710da) (w 0x27ac1ac827300ca 0x20cc0fc4079871e 0x20605988c3118e 0x1a54040873f0901))) (q (q (w 0xbb443680f916c2 0x23dc46987a31196 0x1a243b9856f11b6 0x230c39088c71066) (w 0x222c1c780650166 0x86c20a800901b6 0x9cc03c888b0652 0x2655288d706b2)) (q (w 0x157c2b781e715b9 0x162c2748b3880f3 0xe146ea8b090d82 0x352c423844311a6) (w 0x1e425d801d02ca 0x1054113823711b6 0x222c6ba8329052a 0x231400682730976)))) (q (q (q (w 0x23141b4806706ba 0x197c0ec40098012 0x3f4190877a803b 0x18543aa810d0df6) (w 0xa8a03cc4bf0052 0x37419e824504a2 0x1bcc3a183c90662 0x1f243ad8c250436)) (q (w 0xa41e08b3900f2 0x1941b488c71066 0x230c39085050cbe 0x184c14a88db0166) (w 0x2445384bb001a 0x129c0a281d881af 0x35c3df84c50dea 0x231446388330cbe))) (q (q (w 0x230c00488a70e42 0xc8423c40d78166 0x3f43d6878502ff 0x211c4698b090052) (w 0x20cc1988c8701b6 0x2cc4618721118e 0x35c46b87151116 0x229c1b4800d00ce)) (q (w 0x35e03288c50012 0x19419180dd042d 0x9c1e480b31186 0x1d643118c6d184a) (w 0x19426188c71066 0x68632f85670af2 0x5143a9810d0799 0x235a0f7c5fd0c3a))))))) (q (q (q (q (q (q (w 0x15bc0f380eb0342 0xda444580d70abe 0x2445388c500ce 0x5b42bc81ee81af) (w 0x15bc2bd888b03da 0x231c419855f0986 0x229c32c80d700ca 0x2cc46187210012)) (q (w 0x9440998a0482db 0x1c5432c80b31186 0x4cc040833c8267 0x35d41ad886d01ee) (w 0x94406b838f00ca 0x230c3908009114e 0xa3a099c8d70166 0x9c14041a18646))) (q (q (w 0x2b54538401f803e 0x7c099816d0c36 0x229c12886590342 0x230c39080650012) (w 0x38641e6416d8166 0x6e464e818a83df 0x31c434982fd0fa6 0x5b45368a55017a)) (q (w 0x19540f784bf0782 0x68400f81330bfa 0x231c41982510cb2 0x2445380650e42) (w 0x35c1c780b31186 0x1e4407b805c8267 0x236c0438c9d0102 0xa0405e82f5073e)))) (q (q (q (w 0x231c41981a104fa 0x1c8458080d7071e 0x229c32f80b31186 0xeec03280290012) (w 0x184c59c81370d22 0x150c46940878266 0xcd43b18ae511b6 0x1d0c25483eb0df6)) (q (w 0x1e2c1e488170fde 0x1c8446388330f02 0x934124813301ae 0x2445380b31186) (w 0x79433688da82db 0x21b4445873f06b6 0x5b407880f3021a 0x35c3498615010e))) (q (q (w 0x2cc46187211602 0xa400488a70cbe 0x2ce41dd83c100ca 0x19426187c90c26) (w 0x21e00488a70cbe 0x21b407c80f100e9 0x15bc2bd888b014a 0x1efc262855f0af2)) (q (w 0x1944198b01010e 0x24453865f01ae 0x1bd425381ee810f 0x3c4174886c814b) (w 0x13142bc83cd02db 0x35c4638833014a 0x86c00488a70cbe 0x62e0328087004e))))) (q (q (q (q (w 0x7963a0874301cd 0x3dc0f280810df5 0x1e04194835b10da 0x12fc1e0861902da) (w 0x86c013821d0316 0x1c844638833010e 0x230c00488a700ca 0x20606b838f0166)) (q (w 0x2c9c46b87150525 0x130c1da80810266 0xdcc46d408780ca 0x7b4075416d8e7e) (w 0x3ae445855f0ade 0x16c124843d0805 0x105c46586630472 0x3dc0758b0911a6))) (q (q (w 0x36c698886d01f2 0x20cc10d822f190e 0x230c00488a7118e 0x5b404387150166) (w 0x35c099808111ae 0x2b2c46b400980ca 0x1464004c0090102 0x160c2be8b5c80cb)) (q (w 0x21e34488c48103 0xda406bc03f1189 0x21b428f85851116 0x13f46c640eb8a4a) (w 0x143446980f9895a 0x2b4c46d40eb81d6 0xf7a099c5950b6a 0x6c42de416d853e)))) (q (q (q (w 0x7e6293838c8317 0x5b626b8a3502d9 0x14143ad86950301 0x89e0dd8c0e842f) (w 0x1e0418580510805 0x37ec19c83ed0642 0x39c16f86b10fb2 0x23dc1aa85990ec6)) (q (w 0x14628f865d0e42 0x22117c00911a1 0x3414a42378a2a 0x93e24b86e08483) (w 0x4fa144c64b0035 0x8e1e280290046 0x41c0cb85a10339 0x65e2ac8648820f))) (q (q (w 0x6766a587151ad1 0x51a147c5330875 0xa7e468829386d2 0x36bc40c42a5846e) (w 0x222c38a8a37108e 0x140c469869906d2 0x19446586710012 0xa0215ac29311a2)) (q (w 0x86c45386591656 0x18b413a804d00e6 0x2d741e5869f0856 0x230c3388497056a) (w 0x232c152819d0166 0x140c46984fd00ca 0x1ce14988d10012 0xe3c03980670255)))))) (q (q (q (q (q (w 0x140c0044073819a 0x1cbc2da8196819b 0x676004829e832f 0xa54469819711b5) (w 0x19c28182371196 0xa4c4688065001a 0x67427e8073071e 0x17e43b585f080cf)) (q (w 0x10e0e5804280e7 0x6764f586770db9 0x54e1e781530ae9 0x1fa2149c717198d) (w 0x1c845e683e90412 0x72c2a882988413 0xa562a182870086 0x70c2918ca90411))) (q (q (w 0x35e03380d6853f 0x21a083c1bb020d 0x1a7446b408780ce 0x21b414a81bb853e) (w 0x1c5c019803f1116 0x19c46288c71066 0x8dc46884db07ee 0xa5605988c3114e)) (q (w 0x234403389a51189 0x21c14fc295046e 0xd640dd88a6810f 0x230c4638833163a) (w 0x21b444584db07ee 0x231401f89c7052e 0x6ee25680b300ce 0x5410381210b55)))) (q (q (q (w 0x5603388c5010e 0xd6434e82431481 0xa4c0dd8015163a 0x562568067118a) (w 0x231458e83590529 0x13bc4ef41bb80ce 0x372c34688190e22 0x126409085f90102)) (q (w 0xd9c2d581bb03ea 0x19c4628293002a 0x20200ac4ad010e 0x1d3c5ae8a79053e) (w 0xcc38b80150ea2 0x7cc1ad8260802b 0x8dc004851d10da 0x544688067118a))) (q (q (w 0x14a41174009810e 0x234a004c00909fa 0x25e200ac009019a 0x1a2424b801b0b2a) (w 0x14441b782ff0a66 0x234401f886d0216 0x234c03388c5002a 0xce05988c30012)) (q (w 0x35c4368c2f028d 0x230c019801511a2 0x20600488d30166 0xcda043c0150255) (w 0x3bc07a859f056e 0x36e4043888b19be 0x21b408589a5114e 0xcc284808101ae))))) (q (q (q (q (w 0x24469801511a2 0x231405988c3118e 0xadc038400980ce 0x3bc07a848b0662) (w 0x16c5428c510d06 0x86c0988238802b 0x3d40bb8331027a 0x4cc326403380b6)) (q (w 0x42c46984ad0a4e 0x16c019813b0202 0xfc43680150e42 0x3ac38b8067118a) (w 0x2cc46180091196 0x166c6254033918e 0x135403b85af0396 0x12b4293864d026a))) (q (q (w 0x42c19888d30436 0x5401984ab0202 0x3ac05988c3118e 0x21b438b80091196) (w 0x5603388c5007e 0x231400a89a5114d 0x234200ac88b00ce 0x24465801500ca)) (q (w 0x232c032812a802b 0x17d2004c0150012 0xc6c0ac40158b2a 0xce12c826702ae) (w 0x1312032c1db04a9 0x31aa033c4a50ad2 0x158426240718316 0x6f40e781408103)))) (q (q (q (w 0x17442a385ce810f 0x21f4293887e8167 0x35e29389b8819b 0x3ae24b813704e9) (w 0x22090c05507a1 0x294262412b8626 0x198428d83bb1ba6 0x15bc59682168263)) (q (w 0xa407e41338e36 0x338a09aca271612 0x135426983b50abe 0x5660ef801a828f) (w 0x62e21f84490b15 0x25520ddcdb11151 0xeca0dec87f001a 0xa6c49d41cf84b2))) (q (q (w 0x2b2103c96512de 0x24dc4b0828700ae 0x8be331864f0f26 0x220a11bc9a10011) (w 0x5c1d74243801a 0x2212ac019001e 0x16cc184422d845a 0x1a2422586e50bea)) (q (w 0x99e24b85f684b3 0x193c1288049046d 0x8bc2728206846f 0xa1c05686a90cc6) (w 0x8dc579865f12c2 0x81e122864f04a2 0x197c579828712c1 0x9d62348008845f))))))))) (q (q (q (q (q (q (q (q (w 0x2c22149caa10011 0x15bc56083890052 0x1cbc05c83350222 0x1654206864915ca) (w 0x1c84251850304c6 0x1c2c32f8921040e 0x15c05683e5088a 0x9143278251046e)) (q (w 0x22840a181ce8223 0x241b481b31c2e 0x9e408583931106 0x1c3c57982a3040e) (w 0x37ac122864f088a 0x8dc12882730222 0x25dc27141438cbe 0xf9410387210286))) (q (q (w 0x193c1288057015a 0x160c00b40ad848a 0x73c32580730b62 0x1cbc70b82c3081a) (w 0x14442848883092e 0x4446f580ad09fa 0xa8c103865f04e6 0x1c2c0fd83f915e6)) (q (w 0x94432784450e1e 0xfca039c237048a 0x1cc48240ad8ee6 0x914222870b015a) (w 0x2bcc32f864f04a2 0x9046f54073846e 0x1c241fc86c48223 0x9144fc84d309a2)))) (q (q (q (w 0x444299864f04a2 0x25bc47b8af304e6 0x81c32f823700e6 0x16141b480c88287) (w 0x44438b814311ee 0x8dc039896f04e6 0x37aa088c2070cbe 0x13dc2fa88830196)) (q (w 0x23dc344849704ce 0x1a4409586e48197 0x157c47b868916c2 0x444482844b0196) (w 0x1cc4b788f7092e 0x197c103823715e6 0x1ce12882730c9e 0x1e9a065c49702b1))) (q (q (w 0x1a8400441118e3a 0x307c2ab88748287 0xda4004886912a6 0x18cc55d41598542) (w 0x1c8403c41cf8782 0x81e11e800880f3 0x112a11bcb130011 0x21c211ec497026e)) (q (w 0x1aa43c7415982b2 0x72c04a8447048a 0x19644c04095850e 0x28e0518c5a84c7) (w 0x22133c9890b9d 0x19c4372406980d2 0xd1c0044279892e 0xa5e0f9835b052b))))) (q (q (q (q (w 0x229414dc92b0011 0x286c3da8180853f 0xeac31e42a1894a 0x6a400442a3874e) (w 0x23741ab88aa8353 0xad61d684d4854b 0x44215cc2cb0011 0x1f643fc83e90d6e)) (q (w 0x25c2d6880b101a 0xaac00440978132 0xaae4a380088133 0x22163cdef0011) (w 0x106400442cb8dae 0xba60788a3a85c7 0x2f413e8c7105f9 0xf243e9824b0c76))) (q (q (w 0xbb638e86590372 0xbbe2b78b3f1b89 0xe0407242fb9b9e 0x2edc04e40e594ea) (w 0x2765388b750202 0x22188c3110011 0xc3c00442318462 0x8ee11d8008861f)) (q (w 0x22115c22b0011 0x1a8c00442338466 0xc5e34d80088627 0x2218dc98b0011) (w 0xb3400442d385a6 0x2260448008859b 0x22048c0910011 0xab400442cf859e)))) (q (q (q (w 0x22e0458008855b 0x22158c2b10011 0xc5400443038606 0xaa61548008862b) (w 0x2215fc2bf0011 0x21400440838106 0xc7e5098008810b 0x221a3c6450011)) (q (w 0x2d54004434996fe 0xd5e5c48008869b 0x221afc8c90011 0xabc004438998f2) (w 0xe366ee8008855f 0x221cfc9530011 0x269c00443a18cde 0xf2e58b8008878b))) (q (q (w 0x2208fc11f0011 0x373400443d79a46 0xfae382800887bb 0x22101c2030011) (w 0xa34004414f829e 0x68e0d18008851b 0x221f9ca150011 0xb2400443f988fe)) (q (w 0x100660f80088593 0x221eac3d50011 0xb44004440b97e2 0x5e60bc800885a3) (w 0x220eec1dd0011 0x36b4004441789da 0x8fe11f80088833 0x2220ec4670011)))))) (q (q (q (q (q (w 0x714004430d861a 0x2612e8008838b 0x106212ec22b0d7d 0x90c482441f88f6) (w 0x10a611d85908487 0x8ec115859100ed 0x9fe13f887480ef 0x10ee36886c90599)) (q (w 0x10f600b800f04fd 0x10a61f984290661 0x1c3420082c90b21 0x8ec1158590887f) (w 0x111621484d68887 0x21ba121c24312b1 0x111e46e88e9001a 0x2fb41ad848900f1))) (q (q (w 0x214c08681d9065a 0x1f8c1d1812f057a 0x1f2417786150786 0x210428a821b0ade) (w 0x197c1d883ad196a 0x11261038823082a 0x112e0ec82510341 0x2afc41085c90ae2)) (q (w 0x112439e87430e7e 0xebc1d982ef0786 0x15bc28a87e30746 0xec41d68cb51082) (w 0x208c20a865f0436 0x2a4c4294449840e 0x112438f8721106a 0x116e1d783b10662)))) (q (q (q (w 0x20d438f84490661 0x276a224c45b0a62 0x3f41b4832d003a 0x36c09782230f5a) (w 0x14142638c45039e 0x128c28484c50786 0x89403c401d8ade 0x131400e81d70b2e)) (q (w 0x15bc7018c45098e 0x762518509025e 0xfcc69883d71089 0x1126224881281fb) (w 0x3ce25380f3098d 0x197c1dd85190799 0x58c1a3831a88b7 0x5e218dc3eb0306))) (q (q (w 0x6421e41798ca2 0x119e1a288c0887b 0x24c2038c44d00e1 0x22a2226c877001a) (w 0x61a234c2530496 0x1c4c21c416782ce 0x11c34f83bc8873 0xa3c21c8a5b1afa)) (q (w 0x1c4c33883cf1c62 0xcfa147c533092e 0x1964338896f0782 0x14b424b80eb0856) (w 0x24ec02686eb076a 0x4fc26384cd12ca 0x3dc2bd89b11506 0x230428e892910ca))))) (q (q (q (q (w 0x714484433f868a 0xef645281c5801a 0x106219fc95d067e 0x111412e83ef0882) (w 0x16141ee8a410852 0x387c1e7c33f0e2e 0x10cc21643dd9212 0x106609784fd0a22)) (q (w 0x35641fb8209084d 0x24a443289650a4e 0x27941fc442d92de 0x363426a8435076a) (w 0x4f402d893b0a66 0x1064654842d0216 0x2904149821b12de 0xf3c45287170b22))) (q (q (w 0xcfc20083451182 0xf3e19f871707e6 0x86c1da89e5026d 0x15f419884d515de) (w 0x14cc20085911b1a 0x23ca20cc717092e 0xcfc1ee83cf042a 0x86c6a7893a867f)) (q (w 0x11da0a9c3f502a6 0xf3e32f820904a2 0x2f6c05ac0b51211 0xf3c021895d001a) (w 0x230449488651276 0xf764b2833f068a 0x186c01482b70471 0x100c66a80e087eb)))) (q (q (q (w 0x3744ae871707ea 0x1fdc018848b027a 0x25bc32f83dd00b6 0x17342cb85490526) (w 0x158c0eb80b3044e 0x230449488650e86 0x151419f8523068a 0x9fc09388a48167)) (q (w 0xcc4484823b06d2 0x4bc38b821507e6 0x341b68908824f 0x165c4b2812712ba) (w 0x2cc47985630b9a 0x173a059c33f0a46 0x4e41e882670336 0x88c4068bc50a42))) (q (q (w 0x173404b83d0824f 0x13542af83270ba2 0x24a449d85290532 0x16b204bc965095a) (w 0x27946a2419b8336 0x26a407f8027077e 0x16c09e80dd0336 0x1eac3ec8127012e)) (q (w 0x2cc111880d01ce 0x1c5c494833f0a46 0xd14460865f12ba 0xf4c61a8074812f) (w 0x85419889090436 0x42c082810911e6 0x1c5c1a288c110ca 0x4f402d83d0820b))))))) (q (q (q (q (q (q (w 0x11141da81051b72 0x24a42e785cd0abe 0x41638b83451182 0xe3406d87b10889) (w 0x1a0c2e880ff0abe 0x16c027893b07a2 0x230409c8db9027a 0x24a407387ab068a)) (q (w 0x32f207fc95d0e2e 0x4261a288c107a6 0x23cc08482151211 0x25c082859f0216) (w 0x2cc4ae80ff0cbe 0xd14460833f0a46 0x25c149896e812f 0x4c410e8120812f))) (q (q (w 0x3fe2b785230cbe 0x3fc62080f706d5 0x15bc2e88bbf0792 0x1f8404b800d1822) (w 0x2cc07381810fce 0xd14460892910ca 0x23ca04bc33f0a46 0x9d413180b39846)) (q (w 0x25bc33e8715040e 0x15bc3a085050eb6 0xd14460800d1212 0x157c22240ff867e) (w 0x1a4c6368505076a 0x2304149896f0cbe 0x3fc4ae8717068a 0x25bc32f8ce281ff)))) (q (q (q (w 0x174422b84530526 0x148c1a288c10ae6 0x25e07f8097067e 0x340e083e312b9) (w 0x54c1328dec81ff 0x98a082c6990042 0x121447986e10d52 0x18c41da84071846)) (q (w 0x16c3038699040e 0x4bc5c581050cc6 0x230421a828f1276 0x24243448715068a) (w 0x2ca084c09701fe 0x1a9c14282510436 0x198c082810905ea 0xa3c21a893b00b6))) (q (q (w 0xd1446087150d12 0x2ce04b80ff1212 0xadc479834f17c1 0x24a41a288c10506) (w 0x4240df83bc8213 0x1c54391805b0cc6 0x157c1a288c1177e 0xbd4059895d0a3a)) (q (w 0x3fc48483090322 0x14b40bd4121812e 0x714452863712ca 0xc24090893b092e) (w 0x25c07f89090d12 0x9e2090c0b312ba 0x2424344893b0286 0x486090809701fe))))) (q (q (q (q (w 0x1bd413a8d1b0145 0x3dc08484c70dd6 0x25c43281b5037e 0x1c8c5df87151212) (w 0x2304331805b0a3a 0x4841de8109868a 0x157c07f80b312ba 0x18dc64040b3812e)) (q (w 0x1a2405980970366 0x4241de800d1212 0x42600683bd0af6 0x5842fc83b51a15) (w 0x50c12c41218a4e 0x135c1da8407090a 0x4140478d7d095e 0x259467e80210092))) (q (q (w 0x230402d86630242 0x25c0d98689068a 0x2e2c49d87130166 0x4bc084895d051e) (w 0x4161b08b1c811f 0x119c199812f04e6 0x23e084895d011e 0x2a4405b808502cd)) (q (w 0x9c44108591024a 0x55c04685170b8a 0x25941f380210092 0xa3c49d871302aa) (w 0xed420183e507b2 0x86147893b0cc6 0x8fa024c22d00d1 0x12c40248821032a)))) (q (q (q (w 0x8426b870f095e 0x22941a288c100b6 0x2cc04b81b30382 0xa3c5c5893b0e26) (w 0x23cc097810912ba 0x31644794021811e 0x860108909011e 0xa52024c0ef0d8d)) (q (w 0xa7a034c8f3069e 0x23e0d981c101fe 0x2ce38b81f908b1 0x242405981c512b9) (w 0x3202059c097011e 0x21942bd86370262 0x1a244b781b31252 0xd14460808f1212))) (q (q (w 0x4ea07fc0970042 0x1a2084c10b02ee 0x259408489090366 0x24ec5c5805b0242) (w 0x3fc4ae84f70e2e 0x6cc09780b3114a 0x2424344896f0cbe 0x841a288c1011e)) (q (w 0x1dc5204069812e 0x4244b2852700ef 0x1c5c1fb852500b6 0x2ce4798585114a) (w 0x24ec20c822b055d 0x10d41b6812b0166 0x23c484868912de 0x25c01083451182)))))) (q (q (q (q (q (w 0x82422740b380d2 0xdb431b88f312ca 0x4c449d81c5114a 0x2cc4ae851d1ba6) (w 0x24a443280690abe 0x2424344896f0cbe 0x841a288c1011e 0x70c05a4021812e)) (q (w 0x8604b8021039a 0xbf404f8ced0fa5 0x2f413e803d009e 0x1c841518c710502) (w 0x8201ec65904a2 0x5c332404f86e6 0x35042088413001e 0x127c23180710e96))) (q (q (w 0x4dc2a180ad0586 0x1a60fd80570ee6 0x1c5c038c44309a9 0x353c16c80a2811f) (w 0x77a04bc48b0472 0xdcc452409f85e6 0x2ce3288dd0815b 0x22541ce82470b55)) (q (w 0x22745ea81dd023a 0x1bf42ad888d0192 0x86c11588251a62 0x228405682cb0652) (w 0x93a05ac3d503c2 0x1d8c3a386a90d12 0x225406d82ed0e7e 0x8ac6e98bd5104a)))) (q (q (q (w 0xca4444821b0476 0x1a4c34a812b0596 0x224441586510bfa 0x1a44056838f0e3a) (w 0x2f605a88690a3a 0x2f407fcd751141 0x1c19086fa817b 0x43401583cf097a)) (q (w 0x17f452a8a950c3a 0x2d8407f871d0ca2 0x21a41b6888d0192 0x2b439f88911056) (w 0x60205ac0b5017a 0x159c05ec36b0fc2 0x228207fcb610af2 0x224410b81098526))) (q (q (w 0x1a5c1dd83ce8217 0x1fac08584310f7e 0x1d641b587dd0fc2 0x3fc28e80c90e7e) (w 0x222441582630d56 0x22341ad886906b2 0xe3c05680b5069e 0x1e400840b59122)) (q (w 0x51408681d903de 0x1d643aa871d0bfa 0xe0c44640798cb2 0x90403c88a501ff) (w 0x224441582931142 0x21a415588890976 0x1e605a888f001a 0x184c12081971149))))) (q (q (q (q (w 0x42400688690976 0x145427e80b5111e 0x146444a8503113a 0xd4c072407980f2) (w 0x27638e809c81cb 0x324c452410b8cb2 0x2222090c5950b6a 0x2234090810b023e)) (q (w 0x34434852f01ca 0x1d12092c0b5111e 0x21a429781210216 0x225454a88a1001a) (w 0x42e05a888f00f2 0x1c5408582bd1119 0x49444a8a951142 0x2d4447800d10d2))) (q (q (w 0xe0c452410b80f2 0x21a4090c353082e 0x49605a888f001a 0x1e46ba87fb1141) (w 0x17e40a58422824f 0x1d6c2af872f092e 0x34434853900f2 0xf2209dc0b5111e)) (q (w 0x1d043ab8abf0342 0xed41e0813b0e86 0x18740158c25112a 0x224441585fd152a) (w 0x94432c80790e3a 0x49c1ae88890212 0x139c4528503008e 0x42c44e8125111a)))) (q (q (q (w 0x2d4447800d10d2 0xd7422588888057 0xa4c45086511ba2 0x1d0c69684c50052) (w 0x4844468b6b0de2 0x20ac015856f0a2a 0x34434871d1122 0xae03c80b5111e)) (q (w 0x305203cc30f0921 0x326408a40b58b2e 0xe4c05d819300ba 0x1e441918b75001a) (w 0xa0c5388c9d0f5e 0x1761288659183a 0x72c45280c91139 0xac13a40bb83f6))) (q (q (w 0x16c411b88988213 0x15c397840d0c92 0x682085c74d07f2 0x289c09a828b049a) (w 0x1454390800d12f6 0xa9a08ac0e70f56 0x934170827d0402 0x9dc5dc412585ee)) (q (w 0x174463a83d1066e 0x4940438c670726 0x15b4359811507da 0x6e43ec87cf103a) (w 0x20ac2a280e704be 0x21a4090888d1122 0x141428a81cf001a 0x229432f810b0ade)))))))) (q (q (q (q (q (q (w 0x228401584bb0482 0xf82043c88f0212 0x11c41698137006e 0xc5424a80890dbe) (w 0x226432480378626 0xfe4085858d010e 0x42412088a500ae 0x21e01584bb111e)) (q (w 0x1a443481311129 0xac448882b1022 0x1a6095856f04e6 0x229439f8dbb0265) (w 0x21c1c7889100d2 0x2294236889480d3 0x1d6c671873f0776 0x1cfc05640898056))) (q (q (w 0x15c40486e08217 0x1b8208ac12b0d12 0x1a243b186a90a7a 0x454452871b0216) (w 0x197c09580890d22 0x226015808700d2 0x229424e801515a5 0x223439083730b56)) (q (w 0xc200ac68906ee 0x225428e88a50e7e 0x7d411e88690c8e 0x157c00a81b303e6) (w 0x224441580690112 0x5632f80870056 0x5600a81091141 0xc6344853d0dc5)))) (q (q (q (w 0x1c6c034c73f15ed 0xc6401581c70062 0x16aa018c0151112 0x8c418f82d3018e) (w 0x1a4418c802b038e 0x2dac00a888906b2 0xae056873f0062 0x21a2018c2310651)) (q (w 0xac447800d0556 0x1b5200ac0151112 0x5425c402b895a 0x22638b82c6810f) (w 0x32448f852b1139 0x1d343a888a51132 0x2262056c0151136 0x277c1b186670692))) (q (q (w 0xed404781490213 0x2b438885fb0c42 0x209410d8119068e 0xfe42008a410852) (w 0x1c5c19980bb06c2 0x9cc00a889b010e 0x2b613a88a10cbe 0xe041a183470211)) (q (w 0x100441287170852 0x22341fc80151136 0x2222056c087015a 0x5444d80ad0112) (w 0x541c6889a815b 0x290444d40ad815a 0x32d444a40bb802a 0x22344f283fb076a))))) (q (q (q (q (w 0x26b415e821b1112 0xa4c45080ad0176 0x42600a889b0e2e 0x166445283830345) (w 0x21a429181cd0b9a 0x15142b1843f0212 0x223c00a889b0e2e 0x15429d81408217)) (q (w 0x1a4c34a87590372 0x229452a873f1aae 0x68c1c1821b1112 0x4bc2918331058e) (w 0x228432888911056 0x226c38b80ad0526 0x42e085888f002a 0x42c43484290211))) (q (q (w 0x42e00a889b0e2e 0x22840568cd514a9 0x5444d87170526 0xccc1638360822b) (w 0x5444d8b1d0e2e 0x496257843e8243 0x2294097812101fd 0x2ec221810881ff)) (q (w 0x226a05dc0151136 0x13d2084c015024a 0x227439c85270686 0x2fec3b285951686) (w 0x42c38e88911056 0x45434a8693163a 0x1cfc6ab82931142 0x223c43480ff015a)))) (q (q (q (w 0x4844468ccb1112 0x226c08487170176 0x2ee1b680ad802a 0x229207fc6890839) (w 0x426056837315a6 0x226a085c3730159 0x4560568015134a 0x30d46fd821d0791)) (q (w 0xb7c63886af0ae6 0x1d1c183821705b6 0x4863f087a90e7e 0xdaa093c527096d) (w 0x224441588690242 0x228432f80ad071e 0x1cfc3b1888d0526 0xd6c08588a50e36))) (q (q (w 0x42405c8595024e 0x21c2d58399072e 0x2ec44680c9113a 0x1c6c05680151136) (w 0x222200ac10b114a 0x276a00ac015022a 0x844434087871e 0x259205dca65015b)) (q (w 0xf5c2248847003a 0xf2a00ec39f07ee 0xd9c0768099035a 0xae2064c1650c4e) (w 0x38ac1a380b70132 0x324410808b0476 0xe7c00e86ff0e06 0x2a641b48015078a)))))) (w 0x3444380a911e6 0x761a280bb12ba 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,864744459064385564),(3,19948751929819157265170436),(4,905324691513966745),(6,5704785945),(7,128657491853445),(8,50033685340180),(9,17181605972),(10,1277980),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(14,9371851282245565030465),(15,468396903785209861),(16,17046683673),(17,802211744924353257518410235929),(18,1967621538213660038748085652979725),(21,968391031363125350),(22,905316444572622988),(23,62870636617056572025176197),(24,1507497),(25,1071974371340607590),(26,125358554259597),(27,71939498973276527463112806),(29,8154447287659701805158),(30,274853821217828904958502928409),(31,14295769241),(32,531481937547378695),(33,76774833294336121321078881),(34,1144045712696524903),(35,14362927207),(36,3247018786085058797576),(37,15772442726),(39,12953042969),(40,11602029736067659326807038243826720089420366741510),(42,257520848017082000808675057681),(43,17114718310),(46,255041340201718129444413317126),(47,9740205152083120300036),(49,52250896869659252645304639634833558783894118415700138407844061190),(50,95668317429856),(51,409875950307147805),(52,16040058998),(56,1098997070629994661),(57,57728051781671),(58,2109620689871344523598971118075908),(59,1099003667901227208),(60,1153051260469190752),(61,900812294652502148),(62,100067035119783),(64,3579078226249960276036),(65,9731940485),(66,10537279629),(67,106115288473640),(68,1745065),(69,10537246853),(70,9076870068534930620518),(71,118761551593637),(72,13758603405),(74,574472490470229919148681248823),(75,1967594299905833838603212238823430),(76,1433771),(77,3800421132487614685207),(78,67103352950382863124455465),(79,131402445299808),(80,18112881600836621668677578244063543300),(81,2361403943107344596998),(82,17282012686477014816821847005314727940),(83,140201960308801),(84,1144014921941590142),(85,16375758888),(86,17046896766),(87,9076870065234516426854),(89,828721711977111644),(90,3579078226250094518304),(91,11678236816),(93,139652271947841),(94,3911115109378759852060),(96,819750800968704103),(97,436900847076179985),(101,77379443782593026330927200),(102,8006571527915635900440),(105,1098999269787607193),(106,9445732885817342435424),(107,9076798001594171441248),(111,4501537032622733172755),(112,17281708413190526589696146536373886992),(114,968384433085423712),(115,1783483732595408962),(116,51683154108442),(117,968384433957421152),(121,414379549934198803),(124,120960709206105),(126,134150687440960),(127,12953518176),(130,959372285961371800),(131,572010482681241625),(134,4501537032622934777875),(135,6612357715470571326941598606352403),(136,60480052568134),(137,125357748199527),(139,10256777044239291965461),(140,117108659921043),(143,13490266265),(146,1745107),(148,819742003801809042),(149,1581233),(150,572014334193295401),(152,250091696365773243590698541062),(155,15638012006),(161,1941733),(162,3837377684775725506565),(163,73752444949314398782816357),(167,96218610172044),(170,1098999269787607136),(172,105563317854232),(174,20937734515468317633197828346332389382),(182,73753219780124993599979720),(184,1049464070926041191),(188,100616656199781),(191,64874877362211),(197,8154415732770865184865),(202,130307497607301),(204,534852968530387177594783252633),(206,9445804952206466949184),(207,463922444504809545),(209,134153304981656),(211,75566055071195379098968215),(212,120960506822684),(213,17614238565689860834427136301368344592),(220,1769972933713297474),(221,7379517376978602893321),(222,963886878691082305),(227,15637749862),(228,9076766468696171503718),(229,16577650790),(231,454914145805574221),(233,954832945628586008),(234,9445881521097921052768),(235,7248552027),(237,88521357631584),(238,17181450393),(239,95668317397088),(242,217711557312578),(243,88521223381088),(245,88521223315552),(246,106113677893728),(247,141574248130451229660619896995975551565828),(248,88520954880096),(249,106113677860960),(250,106113677795424),(253,17114783846),(254,14295687337),(257,121510330343571),(261,540385181999502115706661357786036221034500),(262,7950996749916597936591788721905699),(263,77379369892011396920426592),(264,4021858630813608386568),(265,396363501955981341),(266,14295769271),(267,15053092658833045274690),(273,1806001730732261442),(274,436900846807261205),(276,125357748953229),(277,1351843),(279,8412611571668608532521),(280,1384613),(281,11342749829),(282,118209782161504),(283,140753461944465),(284,328785315336847385),(285,1351813),(288,1026937271796539457),(289,1026937276159164516),(298,128657491853511),(299,1751958535203815490),(301,2068969203979851894350259825983492),(302,13221798034),(304,140750441873568),(305,60480052191273),(308,905332388095271008),(309,819750800968704162),(310,4685909893919766388768),(311,140203773485158),(312,16040452198),(317,959368437737668755),(319,729666712316706881),(323,118210990497894),(324,9445732883617782571104),(325,262470491963644309505084358662),(326,1499305),(328,9224444023324234039398),(329,229),(330,106115221422176),(331,12953264224),(333,1144035262369865854),(336,262468981064669255241939746839),(337,531481937547124774),(338,864775245390069800),(340,11745452195),(341,1384601),(342,1400995),(344,1925291),(345,32039744327097051387052036),(346,73752444949314402407039108),(347,163424709428498568361369796612),(348,96768433094796),(349,120960507420756),(351,11476967565),(352,360328107062009881),(354,134147331629124),(355,1999017),(356,16779002019),(357,1581225),(358,129754184630436),(359,129754184630412),(360,77379960187803613079511065),(361,129754184581260),(362,240188176162224694735036162068),(369,15839133859),(370,414381199403425812),(371,5152341170814031918944748594856054),(372,3247009793179455217672),(375,31435797989180795943157796),(380,31435871632023757810442248),(381,55614425079957168207863876),(383,106114550341728),(384,31435797966661145585754117),(385,1450159),(386,109962437927015),(389,262473817026188621641226010630),(390,1153052362329948318),(391,1450153),(392,12953460881),(393,1941709),(394,1450129),(395,1941739),(397,129758144471197),(402,1801469541184978962),(405,4353927053985891147849),(411,3691298838),(418,17047036030),(419,1450142),(421,120960709206112),(422,121509793628330),(426,2576128492272046993798200480104454),(427,1157554859559575692),(431,981896881839104064),(442,12953509905),(452,1062955625938657425),(454,1745059),(456,30529029805961730265759748),(464,112711351648396),(465,89070240825411),(470,108312768168068),(471,109412279795844),(472,116009349562500),(473,124805442584708),(483,2028481146727829771642927361236998),(484,262470491963644302907209203716),(486,141574247927619703263784386341938000871428),(487,2089338279058619450611052665053190),(488,32039854998554296940249104),(490,12953264261),(491,1998981),(493,1026937276964864197),(495,1026932878649892996),(500,179226167279687),(501,1925274),(502,179227241136199),(503,68916889244808478203207776),(504,14362935495),(505,1999011),(508,1925222),(509,3800484182882397790244),(510,8634071639123921993782),(512,1745029),(514,262470492258837264976979705860),(516,999917329072070758),(517,1507461),(519,9224471039422762508390),(522,11074158632),(523,101165338452033),(526,140750441873504),(527,14765236371),(531,968391031362732128),(532,16376307923),(541,131407277277348),(542,1053962173263577153),(545,14295916709),(546,134155184283844),(547,954868686333870134),(548,73750452430703277747478600),(550,954873082366459969),(551,633894216818887559941291032672),(554,12953329821),(557,2048733842747781322038237747789828),(558,905329640255725705),(564,819747498070695971),(567,463918594066292761),(570,8707908152265480200294),(574,9445804950007913455774),(582,1513254010118275088),(583,1513262256791060496),(585,14027432032),(587,14027399264),(588,114912455172192),(590,14026940512),(601,101709120864280),(603,9445732883614561083488),(608,1472735358306844738),(613,90170154713112),(616,120960776315076),(620,120960776331477),(623,9445804952208547586144),(633,9445723876418057928800),(635,9445723874768790487136),(640,463922444504834121),(642,7181475932),(643,100066497314844),(645,4685909894469454659609),(651,1044943977483362406),(659,119311441764448),(662,119311441666144),(663,119311441272928),(665,119311307448416),(666,119311307055200),(668,119310501748832),(670,14027333728),(677,1270067323734286354),(690,4685909893919765954589),(702,121510733455456),(703,121510732996704),(705,121510330736736),(706,121510330343520),(707,121509793472608),(709,995415378645057633),(710,121510263226465),(711,995415378107793505),(712,117112149655684),(713,6493974569610130817120),(722,531485236082286630),(723,531485782616457263),(725,1581200),(728,140202699612256),(729,122610244640864),(730,140202699579488),(731,1108004267871117462),(732,140202699120736),(735,1144036915529629793),(737,141304291393633),(745,122610379333728),(746,122610379268192),(747,122610110832736),(750,121510599204960),(751,141302077005920),(752,121510598811744),(753,141302076940384),(754,122601385664534),(756,141301808504928),(757,119311038685280),(758,141301808111712),(759,9445732885817342951520),(761,9445732885817342558304),(762,9445732885816805687392),(764,9445723876418527690848),(773,38387896309796549945917471),(776,3246874671996763054100),(787,137449759260816),(795,47834460299289),(806,8191327264458147430550),(810,495452590638030889),(820,9224480056514400370820),(828,106114550341785),(833,436897547735506969),(835,11879653534),(836,17248559200),(866,1053962173867958469),(873,604179122219364580645621506084),(886,797228950245154852),(913,3394597273063909433349),(918,1148523470512259224),(919,17249067104),(931,69826908004443),(960,14647012050793696116740),(962,14794586003383372529668),(965,15089733908562725355524),(971,3350793),(972,3219725),(973,15906611327),(985,572022027553480751),(986,3350807),(987,3219739),(988,3350811),(991,50033685340228),(992,3318049),(994,7969930299079091871753),(995,3350821),(997,450567),(1000,16376144041),(1004,3252551),(1009,89070240825351),(1011,3252549),(1014,3800484190580187258921),(1017,33551602663466231138893870),(1019,3246955742287815188500),(1025,3318097),(1037,756693807639068712),(1039,9445732883618118344800),(1041,1026909785281298532),(1050,963859390498111574),(1056,954852191243370580),(1058,864780198695960640),(1065,819744202422255670),(1082,729666712316706840),(1147,69825498636343),(1215,64877830266918),(1236,436900846807285789),(1245,117661167190105),(1248,9224371956933029675167),(1249,9076798002144061595798),(1261,101715093749800),(1263,117108324352147),(1266,56631627382820),(1269,11879653440),(1275,7416473913328426647685),(1276,1098999270056067285),(1286,8412580045369423429668),(1294,1053962173263970376),(1296,124809335472341),(1299,50583374045204),(1310,1859748),(1312,1745060),(1315,9076798002144061079635),(1322,59380540940324),(1330,1144031413609152577),(1334,3800484172986323378212),(1335,64874877435911),(1336,56628540227625),(1339,328785314464317460),(1345,3136275277845557878804),(1346,3578997135614385790996),(1354,486445391383535689),(1355,414379550068875332),(1358,3579051196402905620505),(1361,134153371984036),(1364,118207836004499),(1369,463926292795432998),(1371,6612357716075587688611270137028643),(1373,67076987985997),(1376,436897548071485460),(1385,8523792478),(1394,4353827965997123420182),(1401,125357748199465),(1408,3837377677628765667349),(1414,995415378645057565),(1416,122604070322294),(1420,14362787959),(1422,1745080),(1424,69826908004439),(1432,1053962173935091798),(1437,35666890761363059643064389),(1444,1153052361323290800),(1451,117657945448533),(1456,8523710556),(1459,486444290798067748),(1461,67077457846357),(1462,468418894219214865),(1465,14966317174),(1473,7416383839136856023180),(1491,117659959255191),(1497,116561655046169),(1501,118781315506006526395465732),(1502,1053962173263904832),(1503,414379549934166035),(1506,3579064689608527872017),(1510,463926291654434857),(1512,69827176439895),(1514,463926292661215268),(1518,1053962173263822902),(1522,48380189507591),(1523,436896998315237401),(1526,436899197540278292),(1527,1053962173263708200),(1545,48380659310599),(1550,468400752277372933),(1554,486445941138989091),(1556,3246811620502199762961),(1560,905319193217540233),(1562,3837377657284981891077),(1569,100063477383175),(1570,50583441154115),(1575,31435318265738591692202009),(1582,31435797948646747076198405),(1590,486447590608248900),(1591,33551602663466231138893873),(1594,436899747295649815),(1604,32644834507276465109377092),(1611,1053967671761666148),(1613,47832447107097),(1620,3246811622151735681029),(1622,38387305919409498479984711),(1626,9002970490153102508185),(1627,9002979499002228711620),(1630,53330676416537),(1637,16376062121),(1642,1998885),(1645,1053962173263577112),(1647,436900846807261209),(1649,486445941139406916),(1651,2150175607069896720337866078683142),(1671,8523792494),(1674,1744933),(1675,999917328065290387),(1682,436897547735506965),(1686,486439343197167636),(1691,9076820519591300816919),(1697,7896071203610115440665),(1703,328789163828871193),(1706,4353827965996116385811),(1708,73752887684684622807498884),(1718,31435650374687562141933576),(1726,1144042962843959422),(1734,120960776315090),(1741,572013783833567273),(1756,3579064689608527888401),(1757,27448049692),(1764,486444290798067732),(1768,828721712044220508),(1769,31435797948646747076239365),(1780,35666558697448435058401305),(1793,963835197349601287),(1794,864791195691499647),(1800,12349227048),(1810,14295687321),(1820,118761685704857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2297552 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc6be83170635 0x221c0f3829b0b0e 0xda400a40c9801a 0x74064c0c90213) (w 0x764b780bb12ba 0xd9a05dc1ed0029 0x2e0c2988ba7057e 0xc44037815b02a2)) (q (w 0x1bfc1b786790b56 0x2b41ad8329065a 0x8ac194406f86da 0x1be0378908815b) (w 0x42e010803f110d 0xa5a00ec01d00dd 0x84443835b05f6 0x42c4ae83bb0a32))) (q (q (w 0x7449d896f0cbe 0x292037c3451182 0x15bc17784c5043e 0x1bc0648908814b) (w 0x24ec1dd8519014a 0x23044b7865f003a 0x764328929068a 0x2994064c7170345)) (q (w 0x2424199801d12ba 0x221c05488f300de 0x7614983450042 0x52010c5850029) (w 0x1174173406f83ce 0x42e0ea801c8153 0x2a61bc87390151 0x133208ac38f0e59)))) (q (q (q (w 0x15bc07b817d004a 0x22aa012c1c30a46 0x16aa08ac11506e6 0x48622a8185010a) (w 0x3445b8203083d 0x4860b281211156 0x3d405f805100bd 0x20bc4568139027a)) (q (w 0x14202fc1c30a46 0x279402140518916 0x5bc02888b10046 0x22dc02f810113be) (w 0x1ee43f2815f004a 0x1a5412b88a90f2e 0x14141a782171172 0x15942d0859d16c2))) (q (q (w 0x337c34185771156 0x48400a83690386 0x7439f882f115a 0x105406d821b0a46) (w 0x48652088b68087 0x49e1a788ab001a 0x2dac34883890b55 0x1cfc00a8a41116e)) (q (w 0x57c01281208267 0x1e5c3dc805f0206 0x2d8428282170d2a 0x337c34185770aca) (w 0x1cfc45681330386 0xd842918107117a 0x22f402181271152 0x21ac08a801d0526))))) (q (q (q (q (w 0x10e119814e804b 0x9a202fc0011155 0x5c21e8bef075e 0x22da08ac019001e) (w 0x22f2090c8ab001a 0x2562093c6510cb2 0x2702099c9050482 0x5c413841358b66)) (q (w 0x1b8209dc6e50dc2 0x26ea0a0c49d063a 0x3e65d9812f01f2 0x3e40a7c5850211) (w 0xb420a9c5231766 0x157c344875b0d22 0x2ecc07c8585002a 0x7439f871b0a46))) (q (q (w 0x3e60a988f906e6 0x1c20a9c5810029 0x11d405b407184ba 0x1c0404a4157868e) (w 0xcdc69b876482b7 0x25840e5873f012a 0x25638d88ef11ee 0x54203ec07d0d1d)) (q (w 0x1a24227415f818e 0x59e0c7801482c3 0x12bc29a857d09a5 0x1c5c21484d282df) (w 0x2d84348814082f7 0x17d43b1855f0d52 0x1a2424e81f51622 0x720a0c73f0e36)))) (q (q (q (w 0x1cbc00e41818b6a 0x161c18d843c831f 0x4bc08482bb0afe 0x4c397801d03a6) (w 0xda42af81a88213 0x1cfc08486910eb6 0x426009872f003a 0x4220c8c2b10521)) (q (w 0xe3c3ae80130b86 0x424053801c8213 0x4261c1801c814f 0x520c9c5b10039) (w 0x16417c406580ca 0x65e05388fe80b3 0x3e2053c241014d 0x72c0e440f98a4a))) (q (q (w 0x34e38b80d28337 0x1c8a0d0c5911b19 0x196411741a98a36 0x6463a78190836b) (w 0xfba0dfc5250fed 0x129404041c18962 0x7161d482a08103 0x2a2065c5390195)) (q (w 0x1c5c22240a986a6 0x72e1d284048393 0x58205ac4ff0169 0x1ca41954161884e) (w 0x73e2bc81ce83a7 0x5b20aec72902b9 0x198c070416d8e2e 0x75629489c281c3)))))) (q (q (q (q (q (w 0x720ecc74d0039 0x1cc400e41e18e66 0x7b63a4801c83cf 0x720fcc74b0039) (w 0x15c00e41fb83f6 0x80635d801c80af 0x72101c6c30039 0xdcc00e420786f2)) (q (w 0x89e1c5801c8413 0x72116c37b0039 0xe1c00e422f86fa 0x8f61c2801c8467) (w 0x7211fc26f0039 0x1dbc00e42418b72 0x1163ae8044803b 0x170a123c75d0b7d))) (q (q (w 0x59400a424f8eba 0x58e0b1801482cb 0x520c1c1830029 0x162400a416982d2) (w 0x246048801484b3 0x520f1c1e30029 0x22c00a41e983d2 0x21604280148117)) (q (w 0x5212ec57f0029 0x7ac00a425f8b0e 0x76e0ed801483d7 0x520c4c1890029) (w 0x61c00a418d831a 0x560c28014830f 0x1632049c1730125 0x5cc0fb418582e6)))) (q (q (q (w 0x5ce0b9858e83ef 0x189a031c72500c5 0x5c402b426583d6 0x9a610180b684cf) (w 0x1aa402b85fd03a5 0x1b8413386e484df 0xc32133c5330bae 0x9742fa4271862e)) (q (w 0x76c05b427583d6 0xa1c6f4890084ef 0x9e61438d4307ca 0x36210cc70b0431) (w 0x10c05b81eb0932 0xb24422806b0116 0x58c0b281690d0e 0x4d470281928087))) (q (q (w 0x61a035c25d0aba 0xd7c048825f04ca 0x10c1b382eb00d6 0x362021c7030dfe) (w 0x5941f5406b810a 0x58e0b28844826b 0xd9a0c3c1af048d 0x91e15682c902d2)) (q (w 0x27e2132c02109a1 0x15f44fc428f82a6 0xf9c28784028523 0xa6e09b84de8533) (w 0x55e0ed81eb02ad 0x193214fc08502cd 0x149c0f3818103aa 0x86412341d5895a))))) (q (q (q (q (w 0x1c6c6874219855a 0xa9e38d87648543 0xae01581870811 0x2320c3c1af034d) (w 0x1c2c0fc81ed04aa 0x4dc21541a783f6 0x78400e41af892e 0x7e40f68c96855f)) (q (w 0xaf621e8bbc8577 0x11f2157c18f055d 0x7ec00e85d50362 0x8b405b41b1838e) (w 0xbfc14a41c7845e 0x8be5b08056845b 0x1a442af80310182 0x22e40ae88b08183))) (q (q (w 0x2a54477415d917a 0x380c0ae826311c6 0x2c645b08057060a 0x14d429785390026) (w 0x15a0aec6a909fa 0x2fbc5de8263082e 0x57400d854f17ba 0x1aa423586910abe)) (q (w 0x50c36686850d96 0x8c414e4295852e 0x77c0608295053b 0x80a060c6cf0d92) (w 0x157c060829596c2 0x195402b40c18d22 0x1aa400680a710d6 0x22ac131822e857f)))) (q (q (q (w 0x4c2238243057e 0xa5411682bd0afa 0x1aa423586910abe 0x3040a186850d96) (w 0x2d842d28056852b 0x111c12187210d52 0xbc411682bd0afa 0x30414a829d048a)) (q (w 0x1b2423586910abe 0x3060a186cf0d0a 0x24145b080b300ad 0x2ce0a186910abe) (w 0x9740938dd1192d 0x15c2af8369051a 0x1a142358691014e 0x2c7405981430182))) (q (q (w 0x1332059c0c106da 0x147469640c181ee 0x4c1b4887101ee 0x157c15e857d04ba) (w 0x1a14365846b0d22 0x57404f801a845b 0x1b3436586910286 0x1a442af822e813f)) (q (w 0x2c342a7809e82bb 0xd741a9846b0abe 0x2fba04fc22d0166 0x27c12e8bdd04c6) (w 0x1a14354846b02ba 0x2cc116835d06a6 0x5c1d882b4813f 0x14d438b800f0032))))))) (q (q (q (q (q (q (w 0x8b404f80b38afa 0x82204fc68508d6 0x576348855f16c2 0x146443b409f813e) (w 0xecc057422d9766 0x3c12a8019002e 0x6040f380d6845f 0xda40ae8bbc81af)) (q (w 0x842be846b062e 0x6040f3801c848b 0x157c6448012852b 0xeec009429d8d22) (w 0x71a14ec18f053a 0x7cc0c0801b093a 0x146443e8955032e 0xa7427e80f90a1a))) (q (q (w 0x28720f9c245031e 0x335214ec1f903da 0x42c00e8a550dfa 0x27c3488a1d0a9e) (w 0x7cc0c7846b053a 0x6c445841f3862e 0x19745798057034e 0x11ac0f9864f0226)) (q (w 0xc5c64b4113831e 0x69e0c7846b0216 0x94c3c081e50eb5 0xabc477809b0672) (w 0xf9c2ca84e31aaa 0xa41db81a70a02 0x1c7c51384a3152e 0x1a442af829512c2)))) (q (q (q (w 0x1464490885d031e 0xaec1228959126e 0x50c04f846b0226 0xaf410381288053) (w 0x13c427d852f035a 0x5c12a818103ce 0x3440e382bc8137 0xeb421084250a72)) (q (w 0x95400c80170dc6 0x11ac34c8671032a 0x3460148497031e 0x108409585390579) (w 0xeb412a84970dc6 0x44e00c8017001e 0x1bc06e85e50035 0x2c343a18a270792))) (q (q (w 0x1d6c28280130782 0x87410f861d029e 0xaf45de853914aa 0xe8c3f186910abe) (w 0x11ac00780170032 0x19dc5f7815d0bfa 0x325c089864f026e 0xa424b818f08d6)) (q (w 0x2cc2007c31701a2 0x3e235800f062e 0x5e1b4815d1201 0x6c211814b0659) (w 0xed40d184970a72 0x5740cb8503152e 0xabc02386fd002e 0x15f412e810b003a))))) (q (q (q (q (w 0x157c007854f0aa6 0x26a007c029031e 0xa5438681f903da 0x63c235800f002f) (w 0x1b7a007c79b013e 0xa600786dd0bc6 0x5ea04dc22902cd 0xec015409f8042)) (q (w 0x59a015c52909b2 0x135c26982290bda 0x34622981ca8077 0xb4a089c09b04c9) (w 0x20c2358461005e 0x7b403e80ae805f 0x130203ec1fb047e 0xb042e583ed0b32))) (q (q (w 0x4a65dd87e88107 0x4a41f4897f0c79 0x7e32c8251003e 0x2da0a1c71b041d) (w 0x4a41f4414b810a 0xe401783da8253 0x594411823b00c2 0x78c00a81671706)) (q (w 0x8cc1a380b7010a 0x76411e8369048e 0xe61c781330486 0xd1c09d40619c4a) (w 0x59413d4133816e 0xcc411d827f065a 0xe438b836907e6 0x1b146ac406180c2)))) (q (q (q (w 0x4d40a4828f09aa 0x2e005816513be 0x18438b8b1d0192 0x18601c838f024a) (w 0xfcc03084011045 0xe61b480390e2e 0x18601c80ff1209 0xf1c09dc1e90b55)) (q (w 0x23dc1308b1d12b2 0xe4482892110ba 0xdb4477406180c2 0x82401c890500c2) (w 0x2412030c039120a 0x24120a4c0390412 0x18603080390d12 0x208c04281650029))) (q (q (w 0xe4482823b0b56 0x56e09b815a82bb 0x5720cacbe7078d 0x25642d5819503d2) (w 0x2414490885d163a 0x2b419480610072 0xe41b6890480c3 0xf22030c06111de)) (q (w 0x14cc01d40ad8492 0x1c5c04f80210852 0x96404881668077 0x724299809a82bb) (w 0x15a0cac09f0042 0x98a0d1c6a904c6 0x26c0e441a7807a 0x26e5b0855f0aee)))))) (q (q (q (q (q (w 0x100c169821b01c1 0x148c1da82291ada 0x1ecc05140e180b6 0x86c02a8d4f0147) (w 0x1c840e4855f0662 0x38438b81070a46 0x41c47b809b0d22 0xadc051828280ab)) (q (w 0x14a404e84088137 0x38402a893681c3 0xe541ac88bd10ba 0x165447b8961072e) (w 0x23bc390873f0eca 0xe44828061069e 0x16c108808280ab 0x22f4490893702e2))) (q (q (w 0x27409b40838a46 0x1b7424280830836 0x2dac348867d0dc2 0x22f402a89590ade) (w 0x25841ca839906b2 0x165468786a911ee 0x23bc390873f0eca 0xe44828061069e)) (q (w 0x3c37040558292 0xe6429e80838bea 0x1aa402a8397072a 0x1cfc3b285951a1e) (w 0xd3c47787210292 0x15601c890500c2 0x2bcc0b08c9b12c1 0xd3c47788bd00e6)))) (q (q (q (w 0x1841ac8055024e 0x25204ec039120a 0x2bcc32788f7036a 0x15409388bd00e6) (w 0xd3c477809d06b2 0x13c01c890500c2 0xd5a027c039120a 0x4740a880ed018e)) (q (w 0xb8c1ea8823096a 0x25644b08b6b0d22 0x2c741cd839d11ee 0xdb40ee85ab11de) (w 0x2414027888306b6 0x3fc0a4873f0072 0x2414027888306b6 0xa7c2d540398072))) (q (q (w 0x8429a8112809f 0xbc156818a80ab 0x5a40b2858b069a 0x560428167002a) (w 0x8fa017c23d016d 0x152030c6a904c6 0x48c0ea405589ee 0x25612080ca80e7)) (q (w 0xbcc04ec233016d 0xf043a180bc818f 0x2f6671875b0a0a 0xca408d822b1089) (w 0xd4c0f085b70816 0xe4406e833a8197 0x372430e821f0dee 0x1c841dd865f16ce))))) (q (q (q (q (w 0x129c0a281ee81bb 0x1d6406e40e18dea 0x1efc07084c50af2 0x37628c83bb0cbe) (w 0x86c54b875916cd 0xd4c11a83291202 0x23d441d80dd11ba 0x22ac47c85190776)) (q (w 0x9040d1830c81bb 0x17e400d88dd001e 0x37429c84970196 0xe40ca8197031e) (w 0x59a065c8ab00de 0x376119823d0296 0x8ba04ec23d0139 0x274135810b046e))) (q (q (w 0x764123810907f2 0x15c0fd818f047a 0x1b92083ca5501ff 0x2740b8849d062a) (w 0x42e348818f01fe 0x1b8a083c039020e 0x2740b8849d062a 0x44e0d1818f01fe)) (q (w 0x44c4718a9501fd 0xca41a9810b0072 0x2da07fc1070436 0xc341018c3100d6) (w 0x6c0078241068e 0x3fc29c84970bf2 0x882035c06f031e 0x9c30082570f86)))) (q (q (q (w 0x3724311861d18da 0x42c013c3bb0cba 0xeec28c81cf0f7e 0x1ac45680391162) (w 0x454100830c81ff 0x9040c9825f001e 0x63c24b801b0bf2 0x1ac07f8539020f)) (q (w 0x152035c0cb00de 0x65c010806f031e 0x5b4099405580d6 0x1ae2f581db03d6) (w 0x9c418683131779 0x2dc065c1930406 0x14cc0ed81eb0bde 0x840c784f7092e))) (q (q (w 0x76c0f5802e81ff 0x125c119830c805f 0x240454b83bb11f2 0xaf40f68201052a) (w 0x157c12e825f001e 0x42e438851d031e 0x42c017c02f01b9 0x654092806a81bb)) (q (w 0x65c010817b01fe 0x15401c818f01ba 0xabc02e844681bb 0x9c4370824105ea) (w 0xeec22684970536 0xa540de8b57152e 0x3c21e81ed0402 0x21cc2af825d04be)))))))) (q (q (q (q (q (q (q (w 0x340c784bb104e 0x9a4186405d805e 0x17ac0ed81eb02da 0x5ec0ca81250a66) (w 0x65c07fc18f0042 0x15401c80dd00ba 0x21ac07f812080bb 0x13ca02ac05d00aa)) (q (w 0xa245a4405d8a72 0xa540fc8b0d08c2 0x14bc0c080550346 0x37471c88dc81bb) (w 0x2c404a40dd8a5e 0x15c0238198812b 0x125c04a830d0406 0xeec47c8539001e))) (q (q (w 0x24042818a97076a 0x65c2bd803901ba 0x80c00b40b180aa 0x17bc2f981df0926) (w 0x77a00bc1810a5e 0x17404a85ef0196 0xeec47c8539092e 0x5c4808503152e)) (q (w 0x65c2bd80390162 0xa5200bc18f00aa 0x160c12a81ed00c2 0x1cc06980d711ba) (w 0x1f202ec71702de 0x23e41f887ed0096 0x9c2025c8dd1202 0x8040258497012a)))) (q (q (q (w 0x160c059800f1c4a 0x12e01c801700ba 0x5c025853502f5 0x4045234017831e) (w 0x6c0d98139098e 0x20ec09888f9092e 0x1474513890111ea 0x20ec09888f90a5a)) (q (w 0x24040c081e711ea 0x15ec07b818f144e 0x9042ea82708037 0x11bc46e404b8402) (w 0x12c00e82af03f6 0x15f415e81ed0402 0xaf200ec8710b06 0x176186804b8626))) (q (q (w 0xcbc02b8341015d 0x28842508443033e 0x23e40f0871709a6 0xb0426e813c80c3) (w 0x17bc2f984850366 0x16c28880610b2a 0xc5c025406191f2 0x9040c9834704ce)) (q (w 0x7b4113805c8097 0xaf202ec2af03f2 0x1740fc81ed0926 0x184025826f055e) (w 0x41400e88f907e2 0x21c400d81971202 0x12e02a8039002e 0x17613882370579))))) (q (q (q (q (w 0x15c36280470845 0x7dc067805d0402 0x13dc2f781a50326 0x740258533092e) (w 0x21c400d81971202 0x7601c8055002e 0x11e0f682010529 0x61c2f980d503ed)) (q (w 0x11c15e81f90afa 0x7542568527103e 0x6c0cb801d0302 0xe400b887100aa) (w 0x6e1898470802f 0x1c200bc18f002d 0xda402a401d8e2e 0x22aa00bc017008f))) (q (q (w 0xb1a00bc017008e 0x9dc2fa40438086 0x80c5de819304ea 0xca2023c3170626) (w 0x15e4013404b93b6 0xeec32e8c890f7e 0x111a02ac51d004f 0x1bac14681ff0672)) (q (w 0x131403a80070df2 0x1d643df8bbf0352 0x23d441d80550d2a 0x8c402588710a3a) (w 0x65c1dd865d04e6 0x15607884c8800f 0x1e4371800f008d 0x1c47c8677092e)))) (q (q (q (w 0x63c00b803913d6 0x2840ff8338800f 0x1a4c37c80fb1602 0x1314266806701e6) (w 0x20ec1528721004e 0x15ec28c83bb11ea 0x30443840478cba 0x9cc1dd8519008e)) (q (w 0x14b4480405d8af6 0x3dc0c98a270bde 0xc5c1898871177a 0x125c03c811f001e) (w 0x5c01c805d11f2 0x63c0cb80070af6 0xa52003c0170112 0x164a030c1d9018e))) (q (q (w 0xc3c037808500da 0x9a033c369013a 0xb4169844d0d22 0xc3c04e81eb010a) (w 0x34439823104e6 0x65c2818369005b 0x12da033c067037a 0x14bc0c0806103e2)) (q (w 0x5c0038067031e 0x41c116406d8072 0x9cc01681eb09fa 0x65c0c7806106d2) (w 0x5c01c806700da 0x12ec2654017800e 0x84017402d8462 0x1c5c66580c8805f)))))) (q (q (q (q (q (w 0xda4017801680c3 0x52003c209000e 0x2f3200ac09d062a 0x5200bc2510252) (w 0x30941e4402f86d2 0x2ef436f85450d22 0x23d441d83f9026e 0x2d400f40678cbe)) (q (w 0xc8456082130792 0x3cc3908a710df2 0x19a036c57b0a2a 0xd1c05b849b006e) (w 0x1b411e82330072 0xc0428283bb11f2 0x68c0e780a501e6 0x15ec0c285150cbe))) (q (q (w 0x23d402f88ab11ba 0xe40cb80071076 0xdc0178006806f 0xda40f1402f8212) (w 0x7c09b4067813a 0x113436f80b517da 0xc541dd869107a2 0x1c840528dd10172)) (q (w 0x209c1b082bf013a 0x17442428067088e 0x197c0e78c450a0a 0x65c003856f0a2a) (w 0xdc01781b30072 0x19c45540378212 0xbe017803710d6 0xffc673824d0501)))) (q (q (q (w 0x23e44d485d11202 0x23c65a84fd0a56 0x187c3108695076a 0x14140928a410e2e) (w 0x197c2bb88f51076 0x17f40fd8710806f 0xb5c10540678bf6 0xadc14580e704fa)) (q (w 0x23e448083bf1676 0x6dc0478cb50a56 0x188401b8695076a 0x2dc05c80670c3e) (w 0x3f466a80db0232 0x764092823d0a0a 0x237439087171482 0x197c2bb88f51076))) (q (q (w 0x389400388ab0072 0xbc003805f10e2 0x7ec3f68834806f 0x214c33484490a56) (w 0x10040ec8717003a 0x2a00ec38d1482 0x49458e801d06d2 0x7601c8717000e)) (q (w 0xf5c0a6815d07bd 0x1c5c21484d7163a 0xba033c17b0a6e 0xbc0648037003a) (w 0x4d4055401d8212 0x19c12c815317de 0x21ac1b4806d8e2e 0x760178037003a))))) (q (q (q (q (w 0x73c0088c2907a1 0x174428280f7153a 0xbe29185770386 0x65c58e810906c1) (w 0x1c47a805f005e 0xde01c801d025e 0x174428280d119c5 0x424064407183ae)) (q (w 0xdc0068197025e 0x941964037803a 0xdc09080738e2e 0x76003801d025e) (w 0x27201bc2310095 0xdc438404b810a 0x12c169403784e6 0x23d405e86910097))) (q (q (w 0x65c4f582310ade 0x9e451e808c80f3 0x7ec02b88f90e42 0x5e4328865d11ba) (w 0x65c11880790c9e 0x15bc29182d480af 0x65c02b81c301ee 0x1c01c801d04e6)) (q (w 0xde00e80370112 0x65c2b7835d1ba1 0x2e40d981aa80af 0xda404e801500f3) (w 0x73c01381d70a0a 0x15bc139805710e6 0x1e202bc1970a2a 0x1d0404e8015039e)))) (q (q (q (w 0x21cc5b583690e86 0x197428a856f0556 0x12a00ac19700ae 0x1a44118830f06d2) (w 0xaac0164015802a 0x740038039002a 0x18400e4007806e 0x1c0068197025e)) (q (w 0x21aa003c209006e 0xeec052400d8596 0x761ac8024802b 0x1fc0be80e30a95) (w 0x12343ff87990f6e 0x4e463a80710d2a 0x15dc6548a85178a 0x197c34181c31352))) (q (q (w 0xed450640258a46 0x94415183ce805b 0xde32885fd0082 0x1a2405d802109ed) (w 0x237471c89008097 0x1a44034819c80af 0x15bc003871b16c2 0x1c053824f11f2)) (q (w 0x1c66dd821680c3 0x1841dd805d0102 0xe405388ab11ea 0x15bc28a80070e7e) (w 0x19741dd82fa80c3 0x1c63a3807080f3 0xf2203ec2cb00c1 0x1d1c086863d08d2))))))) (q (q (q (q (q (q (w 0x1a543b283c3195a 0x19445b582fb0d26 0x1cfc38d80390bfa 0x1fe1998515000e) (w 0xfdc03f819b1c21 0x184043882f115a 0x1f400388f71172 0x1e628a80788103)) (q (w 0x22a40548b211171 0x21c03c88b10102 0x184003871b0072 0x56c196408180fa) (w 0x22b447b807f1172 0x1c6c03c88b1105e 0xa2a03fc039000e 0x32b408886b106ea))) (q (q (w 0x1a543a387650b42 0x1c6c01c8b6b0d26 0x20bc45680070e7e 0x38445b98d16810b) (w 0x1d942ce88b9050e 0x22c403f88a9010a 0x1f4040801d00f2 0x1cfc38d803900c2)) (q (w 0x5042d5401d800e 0xda404f4061800e 0x1c6c1cb820e80fb 0x1fe344841d000e) (w 0x20636e85e90dbd 0x652042c12502d9 0x2041a3836903b6 0x74c354807d010a)))) (q (q (q (w 0xd2c45c85fd02e2 0xe403088ab029e 0x10ea040c0891162 0x8ac28b8033055a) (w 0x2161b4818c8067 0x2140b583650741 0x8a431085fb081e 0x7240e0821b076a)) (q (w 0x1004019881b0662 0xd2c04083f1024a 0x22ac0a787170192 0x224458865d00c2) (w 0xa5c45540818072 0x14d403e80810112 0xc4c04940818102 0x8ac15482b9059a))) (q (q (w 0x13dc0d082ff03ea 0x100402586890256 0xa84003404b8a66 0x12c00786e10d52) (w 0x20424b812b0d12 0x3c03e88aa801f 0x3e04085330112 0x59c0c4808b02c5)) (q (w 0x29dc081809a8097 0x1c6c0518c3500b6 0x1f601c865f000e 0x1da040c74f0591) (w 0x246403e40778e2e 0xfb4627407d9266 0x5d42a685a31266 0x1e2c1e487ef0ad6))))) (q (q (q (q (w 0x1bd41d586011886 0x18844f286930dee 0xf7c10d84510da6 0x1cfc38d84010662) (w 0x3e401c865f000e 0xed407a80ef0e2e 0x242c03140858392 0x28c03e8d4f14da)) (q (w 0x1c6c6148be50c22 0x3e401c865f000e 0x343c354808280fb 0x21e38d8d4f05ea) (w 0x4ac372817100c5 0x304c043890b1266 0xcc410d807d02ee 0x14143ad86910d2a))) (q (q (w 0x177c2ee85e10ba6 0x1dc293807f0abe 0x1c39f838f04e6 0x3e400780390cbe) (w 0x149c26a40638e2e 0x101c26e83b511d6 0x1aa404184850582 0x6cc5698d0f0b2a)) (q (w 0x1c38d81bf14ee 0x4ac00780390cbe 0x55404240778d12 0x1f6092800f0e2e) (w 0xfe424e81710dc9 0x1f41fe879b0b56 0x4ac344812500ee 0x1c5c03188e30376)))) (q (q (q (w 0x3c003827301f2 0x1aa4014817a80c7 0x1fb41318171019a 0x3c13984bb0072) (w 0x3642d5402990ee 0xb3c22f809905fe 0x10040b6807b07be 0x494095800f04e6)) (q (w 0x336a03bc1c90452 0x1dc2be858307f2 0x18c437812b0052 0x1a240a1402986da) (w 0x18e00380210176 0x1c38d80690321 0x1b1434883b5058a 0x494148814709aa))) (q (q (w 0x18c01485330e2e 0xa600780390cbe 0x62031c50710a5 0xfc01440198102) (w 0xfe401684d48053 0xa438b842919aa 0x15f42c1814f177a 0x67a016c02902f6)) (q (w 0xc2c1dc82b30b46 0xa64355824b077e 0x1c2fe81d31566 0x1a602d80390cbe) (w 0xbf424788030fa9 0x8e420380c505b2 0x335422883b51a9e 0xcc42281c10392)))))) (q (q (q (q (q (w 0x1c5c1f881050802 0x23e402d804900d2 0x20ec29389010a66 0x9cc01c865f09fa) (w 0xa4016853502b2 0xfe2019c00f000e 0x160c02482bd00d2 0x23e4019805b0afa)) (q (w 0x5641b4883b1202 0x13f429385350a66 0x1c0078029005a 0x65401d806a8053) (w 0x1c5c04f85330852 0x3c13980290042 0x1fa455b80ea801f 0xe440dc83c9076a))) (q (q (w 0x2efc17284cd11f2 0x1a4c34a8dd30262 0x197c5138b611202 0x20ec47a871b0072) (w 0x1c07b851d014e 0x8600781970af6 0x19dc07580450dbd 0x2641588901092e)) (q (w 0xb3431b88f9006a 0x1a444f5805d05a6 0x65c2bd803916c2 0x56401088ab0462) (w 0x86003800f014e 0x441e481b90419 0x168c00f4011944e 0x1e141e4832501d2)))) (q (q (q (w 0x1f1431e401f8e36 0x1bec00f82050502 0x1c6c0088b0102ea 0xed422d80070e7e) (w 0x15ec18080f3079a 0x96a00fc0390cbe 0x1bec16c8205066a 0x128c142828115ca)) (q (w 0x1084480804d07ca 0x7c09b80eb035e 0x185430d8539092e 0x116c1e688f9076a) (w 0x8441d88f501e6 0x197c18086950d26 0x1cfc01c80a70e36 0x3c0cb857b000e))) (q (q (w 0x56c0cd80fc803f 0x39446e80170053 0x146428188f91202 0x15ec5b08301003e) (w 0x20ec47a81970e36 0x84003800f014e 0x317200fc0390cbe 0x2447c402d81f6)) (q (w 0xe42598231008e 0x65c00f88ab025e 0x84003800f014e 0x1c6c0bf87808013) (w 0x1aa4186401f800e 0x16ac1b8849d1a1e 0x1c6c5b086910d12 0x862bd80070012))))) (q (q (q (q (w 0x1c6c3ec810f003d 0x4a00fc503000e 0x8400780090d12 0x264032804a8013) (w 0x23e2010c2e3059a 0x8434880270086 0x27ac11888f50abe 0xaac0ac851d0072)) (q (w 0x2400380a71156 0xd7a013c061001e 0xb4c048802104ba 0x9c3ad8691059a) (w 0x22ac39f89eb0462 0x184004800f014e 0x22ac0188351000e 0x1c00780a700c2))) (q (q (w 0x116c0788a828043 0x125c09b8156804f 0x343c01e84468063 0xb34018821b06fe) (w 0x6cc01388f90132 0xc0c41d8dd3039e 0x147401c865f0e36 0x29c01088f502b2)) (q (w 0x1940078061000e 0x1d4431340278012 0xc4c18b82bd02d2 0x18400481eb004e) (w 0x16c174845a804f 0x7c3ed40318a3a 0xed4075890106d6 0x73c01888f90012)))) (q (q (q (w 0x56432f851d1ba6 0xe401088f51076 0x184003800f014e 0x38402a83cc803f) (w 0xc632f851d1ba6 0x186c1dd81a7003d 0x56428e81cf0062 0x29c03088f51076)) (q (w 0xe40038021001e 0xb8c3768218803f 0x8ec16940338456 0xe044228183068e) (w 0x97415e813507d6 0x2374019804b04be 0x24348861b003e 0x14740e78031004e))) (q (q (w 0x23d441d81590cbe 0x8400780a700c2 0x6a00fc039000e 0x1d443a782bd0122) (w 0x2d842af804b048e 0xeec47c8497003e 0x73c0138031076a 0x8400481590a3a)) (q (w 0x18441d88f50072 0x6e003800f014e 0x3841e680df0991 0x197c10f86170c36) (w 0xed411d89f6803f 0x2834422818311f2 0xfe409a83eb17aa 0x12c12f825d177a))))))))) (q (q (q (q (q (q (w 0x23d432f801f0066 0x8455d806f1076 0xe4348873f0e36 0x3c053801b0012) (w 0x1a013c061000e 0x51400b40298052 0x240402b80290bfa 0x13f428c850311f2)) (q (w 0x20ec47a865f004e 0x1c6c010801b014e 0x3c0308039000e 0x12c0b48018802f) (w 0x157c0b381890122 0x3c053801716c2 0x2400d806f00c2 0x1840cb4009800e))) (q (q (w 0x742004c00f0012 0x1f042cc826d0186 0x29c3ee87df0446 0x242b780070976) (w 0x1a4c25d80a706d6 0x182c6228b610d2a 0xe428a873f0ade 0x3e00480070e36)) (q (w 0x34942cc8b6d07a1 0x5e0048007044a 0x71453780ad0679 0x31145f684c70df2) (w 0x1e410d80168033 0x4bc00c835b0652 0x31145b086950d26 0x197c180873f0c16)))) (q (q (q (w 0x1c6c01c851501e6 0x6e004856f000e 0x5c008819b11d5 0xe444298bd111c6) (w 0xb8c00a801f0e8e 0x1a4400d883707aa 0x31145b086950d26 0x3c07983010256)) (q (w 0x1454097873f0cbe 0x15bc003871b0072 0x62007c36d0012 0x740044011802e) (w 0x4402b40198976 0x182c2ce89010a62 0x1d9407988f90c36 0x1a540168015014a))) (q (q (w 0x145432f8b610d26 0x17c47a883b0e36 0x29c01c812f001e 0x15bc003873f0976) (w 0x3e00c82730012 0x1cfc25d80a700e1 0x1454003871b188a 0x6e004856f0072)) (q (w 0x1a54349801110dd 0x3cc016873f0c16 0x209c052861b002a 0x1c6c28a8b61188a) (w 0x1c00c80390cbe 0x6c1b680090ade 0x1454622801b005e 0x64004856f0072))))) (q (q (q (q (w 0xbc0ac4011801e 0x3c008805f11ea 0x12ec05380090072 0x3e00c8273000e) (w 0x2438d80710071 0x462af80070e7e 0xe3c008813b009d 0x167420488b88023)) (q (w 0x22c400480070b2a 0x2f1200ac0070eca 0xa2c3da8db9022e 0x148c3058505042e) (w 0x2439f875b0d2a 0x6601c80070e36 0x6e00780891229 0x20fc32f8d1500e9))) (q (q (w 0x10bc1d280050006 0xe40078915086e 0x7400d88ac803b 0x3240cb40118022) (w 0x6e097800f0022 0x3c008806d032d 0x6c0ac82ab003f 0x82a010c011000e)) (q (w 0x93416e8323183a 0x31bc3f980e70b4e 0x197c3e58d0f0e8e 0x1a4c003871b0012) (w 0x18a013c0390d2a 0x49458e84010016 0x564013800b8e2e 0x1c00781970036)))) (q (q (q (w 0x562013c0110042 0x2d842af801b00ce 0x3c0cb80270053 0x17a013c0070022) (w 0x3c0cb80090112 0x164656402d8022 0xe45e68d9b06aa 0x2c003812d0012)) (q (w 0x4020801b02b2 0x65c34986950042 0x24003871b001e 0x9c32885fd0022) (w 0x440cb80290072 0x7a000c007001e 0xbdc65e400b83fa 0x142c2e685990032))) (q (q (w 0x148c0e68c130eb2 0x56200cc0070012 0x1ca00cc0191c4a 0x4007819703fa) (w 0x2c00dc0110012 0x44000800f032e 0x3c0cb802d0032 0x440008333000e)) (q (w 0xcc410d86d28017 0x6c32f8717024a 0x1c01c800f032e 0x2005c00b0022) (w 0x2c00781971c4a 0x197c31040018022 0x7f419888ad0436 0x3c0cb87170192)))))) (q (q (q (q (q (w 0x41d583a50072 0x74456400b8022 0x600580010556 0x1cfc38d82cb0029) (w 0xb2c454400b800e 0x304c66f80510023 0x17445b084870d26 0x340e185230016)) (q (w 0x15dc003873f0072 0x5a005c0010012 0x3bc1e4821d012e 0x174460985650c16) (w 0x70c29180251952 0x197c2bb873f001e 0x2400380010e36 0xac00340158072))) (q (q (w 0x14c20140178012 0x5fc1f683c90616 0xa9c2cc80e70fb2 0x36c00b88770a3e) (w 0xb8c200887f10ea 0x21bc41388f70256 0x1a443498695002a 0xe4005865f16c2)) (q (w 0x15dc003873f0e36 0x882005c0010012 0x18840ff813f01ea 0xf44011863d017e) (w 0x17f40078007195a 0x2400081c30072 0x85c3e380e70fce 0x17444d4856500a2)))) (q (q (q (w 0x15dc39f81c30a46 0x17f400480410002 0xe432880070e36 0x36008800d0033) (w 0xfec1da8cb710ed 0x21fc198821b13ca 0x21bc47b8717024a 0x1a4c34a800d002a)) (q (w 0x1c01c800b16c2 0x2e00080090aee 0x1a5400a82cb116d 0x2c43e8b610d26) (w 0x15dc0038039001e 0x23e2005c0010012 0x6466f801700a2 0x240422b8693002a))) (q (q (w 0x148c47b85d116c2 0x20ec0ac88dd0386 0x1cfc2bb800b032e 0x1c01c8001001e) (w 0x115c00a400b8012 0x15dc3418b610a0a 0x1c00485230002 0xdb4005400d8072)) (q (w 0x340fe88aa8023 0x2c008800702b2 0x3414688b68023 0x4443e800b001e) (w 0x3601f800b801e 0x5cc2aa8aa901f9 0x135423280010012 0x34c38b84ad0a56))))) (q (q (q (w 0x3446e88f71202 0x38940058009000e 0x57c1ab400d8016 0x474076839d0b56) (w 0x1a441718841096a 0x42bb812b16c2 0x1c00488f712aa 0x65c1ea835b0026)) (q (w 0x2e006800b001e 0x23a4007836d032d 0x2e007800d0016 0x22b2000c3690001) (w 0x1d402d821b1546 0xe9c01c865d0806 0xe940028003107e 0x148c47a8437085e))) (q (q (w 0x2c48a87170012 0x22b2001c00f0002 0x242c00b80370fa2 0x23d438d87170006) (w 0x23dc48c800f122a 0x2401c80010016 0x400588df000e 0x3c01f89148007)) (q (w 0x2c001887311ea 0x3c48a82150002 0xa4c000800b11ea 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h28 h30 h56 h58 h60 h62 h64 h74 h89 h90 h93 h95 h120 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2297552 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z817 1),(R Z1839 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z284,Z3953,Z284,Z284⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u37 Z2712 37)⟩,⟨⟨Z493,Z4071,Z493,Z493⟩,Z1210,Z2225,(R u121 Z2932 121)⟩,⟨Z682,(R u95 (R u93 Z1591 93) 95),Z2362,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z885 u22 22) u26 26),Z1865,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z316 7),Z3974,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1020,Z2064,(R u120 Z2792 120)⟩,⟨⟨Z526,Z4091,Z526,Z526⟩,(R u57 Z1250 57),Z2241,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z736 71),(R Z1658 u94 94),Z2392,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3912,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u90 Z910 90),(R u101 Z1891 101),(R Z2620 u179 179)⟩,⟨⟨(R u7 Z342 7),Z3998,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1109,Z2128,(R u120 Z2839 120)⟩,⟨⟨Z578,Z4116,Z578,Z578⟩,(R u95 Z1372 95),(R Z2274 u124 124),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z770,Z1729,Z2434,Z3473⟩⟩,⟨⟨⟨Z178,Z3929,Z178,Z178⟩,Z948,(R u101 Z1933 101),Z2663⟩,⟨⟨(R u1 Z396 1),Z4037,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1151 u31 31) u151 151),(R Z2193 u171 171),(R u120 Z2909 120)⟩,⟨⟨Z626,Z4141,Z626,Z626⟩,(R Z1445 u124 124),Z2330,(R (R Z3232 u64 64) u191 191)⟩,⟨Z794,Z1762,Z2474,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z828 1),Z1845,(R u121 Z2523 121)⟩,⟨⟨Z289,Z3960,Z289,Z289⟩,Z1001,Z2026,(R u101 Z2736 101)⟩,⟨⟨Z500,Z4078,Z500,Z500⟩,(R u120 Z1217 120),(R u60 Z2229 60),(R u121 Z2937 121)⟩,⟨(R (R Z701 u74 74) u94 94),(R u95 Z1597 95),Z2373,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,Z1869,Z2588⟩,⟨⟨(R u71 Z321 71),Z3982,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1050,(R u57 Z2076 57),Z2806⟩,⟨⟨Z540,Z4101,Z540,Z540⟩,(R (R u90 (R (R Z1335 u74 74) u89 89) 90) u94 94),Z2251,(R u57 Z3013 57)⟩,⟨(R u95 (R u71 Z745 71) 95),(R u37 (R u1 Z1677 1) 37),Z2401,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3916,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z919,(R u101 Z1898 101),Z2644⟩,⟨⟨(R u71 Z362 71),(R Z4004 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1121,(R (R Z2141 u58 58) u170 170),(R u120 Z2886 120)⟩,⟨⟨Z582,Z4120,Z582,Z582⟩,Z1377,(R u37 Z2287 37),(R u121 Z3142 121)⟩,⟨Z775,Z1749,Z2444,Z3500⟩⟩,⟨⟨⟨Z182,Z3939,Z182,Z182⟩,Z961,(R u101 Z1938 101),Z2677⟩,⟨⟨(R u65 Z424 65),Z4041,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),Z2201,(R u57 Z2920 57)⟩,⟨⟨(R u93 Z635 93),Z4148,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u62 (R u30 Z1516 30) 62),Z2336,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z798,Z1787,Z2478,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z847 65),Z1849,Z2537⟩,⟨⟨Z293,Z3966,Z293,Z293⟩,Z1010,(R u120 Z2049 120),Z2753⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,Z1222,(R u60 Z2233 60),(R u121 (R Z2945 u89 89) 121)⟩,⟨Z705,(R u30 Z1620 30),(R Z2380 u126 126),Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 Z901 90),(R u37 Z1875 37),Z2592⟩,⟨⟨(R u71 Z330 71),Z3987,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u93 Z1058 93),(R u121 Z2100 121),Z2824⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94),Z2258,(R u121 Z3037 121)⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 (R u65 Z1703 65) 101),Z2411,Z3425⟩⟩,⟨⟨⟨Z156,Z3921,Z156,Z156⟩,Z926,Z1905,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z366 71),(R Z4008 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1127 u94 94),(R Z2165 u74 74),(R u120 Z2892 120)⟩,⟨⟨(R Z593 u74 74),Z4130,(R Z593 u74 74),(R Z593 u74 74)⟩,(R u90 Z1422 90),(R u101 Z2307 101),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z779,Z1753,(R (R Z2461 u64 64) u176 176),Z3545⟩⟩,⟨⟨⟨Z186,Z3945,Z186,Z186⟩,Z969,Z1957,(R u120 Z2685 120)⟩,⟨⟨Z444,Z4045,Z444,Z444⟩,(R u71 Z1174 71),Z2217,(R u57 Z2924 57)⟩,⟨⟨(R Z647 u69 69),Z4161,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u95 (R u93 Z1582 93) 95),Z2342,(R u120 Z3298 120)⟩,⟨Z802,Z1813,Z2483,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3822,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z859 u89 89),Z1854,Z2551⟩,⟨⟨(R u7 Z305 7),Z3970,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1016,Z2055,(R u120 Z2780 120)⟩,⟨⟨Z520,Z4087,Z520,Z520⟩,(R u120 Z1226 120),(R u60 Z2237 60),Z2999⟩,⟨(R u7 Z720 7),(R u95 Z1639 95),Z2385,Z3373⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3906,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u90 Z905 90),(R u37 Z1885 37),(R Z2615 u179 179)⟩,⟨⟨Z334,Z3991,Z334,Z334⟩,(R Z1072 u69 69),Z2112,(R u120 Z2833 120)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4109,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2267,(R u121 Z3041 121)⟩,⟨Z764,Z1724,Z2418,Z3449⟩⟩,⟨⟨⟨Z160,Z3925,Z160,Z160⟩,Z940,(R u37 Z1910 37),(R u60 Z2656 60)⟩,⟨⟨Z386,(R Z4012 u22 22),Z386,Z386⟩,(R u7 Z1135 7),(R Z2169 u74 74),(R u120 Z2903 120)⟩,⟨⟨Z597,Z4134,Z597,Z597⟩,(R u90 Z1431 90),(R u101 Z2317 101),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z787,Z1758,Z2470,Z3599⟩⟩,⟨⟨⟨Z190,Z3949,Z190,Z190⟩,Z977,(R u37 (R u7 Z1973 7) 37),(R Z2697 u124 124)⟩,⟨⟨Z455,Z4067,Z455,Z455⟩,Z1199,Z2221,(R u57 Z2928 57)⟩,⟨(R u30 Z668 30),(R u95 Z1586 95),(R u62 Z2346 62),(R (R Z3313 u124 124) u126 126)⟩,⟨Z808,Z1819,Z2487,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z823 1),(R Z1842 u164 164),(R u57 Z2503 57)⟩,⟨⟨Z285,Z3954,Z285,Z285⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R Z2722 u181 181)⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,(R u120 Z1212 120),(R u60 Z2226 60),(R u121 Z2933 121)⟩,⟨Z687,(R u95 (R u93 Z1592 93) 95),Z2366,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z887 u22 22),Z1866,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3975,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1021,(R u57 Z2067 57),(R u120 Z2795 120)⟩,⟨⟨Z529,Z4092,Z529,Z529⟩,(R u57 Z1251 57),(R u60 Z2242 60),(R u57 Z3010 57)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1659,Z2394,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3913,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z913,(R u101 Z1892 101),Z2641⟩,⟨⟨(R u7 Z343 7),(R Z4000 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1112,Z2135,(R u120 Z2841 120)⟩,⟨⟨Z579,Z4117,Z579,Z579⟩,(R u95 Z1373 95),(R Z2275 u124 124),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z771,Z1732,Z2435,Z3488⟩⟩,⟨⟨⟨Z179,Z3930,Z179,Z179⟩,Z950,(R u101 Z1934 101),(R u60 Z2667 60)⟩,⟨⟨(R u1 Z398 1),Z4038,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),(R Z2194 u171 171),(R u120 Z2910 120)⟩,⟨⟨(R u93 Z628 93),Z4142,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u95 (R u93 Z1487 93) 95),(R u62 Z2332 62),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z795,Z1763,Z2475,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z833 u145 145),Z1846,(R u121 Z2525 121)⟩,⟨⟨Z290,(R Z3961 u22 22),Z290,Z290⟩,Z1002,Z2029,(R u101 Z2742 101)⟩,⟨⟨Z503,Z4079,Z503,Z503⟩,Z1219,Z2230,(R u121 Z2939 121)⟩,⟨(R Z702 u94 94),(R u95 Z1598 95),(R Z2376 u126 126),Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3897,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z895 90),Z1870,Z2589⟩,⟨⟨(R u71 Z322 71),Z3984,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1051 93),(R u57 Z2080 57),Z2817⟩,⟨⟨Z544,Z4102,Z544,Z544⟩,(R (R u90 (R Z1336 u89 89) 90) u94 94),Z2253,(R u57 Z3014 57)⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1678 1) 37),Z2404,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3918,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z921,(R u101 Z1899 101),Z2645⟩,⟨⟨(R u71 Z363 71),(R Z4005 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1123 u94 94),(R (R Z2142 u58 58) u170 170),(R u120 Z2887 120)⟩,⟨⟨Z589,Z4121,Z589,Z589⟩,(R u95 Z1384 95),(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨Z776,Z1750,(R (R Z2456 u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨Z183,Z3940,Z183,Z183⟩,Z964,(R u101 Z1939 101),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z431 65),Z4042,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u95 (R u71 Z1169 71) 95),Z2206,(R u57 Z2921 57)⟩,⟨⟨(R u93 Z637 93),Z4152,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u30 (R (R (R Z1521 u22 22) u26 26) u29 29) 30),(R u62 Z2339 62),(R u95 Z3247 95)⟩,⟨Z799,Z1788,Z2479,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3814,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z849 65),Z1851,Z2541⟩,⟨⟨(R Z295 u69 69),Z3967,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1011,(R u120 Z2051 120),(R u62 Z2758 62)⟩,⟨⟨Z514,Z4084,Z514,Z514⟩,(R u120 Z1223 120),Z2234,(R u121 Z2980 121)⟩,⟨(R u7 Z710 7),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2381 u126 126),Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3901 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,(R u37 Z1879 37),Z2593⟩,⟨⟨(R u71 Z331 71),Z3988,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u93 Z1060 93),(R u121 Z2102 121),(R Z2827 u56 56)⟩,⟨⟨Z548,Z4106,Z548,Z548⟩,Z1341,Z2260,(R u121 Z3038 121)⟩,⟨Z758,(R u101 (R u65 Z1704 65) 101),Z2412,Z3427⟩⟩,⟨⟨⟨Z157,Z3922,Z157,Z157⟩,Z932,(R u37 Z1906 37),Z2650⟩,⟨⟨(R u71 Z368 71),(R Z4009 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1128 u94 94),(R Z2166 u74 74),(R u120 Z2896 120)⟩,⟨⟨(R Z594 u74 74),Z4131,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u90 Z1423 90),(R u101 Z2310 101),(R u62 Z3166 62)⟩,⟨Z780,Z1754,Z2462,Z3546⟩⟩,⟨⟨⟨Z187,Z3946,Z187,Z187⟩,Z970,Z1958,(R u120 Z2686 120)⟩,⟨⟨Z447,Z4049,Z447,Z447⟩,(R u95 (R u71 Z1175 71) 95),Z2218,(R u57 Z2925 57)⟩,⟨Z652,(R u95 (R u93 Z1583 93) 95),(R u62 Z2343 62),(R u120 Z3299 120)⟩,⟨Z803,Z1814,Z2484,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,Z1861,Z2560⟩,⟨⟨(R u7 Z306 7),Z3971,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1017,(R u120 Z2056 120),(R u120 Z2783 120)⟩,⟨⟨Z522,Z4088,Z522,Z522⟩,(R u120 Z1227 120),Z2238,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z723 7),(R u95 Z1641 95),Z2386,Z3382⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,(R u90 Z907 90),(R u37 (R Z1888 u5 5) 37),(R Z2616 u179 179)⟩,⟨⟨(R u7 Z339 7),Z3992,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1103,Z2117,(R u120 Z2834 120)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4113,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z2270 u124 124),(R Z3050 u124 124)⟩,⟨Z765,Z1726,Z2420,Z3469⟩⟩,⟨⟨⟨Z161,Z3926,Z161,Z161⟩,Z943,(R u37 Z1911 37),Z2657⟩,⟨⟨Z387,(R Z4016 u22 22),Z387,Z387⟩,(R u7 Z1139 7),Z2170,(R u120 Z2906 120)⟩,⟨⟨(R Z598 u74 74),Z4135,(R Z598 u74 74),(R Z598 u74 74)⟩,(R u90 Z1432 90),(R u101 Z2320 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z788,Z1759,Z2471,Z3601⟩⟩,⟨⟨⟨Z191,Z3950,Z191,Z191⟩,Z982,(R u37 (R u7 Z1974 7) 37),Z2700⟩,⟨⟨Z458,Z4068,Z458,Z458⟩,(R (R Z1205 u22 22) u56 56),Z2222,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u30 Z671 30),(R u95 Z1588 95),(R u62 Z2348 62),Z3317⟩,⟨Z809,Z1822,Z2488,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u1 Z825 1),(R Z1843 u164 164),(R u121 Z2516 121)⟩,⟨⟨Z287,Z3955,Z287,Z287⟩,(R (R Z996 u28 28) u148 148),Z2011,(R u101 Z2729 101)⟩,⟨⟨Z497,Z4073,Z497,Z497⟩,Z1213,Z2227,(R u121 Z2935 121)⟩,⟨(R (R Z699 u74 74) u94 94),(R u95 (R u93 Z1594 93) 95),Z2368,Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,Z891,Z1867,Z2583⟩,⟨⟨(R u71 Z319 71),Z3979,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1022,(R u57 Z2070 57),Z2798⟩,⟨⟨Z531,Z4093,Z531,Z531⟩,(R (R Z1256 u26 26) u29 29),(R u60 Z2243 60),(R u57 Z3011 57)⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),Z2395,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u101 Z1895 101),Z2642⟩,⟨⟨(R u7 Z344 7),(R Z4002 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1114,(R (R Z2138 u58 58) u170 170),Z2843⟩,⟨⟨Z580,Z4118,Z580,Z580⟩,(R u95 Z1374 95),Z2276,(R u57 Z3116 57)⟩,⟨Z773,Z1734,Z2437,Z3495⟩⟩,⟨⟨⟨Z180,Z3937,Z180,Z180⟩,Z952,(R u101 Z1936 101),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z401 1),Z4039,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u95 (R u71 Z1163 71) 95),(R Z2195 u171 171),(R u120 Z2911 120)⟩,⟨⟨(R u93 Z631 93),Z4146,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u93 Z1493 93),Z2333,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z796,Z1765,Z2476,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1847,(R u121 Z2529 121)⟩,⟨⟨Z291,Z3963,Z291,Z291⟩,Z1004,(R Z2034 u56 56),(R u101 Z2745 101)⟩,⟨⟨Z505,Z4080,Z505,Z505⟩,Z1220,(R u60 Z2231 60),(R u121 Z2940 121)⟩,⟨(R (R Z703 u74 74) u94 94),(R u95 Z1604 95),(R Z2378 u126 126),Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3898,(R u65 Z62 65),(R u65 Z62 65)⟩,Z897,(R u37 Z1873 37),Z2590⟩,⟨⟨(R u71 Z327 71),Z3985,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u93 Z1054 93),(R u121 Z2093 121),Z2819⟩,⟨⟨Z545,Z4103,Z545,Z545⟩,(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94),Z2254,(R u57 Z3015 57)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u101 (R u65 Z1692 65) 101),Z2408,Z3417⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,Z922,(R u101 Z1901 101),Z2646⟩,⟨⟨(R u71 Z364 71),(R Z4006 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1124 u94 94),(R (R Z2143 u58 58) u170 170),(R u120 Z2888 120)⟩,⟨⟨Z591,Z4122,Z591,Z591⟩,(R Z1391 u89 89),(R Z2299 u173 173),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z777,Z1751,(R (R Z2458 u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨Z184,(R Z3941 u22 22),Z184,Z184⟩,Z966,(R u101 Z1940 101),(R u120 Z2680 120)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4043,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u71 Z1171 71),Z2211,(R u57 Z2922 57)⟩,⟨⟨(R u93 Z641 93),Z4153,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u95 (R u93 Z1580 93) 95),Z2340,(R u95 Z3257 95)⟩,⟨Z800,Z1791,Z2480,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z853 65),Z1852,Z2547⟩,⟨⟨(R Z296 u69 69),Z3968,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1013,(R u120 Z2053 120),(R u62 Z2770 62)⟩,⟨⟨Z515,Z4085,Z515,Z515⟩,(R u120 Z1224 120),(R u60 Z2235 60),(R u121 (R u90 Z2981 90) 121)⟩,⟨(R u7 Z714 7),(R u95 Z1637 95),Z2382,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3902 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,(R u37 Z1880 37),Z2594⟩,⟨⟨(R u71 Z332 71),Z3989,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u93 Z1064 93),(R u121 Z2106 121),(R Z2829 u56 56)⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,Z1355,Z2262,(R u121 Z3039 121)⟩,⟨Z759,Z1712,Z2414,Z3430⟩⟩,⟨⟨⟨Z158,Z3923,Z158,Z158⟩,Z935,(R u37 Z1907 37),Z2651⟩,⟨⟨(R u71 Z369 71),(R Z4010 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,(R Z2167 u74 74),(R u120 Z2898 120)⟩,⟨⟨(R Z595 u74 74),Z4132,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1425,(R u101 Z2311 101),(R u62 (R u30 Z3167 30) 62)⟩,⟨Z782,Z1755,Z2463,Z3550⟩⟩,⟨⟨⟨Z188,Z3947,Z188,Z188⟩,Z973,(R u37 (R u7 Z1962 7) 37),Z2689⟩,⟨⟨Z451,Z4065,Z451,Z451⟩,Z1182,Z2219,(R u57 Z2926 57)⟩,⟨(R u30 Z658 30),(R u95 Z1584 95),Z2344,Z3300⟩,⟨Z804,Z1817,Z2485,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z868,Z1862,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z314 7),Z3972,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1018,(R u120 Z2057 120),Z2786⟩,⟨⟨Z523,Z4089,Z523,Z523⟩,(R u120 Z1228 120),(R u60 Z2239 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z728 u31 31) u143 143),(R u95 Z1642 95),Z2388,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u90 Z908 90),(R u101 Z1889 101),(R Z2618 u179 179)⟩,⟨⟨(R u7 Z340 7),Z3993,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1106,Z2122,(R u120 Z2836 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4114,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1365 u28 28) u155 155),(R Z2272 u124 124),Z3105⟩,⟨Z768,Z1727,Z2430,Z3471⟩⟩,⟨⟨⟨Z163,Z3927,Z163,Z163⟩,Z945,(R u37 Z1913 37),(R u60 Z2661 60)⟩,⟨⟨(R u1 Z389 1),Z4035,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1145 7),Z2188,(R u120 Z2907 120)⟩,⟨⟨Z599,Z4139,Z599,Z599⟩,(R u90 Z1434 90),Z2325,Z3211⟩,⟨Z790,Z1760,Z2472,Z3602⟩⟩,⟨⟨⟨Z192,Z3951,Z192,Z192⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u37 Z2703 37)⟩,⟨⟨(R Z461 u26 26),Z4069,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R Z1206 u22 22) u56 56),Z2223,(R u121 Z2930 121)⟩,⟨(R Z674 u142 142),(R u95 Z1589 95),Z2356,Z3318⟩,⟨Z811,Z1828,(R u57 Z2490 57),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3750,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z827 1),(R Z1844 u164 164),(R u121 Z2519 121)⟩,⟨⟨Z288,Z3959,Z288,Z288⟩,Z1000,Z2022,(R u101 Z2732 101)⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,(R u120 Z1215 120),Z2228,(R u121 Z2936 121)⟩,⟨(R Z700 u74 74),(R u95 (R u93 Z1595 93) 95),Z2370,Z3324⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z892 90),Z1868,Z2586⟩,⟨⟨(R u71 Z320 71),(R Z3980 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1048 u5 5) u22 22) u29 29),(R u57 Z2074 57),(R Z2804 u126 126)⟩,⟨⟨Z535,Z4094,Z535,Z535⟩,(R u90 Z1329 90),Z2250,(R u57 Z3012 57)⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2398,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z918,(R u101 Z1896 101),Z2643⟩,⟨⟨(R u71 Z361 71),(R Z4003 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1115,(R (R Z2140 u58 58) u170 170),Z2858⟩,⟨⟨Z581,Z4119,Z581,Z581⟩,Z1375,(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨Z774,Z1735,Z2439,Z3496⟩⟩,⟨⟨⟨Z181,Z3938,Z181,Z181⟩,Z958,(R u101 Z1937 101),Z2676⟩,⟨⟨(R Z410 u137 137),Z4040,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1165 71),Z2198,(R u57 Z2919 57)⟩,⟨⟨Z632,Z4147,Z632,Z632⟩,(R (R u93 (R Z1498 u89 89) 93) u94 94),(R u62 Z2335 62),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z797,Z1773,Z2477,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),Z1848,(R u121 Z2532 121)⟩,⟨⟨Z292,Z3965,Z292,Z292⟩,Z1005,(R Z2035 u56 56),Z2748⟩,⟨⟨Z509,Z4082,Z509,Z509⟩,(R u120 Z1221 120),Z2232,(R u121 Z2942 121)⟩,⟨(R (R Z704 u74 74) u94 94),Z1606,(R Z2379 u126 126),Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3899,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z899 90),(R u37 Z1874 37),Z2591⟩,⟨⟨(R u71 Z328 71),Z3986,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1056,(R u121 Z2096 121),Z2821⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,(R u90 (R (R Z1338 u74 74) u89 89) 90),Z2256,(R u121 Z3036 121)⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),Z2409,Z3424⟩⟩,⟨⟨⟨Z155,Z3920,Z155,Z155⟩,Z924,(R u101 (R Z1904 u69 69) 101),Z2647⟩,⟨⟨(R u71 Z365 71),(R Z4007 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1126 u94 94),Z2164,(R u120 Z2889 120)⟩,⟨⟨Z592,Z4123,Z592,Z592⟩,(R u90 Z1421 90),(R u101 Z2304 101),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z778,Z1752,(R (R Z2460 u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨Z185,Z3943,Z185,Z185⟩,Z968,(R u101 Z1941 101),Z2683⟩,⟨⟨Z441,Z4044,Z441,Z441⟩,(R u95 (R u71 Z1172 71) 95),Z2215,(R u57 Z2923 57)⟩,⟨⟨(R u93 Z644 93),Z4157,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u95 (R u93 Z1581 93) 95),(R u62 Z2341 62),Z3258⟩,⟨Z801,Z1799,Z2482,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z856 65),Z1853,Z2548⟩,⟨⟨(R u7 Z304 7),Z3969,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1014,(R u120 Z2054 120),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z519,Z4086,Z519,Z519⟩,Z1225,Z2236,(R u121 (R u90 Z2982 90) 121)⟩,⟨(R u7 Z716 7),(R u95 Z1638 95),Z2383,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3905,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z904 90),(R u37 Z1882 37),Z2613⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3990,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u93 Z1067 93),(R u121 Z2109 121),(R Z2830 u56 56)⟩,⟨⟨Z557,Z4108,Z557,Z557⟩,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2264,(R u121 Z3040 121)⟩,⟨Z762,Z1723,Z2415,Z3443⟩⟩,⟨⟨⟨Z159,Z3924,Z159,Z159⟩,Z938,(R u37 Z1908 37),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z370 71),(R Z4011 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1132 7),(R Z2168 u74 74),(R u120 Z2900 120)⟩,⟨⟨(R Z596 u74 74),Z4133,(R Z596 u74 74),(R Z596 u74 74)⟩,Z1428,(R u101 Z2313 101),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z785,Z1756,Z2466,Z3559⟩⟩,⟨⟨⟨Z189,Z3948,Z189,Z189⟩,Z976,(R u37 (R u7 Z1971 7) 37),(R u120 Z2692 120)⟩,⟨⟨Z453,Z4066,Z453,Z453⟩,Z1187,Z2220,(R u57 Z2927 57)⟩,⟨(R u30 Z664 30),(R u95 Z1585 95),(R u62 Z2345 62),(R u120 Z3310 120)⟩,⟨Z805,Z1818,Z2486,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1864,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z315 7),Z3973,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1019,Z2059,(R u120 Z2791 120)⟩,⟨⟨Z525,Z4090,Z525,Z525⟩,Z1229,(R u60 Z2240 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z733 71),Z1649,Z2389,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z909,(R u101 Z1890 101),(R Z2619 u179 179)⟩,⟨⟨(R u7 Z341 7),Z3994,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1108,Z2126,(R u120 Z2837 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4115,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z2273 u124 124),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z769,Z1728,Z2432,Z3472⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,Z947,(R u101 Z1932 101),(R u60 Z2662 60)⟩,⟨⟨(R u1 Z395 1),Z4036,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1148 7),(R Z2191 u171 171),(R u120 Z2908 120)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4140,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1437,Z2329,Z3225⟩,⟨Z791,Z1761,Z2473,Z3603⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3952,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z993 u148 148),(R u101 (R u71 Z1997 71) 101),(R u37 Z2706 37)⟩,⟨⟨(R Z465 u26 26),Z4070,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1209,Z2224,(R u121 Z2931 121)⟩,⟨Z680,(R u95 (R u93 Z1590 93) 95),Z2359,Z3319⟩,⟨(R u1 Z814 1),Z1831,(R u57 Z2493 57),Z3690⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
