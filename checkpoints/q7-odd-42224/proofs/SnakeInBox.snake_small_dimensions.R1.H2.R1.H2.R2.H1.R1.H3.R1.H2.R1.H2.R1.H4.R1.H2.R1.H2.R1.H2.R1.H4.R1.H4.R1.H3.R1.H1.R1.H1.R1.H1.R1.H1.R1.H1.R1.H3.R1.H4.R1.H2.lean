import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3473761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751766563) (lf 1613893) (lf 132506789404901)) (node (node (lf 1433745) (lf 1597447) (lf 1433745) (lf 1433745)) (lf 1044928033423917192) (lf 778319) (lf 1080995317913600174)) (node (node (lf 7822122132367603810436) (lf 13892911144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691421747) (lf 136904298930389) (lf 1720442135784439870)) (node (node (lf 990879889489084564) (lf 1695811) (lf 990879889489084564) (lf 990879889489084564)) (lf 1126002723126591642) (lf 12986944728738600452128) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3359083) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 1630279) (lf 16846266603)) (node (node (lf 82209907429036952849055752) (lf 16107233392) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 401421) (lf 1008921229322190992) (lf 8892402629997261095088)) (node (node (lf 12282224791) (lf 116560312827956) (lf 12282224791) (lf 12282224791)) (lf 6863008549520194945170) (lf 16846119067) (lf 138554573062336)) (node (node (lf 12819095707) (lf 647240) (lf 12819095707) (lf 12819095707)) (lf 1024065) (lf 15772475619) (lf 3473719))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 647245) (lf 68727060930637)) (node (node (lf 14161207443) (lf 116558433779736) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 12544200349672429731908) (lf 1859763)) (node (node (lf 88520954929301) (lf 125356540198966) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730989123407855638) (lf 123709890978005) (lf 3178761)) (node (node (lf 35736342700049) (lf 15436734566) (lf 35736342700049) (lf 35736342700049)) (lf 96111964126363120197550110) (lf 1062977070778040516) (lf 3211591))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (lf 26940786647049) (lf 5436448837) (lf 1080994218402152652)) (node (node (lf 86321931657363) (lf 13892812828) (lf 86321931657363) (lf 86321931657363)) (lf 4362477585) (lf 122060287918278) (lf 16980598971)) (node (node (lf 120407194837147) (lf 16644522042) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 1826911) (lf 3326231)) (node (node (lf 123708011454617) (lf 16644833376) (lf 123708011454617) (lf 123708011454617)) (lf 4362543153) (lf 1071984270166999238) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 6778298403) (lf 46734143692805) (lf 132506789404841)) (node (node (lf 1433759) (lf 1105992) (lf 1433759) (lf 1433759)) (lf 7181033515) (lf 1827023) (lf 62129856946257)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 1117015867454554264) (lf 16980582641)) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (lf 4362559517) (lf 15101321377) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 44535120453701) (lf 16040943787)) (node (node (lf 10805715081) (lf 16912539772) (lf 10805715081) (lf 10805715081)) (lf 11068532859376584917004) (lf 1745107) (lf 974899)) (node (node (lf 13745439023113) (lf 131953475846196) (lf 13745439023113) (lf 13745439023113)) (lf 3825639445) (lf 68725987057755) (lf 3227907)) (node (node (lf 14966841503) (lf 15301640264) (lf 14966841503) (lf 14966841503)) (lf 8389042205) (lf 59930162274341) (lf 3391803))) (node (node (node (lf 40133852209157) (lf 3375485) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 12175328519692063703106) (lf 8389501029)) (node (node (lf 29138736029715) (lf 131951596797976) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 12544200349672429617172) (lf 974903)) (node (node (lf 88520954912905) (lf 138550679928886) (lf 88520954912905) (lf 88520954912905)) (lf 105015642841255) (lf 139103053766813) (lf 3211535)) (node (node (lf 87045020344130017658339344) (lf 2031823) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691372719) (lf 1062977070777794724) (lf 3408201))) (node (node (node (lf 5167489029) (lf 10469212167) (lf 5167489029) (lf 5167489029)) (lf 89464347790445215167578120) (lf 6241755205) (lf 7584211051)) (node (node (lf 117110136283283) (lf 126454307012636) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446953) (lf 122059885166742) (lf 2072701)) (node (node (lf 120409073901723) (lf 12885491776) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 15101321435) (lf 3473689)) (node (node (lf 8265006124671624773776) (lf 16644866148) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953575585) (lf 1071983720075411622) (lf 3424597)))) (node (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (lf 6778331173) (lf 55531042021381) (lf 136904835899561)) (node (node (lf 1187857) (lf 14227767303) (lf 1187857) (lf 1187857)) (lf 10994736881380318601250) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 10256632915856606773254) (lf 100067638165556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550840499) (lf 104576584825608357357961242) (lf 16980517057)) (node (node (lf 6375612447) (lf 15302418532) (lf 6375612447) (lf 6375612447)) (lf 8389091381) (lf 6913040483) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (lf 1026919682161262724) (lf 44535120437257) (lf 62129722712165)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 1728659) (lf 811091)) (node (node (lf 31337759285257) (lf 105565330604086) (lf 31337759285257) (lf 31337759285257)) (lf 12148162724) (lf 68725987057749) (lf 3326211)) (node (node (lf 35736342749209) (lf 16912449608) (lf 35736342749209) (lf 35736342749209)) (lf 4362592311) (lf 13134568224772871192612) (lf 3375425))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 1925325) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 990910679573217428) (lf 2056315)) (node (node (lf 972865490711134344) (lf 12482838586) (lf 972865490711134344) (lf 972865490711134344)) (lf 104465887019158) (lf 123709890863261) (lf 3375377)) (node (node (lf 123708011454623) (lf 125358553464916) (lf 123708011454623) (lf 123708011454623)) (lf 864796144299262110) (lf 108203214782563847118798886) (lf 3539273))) (node (node (node (lf 112710479093893) (lf 12080021511) (lf 112710479093893) (lf 112710479093893)) (lf 92919941079177) (lf 14832738501) (lf 7449960551)) (node (node (lf 99516071190661) (lf 98967321215016) (lf 99516071190661) (lf 99516071190661)) (lf 132503030849705) (lf 48933972287513) (lf 16980484317)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 8254873627) (lf 1843297) (lf 3326235)) (node (node (lf 11476967587) (lf 138553901154406) (lf 11476967587) (lf 11476967587)) (lf 565315) (lf 57731273498665) (lf 3359067)))) (node (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (lf 3557072901) (lf 125908377182341) (lf 1925227)) (node (node (lf 3288473609) (lf 15301640199) (lf 3288473609) (lf 3288473609)) (lf 128654538793122) (lf 62128917192721) (lf 13577312604388730732592)) (node (node (lf 10671562903) (lf 13087703092) (lf 10671562903) (lf 10671562903)) (lf 12282388643) (lf 14832853147) (lf 16711950529)) (node (node (lf 10805829783) (lf 2031683) (lf 10805829783) (lf 10805829783)) (lf 532533) (lf 6913024035) (lf 3522869))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 99135754491495030974873608) (lf 7315742821)) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 51132995624981) (lf 2056419)) (node (node (lf 84628054252200188107210772) (lf 12214460470) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12148048020) (lf 68725987057693) (lf 3424517)) (node (node (lf 35736342732825) (lf 15034081376) (lf 35736342732825) (lf 35736342732825)) (lf 4228341807) (lf 130307497681061) (lf 3506497))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (lf 8486322021408760414342) (lf 1925315) (lf 139104396091597)) (node (node (lf 46731190509573) (lf 10469531676) (lf 46731190509573) (lf 46731190509573)) (lf 62126769446959) (lf 14564352199) (lf 1007707)) (node (node (lf 50031738707987) (lf 123157785346106) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558581) (lf 139103053717661) (lf 3490067)) (node (node (lf 106113677893777) (lf 138552693194836) (lf 106113677893777) (lf 106113677893777)) (lf 4362592313) (lf 131407277777095) (lf 3260747))) (node (node (node (lf 647215) (lf 12482723847) (lf 647215) (lf 647215)) (lf 128104447385737) (lf 15906480269) (lf 132507192090855)) (node (node (lf 117108525670533) (lf 11274838056) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607889) (lf 14564368537) (lf 7986733119)) (node (node (lf 88521223397525) (lf 16644571200) (lf 88521223397525) (lf 88521223397525)) (lf 855786745484361882) (lf 53332690018337) (lf 3227943)) (node (lf 15235080355) (lf 1614019) (lf 62129454227529) (lf 3342687))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (lf 29139809902627) (lf 46734412161093) (lf 136904835916005)) (node (node (lf 1695889) (lf 1105987) (lf 1695889) (lf 1695889)) (lf 1044931881915957384) (lf 909391) (lf 1080995317645164718)) (node (node (lf 7822230220957885309074) (lf 116559507521576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3959857203) (lf 123709622493337) (lf 1720442135247568958)) (node (node (lf 990879889489084556) (lf 1597519) (lf 990879889489084556) (lf 990879889489084556)) (lf 9224227823600260169882) (lf 12986944728738332016672) (lf 3506473))) (node (node (node (lf 11074084997) (lf 3391851) (lf 11074084997) (lf 11074084997)) (lf 125906229436579) (lf 12027628456416746422278) (lf 15906726059)) (node (node (lf 9731940489) (lf 2031623) (lf 9731940489) (lf 9731940489)) (lf 892977) (lf 1728595) (lf 1007735)) (node (node (lf 6715326495144419672198) (lf 123157382692916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 9224371956933029675162) (lf 136355549806784)) (node (node (lf 14966579355) (lf 1695816) (lf 14966579355) (lf 14966579355)) (lf 8389140509) (lf 15504007331) (lf 3506487))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (lf 88859811120685952352403462) (lf 745551) (lf 8389533805)) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 12544200349672429731860) (lf 1728691)) (node (node (lf 119307280507029) (lf 126456051843126) (lf 119307280507029) (lf 119307280507029)) (lf 93696104703966975552176150) (lf 123709890977949) (lf 3211529)) (node (node (lf 53328528744465) (lf 16107044943) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405495) (lf 1062977070778040484) (lf 3227975))) (node (node (node (lf 1140957189) (lf 3539327) (lf 1140957189) (lf 1140957189)) (lf 57727112224777) (lf 6241787981) (lf 1135039063399416012)) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (lf 7583834161) (lf 122060287918230) (lf 16846250171)) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 6510338139) (lf 3375385)) (node (node (lf 123708011454609) (lf 138553498501216) (lf 123708011454609) (lf 123708011454609)) (lf 35737953509409) (lf 1071984270166999206) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (lf 55528894275619) (lf 55530236715013) (lf 136904835915945)) (node (node (lf 1695903) (lf 1695751) (lf 1695903) (lf 1695903)) (lf 3959775267) (lf 1958095) (lf 62129856913457)) (node (node (lf 30238247673875) (lf 131952670539816) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 1794139) (lf 16980582625)) (node (node (lf 2214846491) (lf 15033172035) (lf 2214846491) (lf 2214846491)) (lf 8389140539) (lf 15101305049) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 40136939708425) (lf 15772442795)) (node (node (lf 11879456905) (lf 85772107743256) (lf 11879456905) (lf 11879456905)) (lf 1433647) (lf 14698586323) (lf 1007715)) (node (node (lf 18143619768329) (lf 16644472884) (lf 18143619768329) (lf 18143619768329)) (lf 31339638464533) (lf 53332555816989) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 15435874376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1024029) (lf 13134568226422340206660) (lf 3211583))) (node (node (node (lf 40134925950981) (lf 3391869) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 1695949) (lf 7315693645)) (node (node (lf 46730922074131) (lf 16644243480) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 117112149942421) (lf 7986798647)) (node (node (lf 720660063086346376) (lf 105565599039546) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617327796375) (lf 123709890928845) (lf 3244303)) (node (node (lf 106113677910173) (lf 16912449615) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 1892455) (lf 3424585))) (node (node (node (lf 9887797112474236461060) (lf 10470088732) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826474012186542088) (lf 7315497029) (lf 7584211047)) (node (node (lf 86321931657349) (lf 131951865233436) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 1777753) (lf 1711436586065690716)) (node (node (lf 120409073868947) (lf 12885549120) (lf 120409073868947) (lf 120409073868947)) (lf 35737953443865) (lf 15101321375) (lf 3490073)) (node (node (lf 8265006124671490523280) (lf 138553766936676) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953460897) (lf 1908841) (lf 3473749)))) (node (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (lf 29139809902597) (lf 97926681079912863791333380) (lf 136905372803241)) (node (node (lf 1140957193) (lf 14228185172) (lf 1140957193) (lf 1140957193)) (lf 102816082649251) (lf 62128917192777) (lf 13577312605488510992432)) (node (node (lf 100615582834835) (lf 102266661453876) (lf 100615582834835) (lf 100615582834835)) (lf 12148170915) (lf 14967087323) (lf 16980385985)) (node (node (lf 6375596055) (lf 15435874371) (lf 6375596055) (lf 6375596055)) (lf 483357) (lf 7181475939) (lf 3391797))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 57729796874249) (lf 68727060930667)) (node (node (lf 1812127763) (lf 102264782405656) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 14698569875) (lf 811059)) (node (node (lf 31338296188937) (lf 12214362166) (lf 31338296188937) (lf 31338296188937)) (lf 12148162708) (lf 53332555767837) (lf 3350935)) (node (node (lf 53328528793625) (lf 14227767375) (lf 53328528793625) (lf 53328528793625)) (lf 4362592303) (lf 13134568226422339960868) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 1794255) (lf 139104127639781)) (node (node (lf 29138736029701) (lf 100066027552796) (lf 29138736029701) (lf 29138736029701)) (lf 4362477615) (lf 972894631594852500) (lf 1024123)) (node (node (lf 972865490711117960) (lf 12482895930) (lf 972865490711117960) (lf 972865490711117960)) (lf 100617260679318) (lf 139103322218653) (lf 3457297)) (node (node (lf 88521223381137) (lf 126458065109076) (lf 88521223381137) (lf 88521223381137)) (lf 864796144030826654) (lf 108203214755541699262988326) (lf 3162443))) (node (node (node (lf 112159850864772) (lf 12080701492) (lf 112159850864772) (lf 112159850864772)) (lf 97318121824393) (lf 15906480325) (lf 7449960495)) (node (node (lf 117108257235077) (lf 100066832859176) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607919) (lf 53332287234073) (lf 139105000063196)) (node (node (lf 2214830101) (lf 125357211287616) (lf 2214830101) (lf 2214830101)) (lf 94905178124557991190806554) (lf 53332690051161) (lf 3375389)) (node (node (lf 12013838499) (lf 16644964464) (lf 12013838499) (lf 12013838499)) (lf 581699) (lf 62129454243913) (lf 3391835)))) (node (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (lf 6778429477) (lf 954875284410613892) (lf 109412288176133265261609002)) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (lf 3288686629) (lf 101553310987325458780586000) (lf 16175194349)) (node (node (lf 12282175639) (lf 12080185396) (lf 12282175639) (lf 12282175639)) (lf 12282388627) (lf 16846151899) (lf 16175079617)) (node (node (lf 12819112095) (lf 2031811) (lf 12819112095) (lf 12819112095)) (lf 4362510365) (lf 15504023779) (lf 3359031))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (lf 56628003282983) (lf 99135754527523827993837576) (lf 68727060930661)) (node (node (lf 14161191059) (lf 10201137176) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 46734814781461) (lf 2056403)) (node (node (lf 84628054252196339615170568) (lf 13893025846) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1499191) (lf 68725718556749) (lf 3482023)) (node (node (lf 53328528777241) (lf 15301640271) (lf 53328528777241) (lf 53328528777241)) (lf 4228341791) (lf 130307766132933) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 3408255) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 1925339) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (lf 4362477609) (lf 14564352151) (lf 1007675)) (node (node (lf 10404369013426501156891) (lf 125356808634426) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813353) (lf 139103053652125) (lf 3277077)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 4362592289) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792726454291169416) (lf 1695823) (lf 132507192058031)) (node (node (lf 117110136348821) (lf 13087604776) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026295952) (lf 16711950553) (lf 7449862207)) (node (node (lf 121506572230805) (lf 138551351017536) (lf 121506572230805) (lf 121506572230805)) (lf 1126004372998078634) (lf 53332689952801) (lf 3375401)) (node (lf 15235113123) (lf 1630403) (lf 62129454227497) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 55530505183301) (lf 128108608659625)) (node (node (lf 1302663) (lf 1597575) (lf 1302663) (lf 1302663)) (lf 1044931881915941000) (lf 1712335) (lf 1076488969238724782)) (node (node (lf 7822230218758660702340) (lf 123156577386536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187619) (lf 136903762026649) (lf 1720439936224313406)) (node (node (lf 990878240020267148) (lf 1695939) (lf 990878240020267148) (lf 990878240020267148)) (lf 4362559541) (lf 12986944727638820388896) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 12027736546106338197510) (lf 16040943843)) (node (node (lf 10805715085) (lf 2031751) (lf 10805715085) (lf 10805715085)) (lf 892965) (lf 6107603027) (lf 974947)) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (lf 3557187621) (lf 1810525) (lf 3187075)) (node (node (lf 12819095703) (lf 14227767368) (lf 12819095703) (lf 12819095703)) (lf 434205) (lf 15772442787) (lf 3522871))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 876623) (lf 7584194637)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 12544182333624451366932) (lf 137454121795762)) (node (node (lf 88520954929289) (lf 131953610063926) (lf 88520954929289) (lf 88520954929289)) (lf 93696104730989123407757334) (lf 139103053766869) (lf 3195149)) (node (node (lf 53330676293657) (lf 16107823216) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 1044961022799544484) (lf 3342663))) (node (node (node (lf 5167521805) (lf 10200743943) (lf 5167521805) (lf 5167521805)) (lf 89462576903014139050622984) (lf 7315529805) (lf 1135039063399366860)) (node (node (lf 99516339626131) (lf 123155772080156) (lf 99516339626131) (lf 99516339626131)) (lf 7583703057) (lf 118761350283414) (lf 16846119099)) (node (node (lf 120407060603027) (lf 12885450816) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542185) (lf 6510338079) (lf 3408153)) (node (node (lf 8264866511433774596240) (lf 126459138850916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208975238511067168) (lf 1044962122311188646) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (lf 3557105701) (lf 55531042086981) (lf 136905372803301)) (node (node (lf 1695919) (lf 1105999) (lf 1695919) (lf 1695919)) (lf 7181000739) (lf 1712209) (lf 62129856716849)) (node (node (lf 30238650343447) (lf 16644374568) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 6376104027) (lf 16980582593)) (node (node (lf 2214846487) (lf 15033983072) (lf 2214846487) (lf 2214846487)) (lf 483381) (lf 8302034753247350751392) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (lf 810740302977712260) (lf 48933703852103) (lf 9224444023324234498218)) (node (node (lf 11879587985) (lf 92369177608216) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 14295916691) (lf 1007699)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (lf 11363446580124630417428) (lf 68725718605909) (lf 3260675)) (node (node (lf 1318945) (lf 16107044936) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 13134568226422340206628) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 1679555) (lf 8389501005)) (node (node (lf 46732801122323) (lf 138548666662936) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 121510330671253) (lf 16712016089)) (node (node (lf 972865490711134356) (lf 12482797626) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015642742935) (lf 139103322218709) (lf 3260687)) (node (node (lf 106113677910169) (lf 16913129596) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309487) (lf 61029808365639) (lf 3457353))) (node (node (node (lf 86321394720901) (lf 11274616839) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826477860678582280) (lf 100344827939109294114897932) (lf 62129856897071)) (node (node (lf 99516339658901) (lf 16644276252) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 53332287332425) (lf 16980599021)) (node (node (lf 981871590655615122) (lf 13893107776) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511056563710617616424) (lf 14967070879) (lf 3522841)) (node (node (lf 3422871587) (lf 131956831289446) (lf 3422871587) (lf 3422871587)) (lf 106115624206496) (lf 62129454243941) (lf 3490133)))) (node (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 125908377247941) (lf 1080992019110461608)) (node (node (lf 5435957261) (lf 15033171975) (lf 5435957261) (lf 5435957261)) (lf 129205167055019) (lf 53331750363153) (lf 13577312605488510795824)) (node (node (lf 10268893331) (lf 105565196386356) (lf 10268893331) (lf 10268893331)) (lf 12148170899) (lf 14832853203) (lf 16712081633)) (node (node (lf 6375858207) (lf 15436636262) (lf 6375858207) (lf 6375858207)) (lf 1024059) (lf 6778806307) (lf 3473717))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (lf 30239321546787) (lf 99135754527527676485877828) (lf 7584194667)) (node (node (lf 82814444134824463330082835) (lf 105563317338136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 1744981) (lf 679987)) (node (node (lf 48930482233353) (lf 13087719478) (lf 48930482233353) (lf 48930482233353)) (lf 99517749035156) (lf 68725987057741) (lf 3391749)) (node (node (lf 53330676293663) (lf 14228774996) (lf 53330676293663) (lf 53330676293663)) (lf 4362592287) (lf 128108474425541) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6715398561535624495238) (lf 1925327) (lf 139104396091621)) (node (node (lf 46730922074117) (lf 102265050841116) (lf 46730922074117) (lf 46730922074117)) (lf 7583703087) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 1269787) (lf 13893058618) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 139103053717709) (lf 3358995)) (node (node (lf 106113677893785) (lf 131955623329876) (lf 106113677893785) (lf 106113677893785)) (lf 860289795624386718) (lf 108203214782563847118569510) (lf 3195211))) (node (node (node (lf 647185) (lf 12214255623) (lf 647185) (lf 647185)) (lf 128104984289447) (lf 13758931085) (lf 7449927727)) (node (node (lf 117110136316053) (lf 102265856147496) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 15101272277) (lf 8255299679)) (node (node (lf 6241361941) (lf 126456722931776) (lf 6241361941) (lf 6241361941)) (lf 138001528610971) (lf 53332690051153) (lf 3178785)) (node (node (lf 15235063971) (lf 138554572243056) (lf 15235063971) (lf 15235063971)) (lf 680003) (lf 62129454243881) (lf 3490139)))) (node (node (node (node (lf 4630814725) (lf 3506535) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 1026932878448541828) (lf 16040960235)) (node (node (lf 5436088337) (lf 15435874311) (lf 5436088337) (lf 5436088337)) (lf 352293) (lf 101553901283135817486237712) (lf 16175194289)) (node (node (lf 100615985488019) (lf 12080242740) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 14967070875) (lf 138555110064352)) (node (node (lf 14966595743) (lf 16912449603) (lf 14966595743) (lf 14966595743)) (lf 8389140533) (lf 15772459235) (lf 3408183))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 99135754527527676485877768) (lf 62129722662989)) (node (node (lf 10403111059) (lf 10201194520) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 48933972254741) (lf 2056371)) (node (node (lf 84628054252200188107210760) (lf 116560447045686) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93694038668630720082395158) (lf 68725718556701) (lf 3514795)) (node (node (lf 53328528777233) (lf 15302516836) (lf 53328528777233) (lf 53328528777233)) (lf 4228309039) (lf 128108474179749) (lf 3547567))) (node (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (lf 1384489) (lf 1053962173398220994) (lf 9298240007368016167116)) (node (node (lf 46732801122309) (lf 10469572636) (lf 46732801122309) (lf 46732801122309)) (lf 3288670225) (lf 14564253847) (lf 16980599019)) (node (node (lf 10404369013426501148690) (lf 126456320278586) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339772813337) (lf 9298167940976811344076) (lf 3211543)) (node (node (lf 106113677861009) (lf 126458870415456) (lf 106113677861009) (lf 106113677861009)) (lf 35738356228145) (lf 131407143526599) (lf 3440973))) (node (node (node (lf 1187975) (lf 12885426183) (lf 1187975) (lf 1187975)) (lf 1044931881915957412) (lf 663631) (lf 131407411994799)) (node (node (lf 117110136283269) (lf 11274879016) (lf 117110136283269) (lf 117110136283269)) (lf 1080969475564880016) (lf 15101272217) (lf 1720442135784570974)) (node (node (lf 121506572230797) (lf 589891) (lf 121506572230797) (lf 121506572230797)) (lf 1126004372998078618) (lf 12986944728738600517712) (lf 3408169)) (node (lf 8338730055520019054755) (lf 1728707) (lf 57731139051561) (lf 3408225))))) (node (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (lf 3557072931) (lf 55531042054213) (lf 136905372803303)) (node (node (lf 1433735) (lf 589831) (lf 1433735) (lf 1433735)) (lf 1400875) (lf 1695943) (lf 1974385)) (node (node (lf 7822230220957885309060) (lf 125355600674856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187603) (lf 136904298930329) (lf 14093861976347205419070)) (node (node (lf 990879889489035404) (lf 14227767363) (lf 990879889489035404) (lf 990879889489035404)) (lf 532539) (lf 15101321437) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (lf 125906229469349) (lf 1035941177349128326) (lf 16846282987)) (node (node (lf 11879456909) (lf 16912449543) (lf 11879456909) (lf 11879456909)) (lf 7315169293) (lf 5704933395) (lf 974931)) (node (node (lf 18143619768341) (lf 126455917625396) (lf 18143619768341) (lf 18143619768341)) (lf 3825639461) (lf 53332555817045) (lf 3195139)) (node (node (lf 14966579351) (lf 15033172040) (lf 14966579351) (lf 14966579351)) (lf 1024053) (lf 1876069) (lf 3211577))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 876635) (lf 68726792429645)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 12544200348022960848916) (lf 974951)) (node (node (lf 119307817394327) (lf 16644489270) (lf 119307817394327) (lf 119307817394327)) (lf 93696104730988573316399126) (lf 121510733455517) (lf 3162383)) (node (node (lf 53330676293649) (lf 2031695) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405471) (lf 1062975421309026468) (lf 3375433))) (node (node (node (lf 1946263557) (lf 10201653272) (lf 1946263557) (lf 1946263557)) (lf 89464347826477860678582308) (lf 5436448781) (lf 1957999)) (node (node (lf 117108525670547) (lf 125354795368476) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 122060287819926) (lf 1135045110511911098)) (node (node (lf 120409073885339) (lf 13087801408) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542169) (lf 12913153249393756454942) (lf 3424537)) (node (node (lf 8265006124671624773784) (lf 131956697071716) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953575601) (lf 1071984270166769830) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (lf 2751766533) (lf 46734412128261) (lf 132506789388457)) (node (node (lf 927837191354318982) (lf 1695879) (lf 927837191354318982) (lf 927837191354318982)) (lf 7181131819) (lf 53331750395977) (lf 62129722499121)) (node (node (lf 10256524826167014998022) (lf 138549740404776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282405043) (lf 6241869851) (lf 16980517089)) (node (node (lf 4228128799) (lf 15301640259) (lf 4228128799) (lf 4228128799)) (lf 3959857181) (lf 1859683) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (lf 1026913085091496068) (lf 57729796874309) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 98966247473176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 1794259) (lf 1007667)) (node (node (lf 31338296188949) (lf 102266795671606) (lf 31338296188949) (lf 31338296188949)) (lf 99517816152213) (lf 53332555767885) (lf 3285391)) (node (node (lf 18144022470681) (lf 2031688) (lf 18144022470681) (lf 18144022470681)) (lf 4362592315) (lf 13134550210374361710628) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 1794253) (lf 132507057873125)) (node (node (lf 29139004497941) (lf 92369446043676) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 990910679573217476) (lf 16712007896)) (node (node (lf 972861642219094152) (lf 13087752250) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465887019174) (lf 123709890928797) (lf 3326223)) (node (node (lf 123705863954585) (lf 123159530176596) (lf 123705863954585) (lf 123705863954585)) (lf 105015911309471) (lf 108203214782563847118798918) (lf 3490121))) (node (node (node (lf 112710479126669) (lf 11275395112) (lf 112710479126669) (lf 112710479126669)) (lf 89464347826477860678565896) (lf 14832771277) (lf 7584210991)) (node (node (lf 117108525703317) (lf 138548935098396) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 53332287332377) (lf 16980599005)) (node (node (lf 981886983952621714) (lf 116561118134336) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 1008928926708908190) (lf 3244315)) (node (node (lf 11208532131) (lf 16644882534) (lf 11208532131) (lf 11208532131)) (lf 1597507) (lf 57731273498697) (lf 3539285)))) (node (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 125907840311429) (lf 1117024664621449384)) (node (node (lf 2214731785) (lf 15033491552) (lf 2214731785) (lf 2214731785)) (lf 129205167022243) (lf 62127843385361) (lf 13577312605488242360368)) (node (node (lf 100615985504407) (lf 12080144436) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 16846135515) (lf 16712081601)) (node (node (lf 10805829787) (lf 16107724912) (lf 10805829787) (lf 10805829787)) (lf 8389091357) (lf 7181492323) (lf 3506485))) (node (node (node (lf 188423) (lf 3506545) (lf 188423) (lf 188423)) (lf 56627600613411) (lf 99135164195684672269221896) (lf 68726792478821)) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 51132995625029) (lf 13651140118577370775602)) (node (node (lf 84628054144109948558278664) (lf 12214403126) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 99517749035156) (lf 53332555702301) (lf 3416479)) (node (node (lf 18143888220177) (lf 15033172047) (lf 18143888220177) (lf 18143888220177)) (lf 4228341815) (lf 130307497681093) (lf 3473729))) (node (node (node (lf 92918464454789) (lf 3359103) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 1794243) (lf 132507057823949)) (node (node (lf 46732801155093) (lf 105563585773596) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 990910679573102740) (lf 1007723)) (node (node (lf 50029725442067) (lf 116560715481146) (lf 50029725442067) (lf 50029725442067)) (lf 855784546461073558) (lf 121510330736797) (lf 3424531)) (node (node (lf 123705863938201) (lf 16644735060) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 128108608643271) (lf 3244363))) (node (node (node (lf 647199) (lf 12214919222) (lf 647199) (lf 647199)) (lf 128104447402121) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 99516339626117) (lf 105564391079976) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607913) (lf 16711885013) (lf 7986864191)) (node (node (lf 85837127537679366701088780) (lf 131954281152576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 102816351084699) (lf 53332690051105) (lf 3211559)) (node (node (lf 11476983971) (lf 16913465468) (lf 11476983971) (lf 11476983971)) (lf 811075) (lf 57731273269289) (lf 3277149)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539303) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063587) (lf 1026937276495052932) (lf 15906726115)) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (lf 401445) (lf 1080987069898670284) (lf 16175177961)) (node (node (lf 12282159251) (lf 13893009460) (lf 12282159251) (lf 12282159251)) (lf 12550824083) (lf 14698569883) (lf 138555109933248)) (node (node (lf 10671579287) (lf 16913031292) (lf 10671579287) (lf 10671579287)) (lf 532509) (lf 15369789603) (lf 3424567))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 99135754527527676485861384) (lf 7584194661)) (node (node (lf 12013723795) (lf 13892780056) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 51132995510293) (lf 1859795)) (node (node (lf 84628054252200188107194376) (lf 123157516910646) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855654) (lf 105181121531399715726917660) (lf 3547567)) (node (node (lf 53330676293661) (lf 15435874383) (lf 53330676293661) (lf 53330676293661)) (lf 4228309023) (lf 130307497435301) (lf 3178821))) (node (node (node (lf 756683911430455428) (lf 3473791) (lf 756683911430455428) (lf 756683911430455428)) (lf 31339370061861) (lf 1679437) (lf 1135039063399416036)) (node (node (lf 83417800140907063963435012) (lf 10469629980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703081) (lf 14161600663) (lf 16980599003)) (node (node (lf 102815008792731) (lf 131953878499386) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558569) (lf 9298167940976811278492) (lf 3277079)) (node (node (lf 123705863905425) (lf 131956428636256) (lf 123705863905425) (lf 123705863905425)) (lf 35738356162593) (lf 127008828350631) (lf 3457357))) (node (node (node (lf 1302673) (lf 12886007872) (lf 1302673) (lf 1302673)) (lf 8560081976655523119240) (lf 647239) (lf 1080995317913796814)) (node (node (lf 6641530511650192507012) (lf 11274936360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466419) (lf 16711884953) (lf 1720442135784570942)) (node (node (lf 720662262378037388) (lf 1597512) (lf 720662262378037388) (lf 720662262378037388)) (lf 1126004372998013082) (lf 12986944728738600517664) (lf 3424553)) (node (lf 1351717) (lf 1859779) (lf 62129453998121) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac425d85ae976304542714baf8916121c2f34ac786a20d3c08b8ac6975b092c1a74bab8cce1bfa5d4c5150a2613825d3c3cb0792023a553c2f5154d2e9602d80ae9747192432189e69743124c34c4b9f8b3617825cec10909c52e6e43d808e973304242b084e28c5318a414c4b978452170a5cac16303012e4e36987009723139427384af0add2e3e27b84e2971b12a426a47db8fb611225c5c311066d2e2610a85fb04dd2e1e31786f2970b0c041a14b838ab213425c0c5450a452dfe24a843c95570d4c1a882c715552c1e3718b0696fb1afc2f44b7b866a1b0c2694b798ffe16125bbc04503fe09ea5bac5970b32282a5b9c53109852dc635684c296df0434085872a96db08545b5c30106592d062038b4096d30cb435a84c296cf15842744b6594da1a625b1c80f0b552d860dd858495771bac407cabb101d2cae2798b4a8edb13cc595476790861d9a39fc73f0ed91d263a4807a96bf16442e74b5d81ea0cca3c0c0fb06651cee39d878096b701ec3f088450e8d2d66127834e96af1af4198477f90861dfa5aac22706612d4e30085c296a30344595476b94ea161239ec2330ed609b439e8782943309bc1f28a190efd2d3e24981c5087e0f945a6ca190f952d2e24985849693047c1a947d78fae11225a3ca9d16612d16174836b00a609bc09f8a378f0220d43b447e7946e1f9a5a1c80b0ef92d062c885aa964f1b7435c85e10bca1c245934b3f8236139259ec4070bf216ca59dc23304cd2ce627781c502712c6605e8b18966f13fc3674b358a662cc2599c5af0d621312598c4ed080e1322597c3ad069d2cae0dd8b2a965b13c4595c053027d2ca608d8350964f0b243404b2581ae1312591c06f03052c861d68b1f859e0fb258ec14504f52c6e123834e8fb3083c137472f88921cbc3ec4b19833e05ba58bc8050ed52c5650c876695eb166c3028af494672bec1148a3296270c3c1a94a338502170c2e28473004a106a0e7c1cf14652c462ff849308792c3e08d8352961b1b2c11e833e961717ac10d85b28997132c20d4b09847a17dc1354afd8a8a2bf2583c31707860df2582c0b9160714640b647ad8e9a20a43d64b018c2208a41404aff882a133a57ec4ab09a92bee11484190b892be62b484af09c12bde08b808e95eb08842e14af38c4e1b123e9c0f309a50be612785e285e70be4179808e8e4b1c943e9844895e316442d64aef85da27fe24c869883d7187434082cb058a0dea0f3c6c9076219ac2fa89fe8133079c03f81ea812f026404b83e48e0b068c28e856e813710ec04d84348e071c14351870295db1aa4357870095d724ac10a89e895d30b2415f828295cf213c3f4c8430fd12b9636483b706810f3e0af83cf06f91e2e3c582a895c719ac3484ae18d721bca56fc59f0b852b763ea844895b70e1c4b14ad98742278a56bc30f06652b560778ad38ab212a42684ad1862e0f3c1a84acf85260dea559c3c515652b3627f89ae95970a0c0f7828494ff14c42c2481594fe2052564c3c306a12b1e125808e946b28d42624ac5873a2332561c66b0ba12b062cd85c0957f19542e14abd8dca0e0a55dc83510a12ae6123831906a52ade3cc832c956b091413d41e183c2141c0a84a15865a28542d74ab3878e023a558c80f106a1faa557c24b07920d52556c2bd1557066c0474aa985de092c141478d906a1e32553c2ef011d2a9634c85b3154720bc405c84d10152a8610f8330953f0c4c1984789909a1e22549c0e915252a762c28a7194e21f9a54dc31501c60cca3c3c8470f0d2a6635e86f28e6f202c39b882f0d312a5e18883309313262400a4a95912626d40474a93895a0312406c8431019253e4a7887b00292a461138338951f0bdc1414a8d922a2a2e496870d12552a2637e8a8790ae1fea542c31506652a0e36085c4950328743bd4a7f90b220b23cdc79b10b21d8a53ec07b08921d2442387d494f7116c2af4a798802134a53bc54f09a129d63dc8803900a200a2dec6cd0b7a134a539c5050d9d212e4258a71909a1ff2537c4a909c929b6512882e94d71a4c534c6fd14cf215c4164a65862a03a4199481990862062531c41909a91e9639f87a494c318442e14a5f8a6606fc2bf4a5d8bd61b3a42bc85910ad296e1b583e494b303f419c4a579032210c42e4a55861e0d42529c6e10d89294640a85d0949f166c30285e2949b067c05e8122949719ac3494a498ac21bf2523c59b0bc529162ac86f2948721743cfc8430f3d2906187824f069e17942f385a105961a0251fc4f70d9d28f625586c4947708f42e847998e7e1e6251cc4a909c11e4e3c98a37909a1d9251ac7ed0f2d28ce0ef808e907720ec35b4a3180f601543a388450e8128be07d8336945b1b2c2e886b3068528ae29286ea8e9f1f14399c07b0e661d3a514c4010989289e06383328fdb1cf43f64a25909a212a511c8091443216440a4a1f8f62287642c879a94370014007822e9433210c3da472b800201ec39388470e911ca6000872b0e51285e2d68a158f2a284e41a880e8f771cfc3dd4a11909a1f9a507c0c7066d28362068a0b8002112439488410fad28260b38380940f21343c94a058c12093c1414a0392a2256c4ab8a01880e130222cc459002927fe11e835f0ba21acc19f423f847e19b42e84537892214dc2c249fd870e25824fdc359125527e61ac8361115d) (ReplayFast.packedGroup 6 0xa9e5fd82a7182102d6253810b0169307600888209833129c26142a7876e0a9a60ac013002200244144bf9802600440048832854f0d8c184870d17ba1c244b7887d12ca25ac4bb84ef05be1b2436d8c1318322fe45868677067e042c11a896900a617fc2498c15183a1cec3f880a104de0a9c34c4c1d892613bc400876910be161459686ff0a4e14bc06a866914152fe63d087a30f9a2c5c4018bf912d1306618483630db6304c36482df12d6259443e81b303861ccc60c8b0d0cee2fbc5e5812b041e25a42ff8b1104de306e3c287d098330b7c4b589650f421e7c3f8885d0e021bfc2b1857b0cd21f6c3228699182f17fc4b44c1580a60d8c33b810d09de2fbc5e580d5027e301c5884c138d9208e4337833f14861bfa608c70d11692fee5fd89fc981f03dc072883c97f72fec56d4c0d8c7e2cf2605c05305d217fc5a74c0983020ccc06183131081301e3e68768980b0c540728332980729342714c01892229f25e2c5fd17892ffe3e5880317f12fee5ba838712ae22cc1d882db0e161c244ac895f038a2fea5fec1c517f12fee1f287b50f721d9c3e5880312a22fe627780530bfe124c5968bf7887e2fd625f858497e70e1c4894a0f83fe283a5bcc1bb0a6613bc5bc8ae497e32c34540826697df0edc364830906c619dc5ec833e97db25841c488ec97d7004c008894e97d3014c5884be780260044411484d8712238a396c05309e62c4206cc0131099019e06c80670812012c107872c97b308e45ec4be58e1a23ba5f1c94b0e1a258a5f0c4fb13c52f7e009801110792f763868bdb8e1625c25ecc23516dd2f5e20484c896f3124c3b38b7897ab04ec3b18a1d0ced2f4e16f869897a31a645e7c77f10610b46029877b0f8e2f3421e843f07e611fc2048b6f04720b441364bcd846a08041354bcb88fe1d3c2124b8189da22ea5bac35f06c222b256ec39f070e23524cfc6030b36266e2e285c3132f11cc20d4995842209ba4c8c6c9067d26361e3856e93131b9429149858b3a1b124c1c31f063a115a4bfc305060e1ca24b3c47509a924d623b847309a92166372885906f92466483863b121523ee559808f02be0de2435c5190dca21ac46dc31d070122e627c8152912f1b0c26a488586020d02440c301067d21ae372845710b20c7c1c0485982d6115a426c0111089211e1fc84d4802b228400a4843912e210a420c8a9108120fe433883e907b229441e483590ee20d2419c87f106520a64398828908b224c4c44825913e2092411c86b1045208644d8820903721bc40d480591122012342c6df0d09132e01784ca88bb223c22e47f3911a1fca3d7c0330f5d0fee02183fa87df220c1f7469b85961a6a213c487084d1fd644787f4884b11fc212442388fe108a212c3f30849108e1f9842288bb221422e401380261172004c00908b90046008845c802b265c00a4843931a0052420c99f002920fe45c8014907b266c00a4835926a0052419c967002920a648c8014904b265400a482391b60052410c9910029206e47d8014900b25fc00a47f5930a00523f9c98300291ebe440801488af115c00a43fb87f600521f7c3ef00290ff61fe8014889b113400a43f987f200521ffc3ff00291cc63d787308ee31ebc3b847618f5e1d82000c82900011de642087788f8721043e147bd908e2b72393c8470e4d1d16423874480f7211403d47858f7a1e123c7c7bd0f1d1d2e421874a803f210c00f47cb90861f2a3eec84d0fb91d5e42687568ea721343a9472d909a1cb23d4c84d0f511d5640287548e8f20143a347cf900a1f3a3acc8350eb11d4641a8750814320d405047f1906a20ca3efc83510351f3641a87cc8c37216430d451190b2144205ac85901691ade41f86b68fbb20f435b461b9042186a3acc8250c351d5e411861a8a231fc428847558fea14423a9c7f30a2111b63ee846c8ea31f7c23640b58eaa02d23a5c75701691d1e3ac80b481431d4c05047398ea2028203dc74700f51cd63a5807a803f1ce400f472d8e6a007a000c72d00011cc639880008d37187434d868096df00dc5b74b458bfe2d12519c00914651126241844896a30fdc5ba4ae589da2d420f5c48b03d528c601a8a30847f1b2c11f468589562e02265c3f9099519de1848ae4848700e412142418072090224ec47d0939104e1f884128acf120c33b44a18902159a02ac03500a9109601d8424884700ec211449b88fa126a088c0370221043e01b810e88370fe420d405f807a017a02ec03d00b9121624284a0893f121424f4123807e048a12bc04104ad0956020825484b7010412d456f891215ba20ec3f90839107e1fc841e8cff122c33f468189161a02341c48b0d0518a6245868484b3010412c442787f6109a162c2c50c512c160bd8b048e0b12243824a4d807e29325e4c66b0b2217421bfc37f00f51d3637f869305ae1bf4349819505d61d341e04bc7849a0b32393c72700012f16203843a978708f41354bc18d221a6433482eb14f92ab60568aac977f047c1a8483b8d660cb2413c85910751f56371837a8893112433b87d5108e209a5dec6fd177715842704bb982420d425dbc11b09cd2e6e4aa8b9a8eeb05b41be44bb897613020e4c07b03921d1c42287748f5b08f433585d48e9b1eb403d437f90521d321bcc37f0d7a0de25dac30116192ece28b851906f9294642c8a508977)) (q (ReplayFast.packedGroup 6 0x26c463cc493168d018e0318c53870e25ea031c8cd00c61c644f184ef18a627ac63c88ef037614cc4d885ff0926161440087f10d2e19ac4f8860317a9314e466871913c613bc2fd8c2f1362014c2038493087e1f24508880b18a531de19981ef005a31da63cc30f18520ccc115822318ef03944204c75870a25ea639c493136131c64b1838d125931be00381048ec717fc5d045b9803e1d8c4b085b904c531b62b08c6b8cd61b1c37e4c69871e23b2633c10906a531962c1868d0e05318e31885930b59318625285270985317e34b857b0e05310633486310d2529ae1dd87008b73251c18789611392232c4eb89fd12f21c4c3888333066227844f981ff005a1b6c27782df0b721b7436f812914d623b408081bb0a6602dc1a98233183e26bc029849304d21614591c8030f0529ae18788a51392303c0f7834f06a62e9c58c8b228b730c3c19883330b721bca34dc5f50cd629aa2dcc02d061e1a6c080800f017608bc2dc86c48d3718bc0ff830f181e07d411181ef0d8a27a41a783530bf60eb434d84df0bd227bc03285911882216a62eca670d25313e022813e98731b7432986f28ec7007c3b18957127a30e41c6892081b3002406c4c399182255c386870b0e1225bc4e789d506d607141d782e907ca1ed43b3877f134a014c2ff84f318711d8e627876298b716bc40988110f321fb419686b51649316626e835297f325b45fc4c57967a25a262ac4fb12e1314e27882d097cf00245f34c51806e00d409d4c4f8e1a0e64626c38d129530ee61d84e4989319ac5ff4ae581a214cc6248ae49897202c3e44c498eca28445984c478f0a1cfc61c4c458cb6194c60ac91f1829310e10885ac98730c3c137826d03fe08cc19a8353018e042409d4bfd838a06e44724b2786d60ba40e28bfd07c91d8e38687090ec6257c1c389768ec7007c3b18b27125e244c386894b0e1625640e2836b05d230e44ae85f50cd62ffc4a84c41901616b261ec2c703de095a5ffc4930d2e20e441888370e7e2ffa61cc94b12b20714187836b05d225445fe83e5075a29541a78c290666047c128802d129d2c9e386801f0ec60e1c4988a8d164e1c344ba85f517ba13bc61c8c3d12e530fe5518692987b0c3c3868c29066607fc063802d187a30ac1d68a55069e047c0f78832987b1c3442d8a1110162ccc2038968987704842b784e098731c346198c2897f72fec34b4c37900620da619c30f044608ac419811f186530d627780d10a66130a593cc2f17ba13bc3868b2717c7014c4b44b2797ba1c344b484930bfe0c3c5938973080e10fc3e48a1110160ccc0638b32964f2f743868969092617fc187887f12da166c3018b270d9e13745f183530fa208cc3c282df04d130ce1a8835318630b1c12b4c2f83fe30a2616c59b0c06170a615c6db00c92ff63dc88030f6a1f2c3b3836b17f930a61878330984f17842f282c90d01309606680dd14152a9616f863f09262a92611c4070b5d304e293852f0fb53046405882f1495302624a848f01412fee41b88030b091d8e3b188b297d719a43de4b278c06166c384830f164e17942f086c504a2094c34084b107fa187411585c297c7108426c84350d8a10045efc6ed0b812f562cd87cd0fe21a6434b862f0cce17042f087a98802108421a47638e1a0e1c45a473983fe0cc2032c6c70cd61bfa00fcbfb00ca2764466801f12c511b63e58830881f08cc135437381ae0d8c19687950e76014c58480d706c60cb43cb8795162e1f3c39d836309de01a402985ff165a09ac58881b304722f2a168c5fd080e2cca00fc38d003d0a9e06888ee803f27dc546801f00c7031c068833911de30240148186803f25ec1848363076e1c5c4fa86db18261c644f184ef0d92272c4ce88a7054e19dc19f810b046a26c42ff849305a2215c38086ff0ac619a400f80630c8a0282168c4ef06c61d8c03482d0854f0b7c4e5899d114e1e843d1879f0fe22c5c42e80690e021bfc33480a10c8a124434c85ff136101965fd806517c62582147c00917d501965fd82a7076e0192145c1a10352148a131c38d125504a60048bde80cb275c46589790e26278427786db0d921c444f9836305be0e4c47680650c5e18d432286f30d7604a450e88570cee1c0408485610a12138a094c3630ec61f1c094804d038612640348739018e01840c3412986120d8c36d8c130d92271c451899901421c0443187a5161a19dc5f7810d008e2f2c58889ae8143158c2b28a7c80d301340e1813e80cb0b7c18483630db6304c27786c9138e228c4cc8263143a215c33b833f0e021bfc08582350ac619a400f80c701aa049c094818717de1cc403084990fb6028429788010b09007e1b18677021613bc0318bef041e007a031c2df009a070c24c813f0ed2028403280631415007e1b18677021a2fbc39980470fb612442978069081e007c236426385be0c241b186db18261b244e388a31332098c06380cb01aa061c0c0806102aa30443ce87a906e60a2c14787310e522f52608c3630cee2fbc093812909321ce25eac7a10f3e217438085630aca1f6c39a8491009a070c0504263905a1d8c16f830906c61b6c60984ef0d92271c4cc8c23041e080460881c317de2dbc3cf8bd510ba098c380857b0d31308e3bd8363135e308602985ff04dd307e2ff89ae96fb2df42744c1186c604fc09c804d16dd) (ReplayFast.packedGroup 6 0x854614891294b7071452d4d6795c620542e74d658b56358e406883115c52d1e2798493020f03440dd8533168d040e0818005020d3586106832c881717ac4a689530c06181c4ad895f12a22db410a849300a613cc3cb8795162e1f3c39d813b00d210fc135840b17b1357e1a1879b027535764ab85051165356e16f8c209ab32ac42604d5790261e146104c5b81ae316a6aac4f306d635526a5c533092613b40df8d4a9aab07141748053092617fc09f87690ece1fc43da87ff0d2e0f9437d85829a4717d411e866b0686348c2e84bbd89522ef20fcc1f91aa709f414080ab00b935064aa85451a81354623885c8943f2c3450f83e49a5f17d4174866b1a5d31262fa82e906d607146244d4f948601926a6c225043e253a6a5c585186e1a62605c4f3181535263e688009a8f0dac1748c209a7b2554329865b051d2dee19a8b7b062a0c4c69e4d458b3617926a1c6c309a135062aa828e9a7f13542df86f29a7b10641fc4d3b873a0e2c4894d398fe21eda69bc395129534d650e833e9a6713dc51c4d318f82108a5a2c4070bfa2cc455885b2946b0b045a240d381a628d409f8765140e2844196801d164928d600c801b146931e618f816306f92d160fb829895cb2d1448789b10c2227ac203860b13e2164463c89f515ca17ac38c897b0cd618fc1718c3f0b552d1663c89f515ca1c644bd8b45136134be363823d07620f942e887df0f6d34b6187834e968b0ba40dc836b01a213c46838b450ece07fc3da83e507360ec44968c29129131ee18b8ac898b70da410a8c5b0d661ac451aca3506592b0e5108ac298f31c545724c5b842a316a572cae518f227d4309890f06d61c5c4bd4c7993c614cc0dd84ef01a231ec4f8860318f131ee4f184ef0bd631ec4f586111362243c33582df17f531ee4f18533037613bc0688c7a9a4f17442e7823b0e9d2b964f18533037613bc0688d2713d62b94487861318f627d2572c9e31a4e2b944f54d2b865a34a63cb8b17100604e45cc857e9a4f278c306861113ea26c45bc890e95cb2b944d8474f8e9e108a63cc9b118f227aa692c1990245348e3ef87a09a43133c2688d1f805e107266ec6af0dfd2bde5d3834f06a2094c57b46398c72337268ec11b14dd346e18c831b07f13466185830d0e4d2e2e07a8b8a9a2f1b4c2988c70841f0d8c1074cef892613c4029863b19de101c35585ab189610fa68ac6fd1a27299c3484d1190f21c644ac86d309de14c44a880530c8631c2687c94f194a2a125e6c30f027a04fc08480c706a633e411981ff04c90b7627684c918c2100c53e420f80a617dc365823d16122f341a1826d041e0b745b74d0d8c92310a685c5e50bc20b2616482548fcf1f9c09d4d09880e17f42d586b10981341e1b580d103722cb24cbcc2d132e1712682ca670d2d2a26544857c9a071c644ee4d0191d203dc66f4cff91a603dc41a4cfd91ba33ee07b880499c313bc2988ce10dd533e6187833499ef1f343f54cf586c60dac4984cf3862a0c4c41e4cf189de12640e18a7e99df13bc31d85fb00a6101c6764c71892617fc375884f10a2214c3e587f110062c4434c86910afa0b5c175866b18e133ae29886eb109e1fa44068cea99db14c424986eb087e1f2c4274ceb861e30a419981ff018e16b43588b7299d31fa440685b30b5607fc358833919cf031c2624ce589de2dca671c309076e2c345218c2a896712cc18a86c499c3213c3f484c899bf23a4072882499bb164c6214cdb831a064c2bf4cd98a72238a66bc0f701ca211266ac2b50562099a669c5930b5533463eb85950e51333e43488d914f932163de8ca9190a29f2666c7d70f86108a665c5a304a2178a651c33106720c541898ca29993202c5088411042e2cca663c315107d331633986fe998719a437f4cc191ca039407b8842997f14ec32086ea997b11f4240857c99770c5441a4cb987ea0fc42604cb788fa120c3484ca78b2a329a65acc51191e29f23ecc9bb131e226453e420184021ca402387d88403080411a826699670cfc5ec834098ff011c10b826e98c7318c63f863d0f792d6e31e86310b521f6c39884a70196131224dc6930d320ad45ad849a99632734009800900222102657c5610e0103664da80d8995b1b7436f8bf8983b32b460e41b7809a06dc09f4cad8caa196c655c9c5002600240088014983b279c4de86590026002460e4ca9877e0ef43a44ca7840a16b2652c0e5194703dc4a74ca18db21c0264fc04d038204fa646c1ff04cd2fae34c8beb09321d2229fcc8d098611a429f4c9d84ce00641364c9b81ca03dc41f4c998a4e15fa64bc037006a04f264ac47d09061a5a231c46308c21322649c3fd07fe1b12648c2d705660adc13385a90d251fde23e84810b051cbe248852f0af911a62618469098914fe39787f70a7d323e1fa83f109893236252850d0985144625285270ac61442645c18f03221c02644c48309021bf2535c6db0aca29aa5f5c6990d2612445f54c878db60ee4642c66f0dfd31fe63185b3081a1ef2570cae10b8d007e00f88f5121e31fc48645b9920216e2641c70d11ed320633385e298ff1c341c388f698e315945e54c538c7a1f5a2dcc0090026004440d4063875e30aa00fc01f0b72258c4fb806313ea1c5c62940639292258c638806313b12fee0dd853309262fea63ecc370d2d018e16f806298f7))) (q (q (ReplayFast.packedGroup 6 0x2fdc24986c718fa20b441c850d14421eec2158c530b9e165c05041ed92a6253443c870b12b21c244af8321012e254427b89570e1a252c27f88b3038a1b345018bf70926158c2b28c2f189207b4120c7f118f907b63638493038a21e44a689530f6e200442f8c530b0a1cd43a4852f0ef21ef46a086d70b2e0eb41d8892f03da1744510882d18f907b63b4823304820d540f681090d6e12e409c4d1d886a173c51087c6985f254c4a6887917ee124c2b28c2f0f6e314c5e584350f9620c463ec2e30d2d314e1d982d907c930be3e687f1086a1a5c16c8bca97ef124c2b2866b0cde19a45e580a10a5e100c2c28b4f9a9210d2501c493038a0bb4027850d0d2e19ac37d895d07ca2d3c3db840717aa256a286c839106220dc39f87cb10062fdc09f4097812e25421efc7c30c62314a04bc70d1296143438589590e12257c19086cf0bd60f7c4ae860312b6182c47a8097125e280c1748493075a30bc2c188070f0a35a46108267116608cc08d8354985f1c344a583db0a192e26022815094070ba41d983b510f225344a986fb1ae220e441788310f0a202c3e58a0300a22e241378c2f1225280e24986391b150f7e386894b0a1a0ecc1d68097125e1c2c38486cf0bd60c844af895912aa21ec43c894d12a6172c33586c7084e0f7c2b08d3309ce13844ab811b02421b0c459834f189208cc47a86110496256c0478ca10b22101c04880a10ba218c440b880b19a50f7e43d85cb084e1b1c335849307660ed42f58879129a254c1ef86fd0dae1b645018a7d1942256c30888f505d235c441b88030b061cbc0e28d1c9407071c1768c7d0b050f7e430885f10061fc42c183df0d2d1436385870d12961c2436785eb0642257c4ac887b10f225344a9850d11ea182c308895d084e25444ad866b0d8e16442498a0305da0b646508d4110c2217c40187df0fe2174434882330c6236040508401080e15f44ab85251acb12a42674d418cd6019438186d70141328624985910c7a10146b24a0392a2124c3358697105a20e441788570f762844032870307ca1ab42b085771a66280a286c097125e1c2c386894b0e121b3c4af895910f60ba4286895b0c06257421389510cd635c4416883910ae1eec3818a5b0ac22edc459450d8e1a252c384895f05d2025c497870b0d9e17ac190895910f225344a98ca11b0a19ac337866912a2124c6a083e50f6a1edc3dc87cb0fe2200c34c85850b0618f428685651b12362a6c8c6d914f93506386894b0e162564384895f06421b3c04b892f19423614337866b12a2124c17485eb1b22350255bc7d1018e2ada6c8c70d12961c2c4ac81b510f2254c0e387350f8606fc46a81c5116606b4384895f092620c43e58425086a10f4203804512ae03bc0a94d8b81422f2c20284349b0b0ba42f589590e0615844a884931ae220e441887bb0f96296c1f288b3035a046c27381510842011421e4ca185d2217c3f885eb12a2124c6a040978e161c344a587090d9e17ac190895f12b2025c2e586030c16256c4a888f509260ba4650885f1b071fc46a0c63f0d313286174895912a2124c4ad83b10d9221e44a689531a8219bc3348d830f4228743f887b10d320f9431e81b5038e02846508a7c9b0719a4174849307621b2443c894d12a6361438085650ac6362c3dd8d8314b60f9408488b3037e0d0444288d505fe244c6c7c0ed0665362e24986c90fa220e434c863d190a36263eb80510f8610945884d858cd219bc17483b10d9221e44a689530d5e1bd436c83410212360c40388390b061a640da81c70c7a29f26c1c7bb0f32296c1f288b3035a06fc0a688d5018e03b45b689129a8325644a8849307621b2434b87030dfe20b441c882f0ac21abc3568a1d0f7628441a083e5021215dc27184a91405025e384895f12ba19ac386894b07621c2c367832112b221ec4a884270926360c04b8d411a6622cc2b081c50e062a1c2c14d838cd61b2440f88190f4a217403287030d5e15841a08d738212139a04bc95712a2124c6b9866b07621b242f58879129a254c11f85d1046608f447a861112b6101c6c080650e061abc35686d70ac2139c08483410f3a1e8450e8a110f9a1ec4501843f0a5e025c0504d8190b6218442f880b0f9e1fc42d7843f0d2e07fc02282cf04f535ce1d886ab0b2201944ad886310be18443d287df03ce23d2190c70b0e1a252c384895f12b213ac3678d891b0624bc190895d0cd636044a884f309da22cc4ab8d418d921c2c2548a6f1a66042408c85610ade1c0c2a2886309a21e9407a8d7286431c2c38684eb0d9e252c4ac860312a213cc27688b312ae12a46c584d309a2361401886ef1a8200140038339064236362d086c49b1703d40778913073623526c2c4d309a2155420e40f381e6134c012814e9b071c2c27586cf12b236146bf895109e613b46c188b312ae176c08d84a906a6138c18d831903520fec2b780f30a8a13426c4c959075a0ec44978d7f1b0b21ec2138d849b0f1b6437e4d8592a2360e27584f309da34764598d1d12ad360643d84269aff13ac4a884f309da22cc4ab811b1a3a176c1aa4d7d89e62542600c499180135ee16786969af31ac42d84c258a4e14bc6124d778062106a6bac4ff116535ce442891294eb29d41f24d71892617fc34b4d6d892635b26b7c63f0d2535b627685849ad728442614d6983fe) (ReplayFast.packedGroup 6 0x369629284d095e318ec10a8af09b471aac3754da1880e316a6cfc5fb042a099a6cec5f50cda1a5a6cdc66f0cd229f26ccc5a10d01365e010802d050136560128031050135d624985f315c535ae30585e694d30b2c1e842f9812e258c17c895f0e2e0e844a542f994d20be44ab4d118c8633b267bccf7087d33b624985310da61bac427885110a61fa43f888030d2233c42c2866f0cd204bc0d982dc971318ec20385f919c204c46764a69812e258c6bf894b0da61c644ac887b09ee1b3c2f5895109262e24308860b12b62574213863b0cd61b1c51c8ae30ac229a25c4cd7f12961c644ac84f70d9e254424985eb0952025c4b186d3171222cc6ba887b11ea014c688860312ba109c33586c7147230ec2b085130dfa133c43084010f9e10fa688c8f512a212a44b186d30d0e21ec43c895b0c2a18ec63885250a72133c26888d501f2039c20e8d1b129e113c22885a30dce1b1217cc951012e258c6bf894b0e32256429886d305f2190c3754b659ad61ff217ccb89116635fc4a5871912b2025c4b186d316ca256c17c82cf092614c46ba884910a6344442b880311ea161430881ad07da0eb4032895d049e09f411383a712252d966ba809712c618ec20385f919c233ac06b891285f335fc4a5871912b2124c04b89630a621b4c17c895b0c7617e45b286ea85f335fc4a5871912b2124c04b89630a621b4c5c488b31b261bac4288d110fe223d434c86950c220be26c9c0970c86258a17cc5f30cce25742cd82f89a23025c688896297132e246b4c7191afe252a5c4c4ff0d9e046c4ac8d75012e258c4aa88790742252c38b8c4912be1b4c6b486030c16176c4a8895b11ea364c1aa863b18e20fa45c4484b8dd6212c2be4d938a4a14e429888d512ae03bc0ea84d702a6061c01280a300bd3646292853909a203bc46a4d898c0e1b3a5afc5ed0d8e19ac5af4bc98bda2f226bacd7f1ae9361616383d09aff025c1d089629aef15c43904d7592961c644ac8d77116613ac4a884ed12ae12a408d8d750d9e138c6b480f3079615bc301844f0a2610742674d77812e258c1d0894b0e3235f44ac4d7589d625644aa887b023631243678d7f084d35a627f895510f61c642138c488d3f1a7c3794d5d8836196c2388d4d8de61ae42e14d3d8b3e17142e1865b08353416249858297ef139427081a7016e048a190c70314ce35c204bc0970e12257c386894b0e16256443d832112ba2fdc2f58951084e124c682892f06be0ec447a861112b619ac171863f0d2e20b4417885710161c0c5a085611a66255a682c70b0e1a252c04b832117ee21ec21386cd12aa312408d811f11660dac1b388f5122635346144ca58ac2160a624c4e709ca2e4436181a917712fde04b870d12961b3c624892f17ee244c1b38d7498930d846ba4bf78642257438686cf12a2025c4a5830f17ee0d3c1a981a507a213fc08f82bd11660dac47a8d4d04f92fde04b870d12962fdc47a836b1ae92fde187870912be17cc275866b0e1a252c3858959048e2fdc46a84ff09ee22cc4ab82e317f52fde65283328643254404b87090e1a252c19086cd17ee35d41b3891312aa0dac1b088f5148224ba5fbc4dd09fe22cc1b5836106ce23d44978913049e2c4a5fac59b08a2194c35bcc2d0d1735dc2e04321812e1c244af870d12961c2c4ac86cf0bd6180c305895b11ea0dac1b2835f1166244c4978211154a101c4ab81ed81ea2b5a061c02f089e107204bc70912be1c344a5870b12b20c840618bf5012e07b41da8565036a1a2c35b85828d171fec40388570f761c0c34583e4812f030c04b86cd06421c2c386894b0e12257c4ac849109fe13dc459895112ae07142fc85f30bfe14bc4ad895d11ea16142cd880717ee30be3dd82e307c92fd606180970d9a0c84385870d12961c244af89590a16158c35b8bf50ffa284427b895112ae17e42f98527094a256c4ae84c10b3634f420085c097eb160c2be81c50a4e35720f6c9510186025c36683210e161c344a5870912be256424985f90be617fc4ad895d11ea166c0f686690c6a0b8c27f8bf711660714120c3e51a721a520f6c95d12b6166c4ac849310f225344a987d70f7a1f0c12084ff09ee10944598957038a2fdc5fa80a10cde0b6462981ed0f6d2fd60e2849305da013c1f287b50f721d9c3e58803027e2fd421b4bf7875a0ec4497824f06aa29c626e85e48483256c2cd887912a629c43a481c705da160c3fd8807143a215c3dd824107ca17941d683b1125e13741aa4a7192b60ecc33782d90e06217c0f6c7f10d2a18bc6168399044e244a061c0970d9a0c84385870d12961c244af8959018607b40e28d7494070ecc33782d91a0a1c0a3bcca71098107b60f686b789262542286c6d71b2107b62c187fb100e1ffc4008a1d10ae1eec3c287cb0fe207b4333866b12ba1434119824111ea0ba413383e50d3207fc1d8862f125e30a46168913042a256a286c5e30bce166c210895b12a210d427b840712ad0906119824f125e1b241d88aed067d07b62c182411001030e04b86cd06421c2c386894b0e12257c4ac8879129a254c2b084ff09ee22cc4a88957038a124c5018bf703da1004203895b0d6e25742cd85c10b8a18bc69e86f10dda1a4425785230a1a1b1402980c303e623d4114894e8d6f100c4a9894d10f21c2c4ac870912be1c344a581c51406)) (q (ReplayFast.packedGroup 6 0x276271dc3b7185538e64198717002938de26884cf01d20fe271acbdd13c538ce16182989c630c541d5833301ca235a717c93d06ba2482716c03d00820a0a715c36712dd38a631182989c4f18ec7114e258d9232a43a485650e01388e2c885ed0b592d965b2857e86530ca45b949f993f222c25e4c6c7179138864bb83671251387e4b8871713bd38764b78e1b8e2e275266cc0e519b1384e1b3897a823b01044e6892d06ba2524123824b10820c6c5d3811c898f131c7098930898f0d9c2634e1990520d9c419411d823a023a70bc0c719c10d1e18483b7068d38562c885ed0ba1384e48a835d1169047608e8350898f27e448843f587ea0fc4263468d98021a3430d4e11838a0dac6f14e0f863209441a94e0d80be0542705c0ef15852c2e2008b0a9c131624703c14d00420542702c5db084d380e70188f706ce22b2701c36506d222d2700cdff11ee0d644794dff86ca0d6c4984dfd86320fea6d0c4f10bfa3682055c27d01560a022eec24f0c1617746cc8def0d3a0a0a579c3a9073625ea060c31b069e0b2c1a980c11b322bcc3404df1849e37c45a4c31b169137c630586cf1bf6093c6f8828315d21a741278d990bca13741a98355062e0f9c534807f05f937ee127860b1ad6178c26e86c106a537e62cd8229044237de1fd85e49beb101c2fc8697105e37ce508880b166537c630586cf049e2ebc01e8def09ba0d4c1aa86c10632178c1fd82cb0046015c13e8ba70d3a0bf26f7c03d049e182c5d78d6b0bca1ae436085a306a60d3c64981a50596015c0474ded86220df25f3c8e117cd1de63bc857c9bd7182c3674de9895213d42a68d209bcf2724329865b025137964e486590ca204a26f1c05309e604fa6f0c4a30d5a32bc2914ddf8dc21b9465841fd85860b1c0fe4a9f84462a7a6eecb710dd5376e10a830701920cb26ecc4c50d6216aa6ebc5a916b61294262452b8a56158c2bf4dd5892615f2668c59319a1374e17a82ef174e023c08b83549ba3046c27c8a6e9b9f05cc0ba85849077133c2688401018e20ec2d74dcd822e05420ccc1530332053a158c2b1055a17426e5c601158136fe10a85b29b6b156c32c86f29afb07646be4daf85ee09f26c9c6790b42178a6bfc09712c135f60e5808e9ad311d420d4ca3874e0eac48988d5044e328a691cb0d047a1acc2e84d0f8cd21a52625c4931461083e19a802100b9025e625820f11ea025c4b183ab074e2354489821f044a343a625c09712c60eac1d388d51946244a5dec2cf05052b0e25484f709a1292637d857b0d2925462f68db8929b09f4141802300b921ee308822715062d5243cc4f70d9e182c2138dc48ed3070c175813d0d321fc43b44235847208d4395440b834e048a17cc401087e312c2d9420f9afe252c6b4809712c621e438c895910f62544029820f09ee255c298871712be1b4c6c98c70841f35a4107895d12a2014c6bf894b0e32256443d82f9125e0d8c04b896310f2369c367895b0e2e17ac4af8cef0c761b4c4ab8c710952149429c84d111aa031c07d840b122521ee6be8d688b9b07fc2e2420f9afe252c6da82f9125e35a41b1823d12a217dc029820f0ef60b7c13645998d96348a107c20f05f224bc11e89510bee1b2c561420f841e0be44978d6906c608f44a885f700a6172c43d84270d961acc35585cd1b5e1664136877b143a215c524459985f224bc6b485cb10f6109c4a88363047a1acc355820f0b9a36bc6e58a110b321ac436582eb05ae37341a1879f10ba25345de8956929b0be449786b3047a35a41b186cb06861e7c42e85990d56014c43c894d12a613c46af8dbf195201926e6cd6905f224bc4a6895302122dbc537895709e2035420484c49b9708f436583630f3a216c524c343021229242734daf8b321acc17c892f1ad20d8c11e85f700a61b2c04b8963129a254c27584f709f6255c4ac84931b5e1e743be87c90ffa0d0c586826d04d610fc67882af003a2dba6d7c09712c614c43558a251b261baa107c2f9125e08f44a885f70d9635fc4a5820f0baa1c5c6d7420f85f224bc6b48363047a25442fb8053103e1e1413581ff041e0bfc18083311225083e4a885f71ad20be4497836300a608f440f878504da1e944a68953161a0abc1074dc986260c544a74dc79a321d22543c701150e15fa6e2c4a909ee34cc5378bf7034e13446e1c5130add370631b8205141529de07d8a7698bb317437f4dbf819603543934dbd8d3211b421f4dbb9a320d0a6dcc0650cd631726b4cd6912a136463058b369ad322cc6b48d9111e936de2d58db1989610d26c8c4ff012e258c1d0894b1b6236446c98db58e2e257a6c8c09712c61b4c6c886ea9b6321443f88db09b23025c4b183a11296364438c89589b23025c6c889629b6718443674db18d9e36c4305895c9b631c5c38c895f12b2124c2f98d9315c536be335895e9b5728442604d69916635a44ac84ff012e258c3678d911b56256c2f5825d05f224bc04b896310f225344a983a112961c5c4af86150da61b24249863b0b961bac424884f10a2214c42b87cb101a1fc440186990d220b3c17582d70cd236bc2b280a11796101421cc43904c216ca6d7cb930b020eb46d6c1ad07d936ae04b896309fe35a44ac8d910d9e17ac301860d12ba257c2498d931b531b4c3758a6d15c536462988957095236426d3c6030d9d) (ReplayFast.packedGroup 6 0x130c2b083ad094618a42748b1b0242201411485c50d820d3c125808f0d3b0bd402b8284898f14c41938e4886bb28fc25484f70c22182c21383299a6630ec157c44f0a262b0c68f84ce825f06440978e8a832324ac1ae8946825f224c09284c70ae21c3434e8191122221cc19486c910e2245c48e86d3092613cc29886430dd62124427885110a6215c3f487f1100615f42c28cf10ac6159409784c90986102420186b1094e32146cd8d0f0c361bfc157828d0e55064643a8125098e1c3434e86430da61bac0c883ad024a131c386869d092613cc42888530fe2200c2be8585035a190c58f8a4890eb0d7443b8125098e1c3434e88930ae214c4194419186ba21dc09288930ae20644194c8791c5d06461ae893310ea24e409284c70e1a1a74369849309e6035c29886430dd63384424884f10a6100c42b87e910062dcc6308cf114fe1a9c38081911b361bfa158c5310da6124c27986c70cd617cc0328da91512216c430885f0c66190450888030fbe1fc41948cf10d2e1ac415880a0940b164442f8d810fbe399a449c89312220d8c478489386ba0da447947a789e61b4c5c4469d9d2224b21efc63b0dd5041e2638a05020e0f7c74a4021800e00846cb802f050a171415d859b04b50f7e308822506720cc40178a82820f131c502820f0d3a39e455880971126182c36784eb19b239ec3858e8709260f7c0838a3f1d090f7e72b87a68263101c24985f90f961fa4406843f086a04c41f9847f084a376463083de99b3182c36786e909f61c82558c225152d224e7468e99084e39e4107869d140a131c558893100c62184401889312921c2c72c8e871b8a06ec27984931d0a14cc2c24ab18db63a342c8820f0d3a19ac3638e99084e39e42fc8a05098e0d841db806510be1f7c70a8233112625ec3858bdd1b8a13cc2498e85080e3602502c4c7140a2ac473d84c71c623362558c4c7140a2ac466ccaa110652ac673c820f0d3a2f742638cd91d2a18fc18a83330662301453280c703fe1e9c7428b3515622cf266cc4c7062a2d52502c361073e39624cbc59b132d1a764a2836112ed083e34387170e123a6c10784c71cf62a84449869d180a0eac3d34893844a395c3d3839706620c4404b47a791a60d8446b469d906a0d8471c436d91ae0d9c468420f9d361c5438b86130d0e28fc1b689a51c9a38744e788931c561b4c0e284f3061e083c34e88450962047c1a98351049e0eb421389d30c521b1c2b08705150e3364062436d9d361c5438487170c261a1c1b68e531362384c4bd88a909e6083c18781c50d3a2104258811f06a60d4412783ad084e27c431486c70ac21c1406280c701ca23bc2998a870d5a2d921b6c71706da1e9c1d383d912291e9e1b683ad1636295408f86870d3a0e8471c469d844a30a21b6c71706da0e844b4462783420f421b6c7090e2a0db43438ad91c3d0db638b836d10b628443d38531061e0cc41998227018e2cc41d0897286db3a6c27886d30e2a1c5c30986870c4e199c74f836d000a002c007831b0962047c21384e90ac21c1438080c50d4e1b1c0638e411cd22d9466f436d8c26189c3338e9f09063a6c36987170d3a1b1c338870106da083c3d3436d8ac61b4c343836d0f4f0e84326c3a712290db619d825d06460e844b2836d1c721e9c11287bd19f2100c3268e168d3b1a1c34e420f861e083a313ce9b0da61c5c30986870dfe1b1c3138e9f0d3b0e84720420f843e091c055820e8c5312c408f84e88c4f1b1c309869d1c5a2814734830f1d42092c12386290c4e189436284b1104a3a0c67c802105093a86187827d05060d4c011821f023e2092502c3a70c261a1c1278a0504fa008c1d08915061e087c1a9811f1c713a7e6fd86ce9d3b12540e385849d371c244668717074222d274cc87f10ee0d84433428192da22fc1b0893a841f083c1404e7f86a606941a749f99cfe219a263c4c713f222d274bc02f08353a564b9836112813a4674888cc9d271b4c37e4e9186ba2522565c25b000e01745654e8f91ce03dc72d4e8d92ea0d844a14e8b926e0d7448d4e899cae1fd2743c93f06c225c2742c93d06c225ba195c5f9080e1fa44068dd906562cf2741c21f044a0ff2740c4d309a211c420e4e139c2624b273fc00b0006003470c4e7d807e01041a94e7b92920d844bd4e7992d20d8449b4e7784fa02ac17e4e75941e16ba739c96906ce246a738c27d00460a0a58dc319163539be491836712e1282614c8a089cdb093c1a94e6b86920f9c1414e2b9c562482734c92706ce25d2583c24f0bc60d3c1a98a69834a29a247dc31707860d441a7824b048e391c17a808f11f6067c583829892a31b1c335863b0bda254434983ad105a0d3c5108e6784663852732c92506ce25ca731c63b0a621a4c536ca6d0dd5398636383b30cea1bfa72fc22905092d960df853316c92546369863b12a1331e19c8333043e08946634e5d980a395c4218aa186262a8272bc0f71cad396e41080e511cd37b63708dec9cb3234c6028e55062620d467f8e57844a0ce272ac8d3180a0cc4199821f19fd2afe1138abe9ca7278c728c70913bd393e02282849c9b276438489d49c970b8c4ba4e498c76389c408880d0fda213c6ee4e479afa0fb2722ce450e2e1c344fa4e4592ee1c244bd4e438e2a1c644bb4e4193da1c5c4ba4e3f98ce04da71ec96f0e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x4743f287eb1442215c3f885d115c6163c355862f0dfa2e5c2b086291c3104760318367023a015c4bd812f159215c4263804106ba38f406b8611014617cc1278427048e092c119849309e62bd470c831b023e18a41a88705035215bc1e8845b0dbe0a641c04af58cd61b1c1148a290ba228844168ae30d2e18bc1678cd90b9128a62c786b114521712528ca510ff5015e08e806306ce04bc564857100820d7471e824f084e1c344e68056959304740318367159225cc574c70d13d52b2605184c700c62aa62fc8a498926265a024c5910bf2035c2038c8f1a3a10fc599803b08fe01241058dd6823b0474031812f098e010424984f30ae204cc051835d064e27444c788991376344208ec063025e131c27986110266028c51f811d08f6222c4c08d11136904761c884930d8e19ac1278041084e184437485710d0e1c8412586d31492091c04b88fb18f6047c1d4882280af0494097861101821c34051866b0d8e04cc02b8233023a1aac35686db0ba2025c40b88fb142230d4477411d825e131c09286110182015c12382330e1a028c33586c70266124c2b88a49023a210403f831b0c5212c42b0856f0dfa146c42f86c50fbe163c2e84a4984521a741b686c10d860d2c2e184e90c5e158468a40578c221c345a481031082015c5804103963608841f3827c80af28cc02b86c106d90306554824b05de040c011827c8147030403184c7025e15c4343889f1cd20d744e98a4913ca18440514a498f4e04c638689f0818304cc0318367098e04bc34385cb0c16093c5d78e9f01461b3c06081310bca37bc5748d988263199c02184dd06a60d5418c831705960fec0988e6b00ae2e9a098ca3f092613cc0928e6512de0f44098807f106235ec4a649978c7e358c44943278c762b8c41783271016389a099c25f098e04bc2f985f90266241c6f889e4826704bc2f586cf098e17cc031825f0d0e04940998e0312121c34487881d947e1ade1ee84dd18f621d21eec59b0bc2309c228861d0d6d04ce26385f30bd6018c09786870145040e040805d1551028e2b88125147e04cc020824f0496091c73484271382274c38680d713e21b4c05181030b8a170c200862f19c1040e1148391104a025c18d8102814728fc360836d014608a41c883ff012e040e08f8ac881470bd403f86c10d7e1a7414283ff0152028c08f86290e0a15bc06285130306040a1b6cba71772023a099c125026639a41b68229146609f436083e7069d0db638689f11aa608841c88825012e0c6c1e1834e826728fc099406384be131c097868711e2018c2f585f30bf228fc4938925049e04ce2cd8e9f146603046fc899680c70db449283dd0b221b1c33581330ba208cc09784c704be23c448f887310e2245c48e849309e615c41ae89210f4e101c650892d140a1c3448a81c500c6025c18b86e107c60d3c73f83ad011e019438180910dae028416c8697105e3294405862f168104ce1ee866b06da249409784c704be23c44398871122e247424984f30ae2207451087cf100620b457186970c7618c431e892d06ba2484203843f009e04cc3868d05122a0b6405043e3862e092c1e6834e87bb0db4492812f098e097c4788871122e247424984f3124e182c74f8a3f0cce24843d381310ffe20c442e86970d222a3416c83dd05da0f8c318863d014231921b6c12f04be23c430884c7092613cc3438a3f1242292436886d30db62a34496809707ae07141b68af51cd219ac6528c7c99b300941424ca5906e200c2c28b1f8a4a1bca1b6c1c507ae124c279862f0de2311425782e31a961a641b6883702ce200c65285229493097c4788611147e2484263849309e62924546892d07ae071466c8b1f0de21bb462284af05c6352c34c836d106e200c2c185610a46059c67bc387012d2c7e0e283d7098e124c279812f0d0e2bd47348ae3163e20b42c288570a4a018c04b8cdf8dc21bca57acdb30c222bd266cc12f04be23c43088a3f1242292454683d71b661a1c3178cd91cd22bd61278dfb0b362bd451980c11bed336612f88f10c2228fc4908a49151a131c249866b05c61a5c416885707b2019258fc66b0ff6200442b87f100ca0f7434b4a4990e2245c48e84c7145713cc688425f84be0da41b589150e1a190c496425f86d20dac48a825f0e1a24b44388917123a131c2ff84f3147e33b4490425f945629241b484c700a613cc09786cd163e369c49287a7124212a412f4c71899e134401780b707fd2c7e369891f10e6097424985710d0e185449384270d8e19ac624811f163e1afc2da84e1187615842898a89099e14c44904b1f90e2124c58f84a91242190c68b4b8999ee130258fc6d310e615c436284e118760c642b0851308ae2a2429889210832133a515ca4906d221cc09785710d761b3412f842709c2146c61d425f8da6131c2ff836900a6124c2798da7124a1e9c31d892104be36f434c8401105e133c17cca251455097e31d86d310e217fc249825f18e2149417c84ce94930da41b58a8c898f131c5244ab1869e2a0e36184e0949323f41b4891a898f04bc739891b098e24ce38689b09127086c31f8e2290f30e3404b44c79be2131a43ac391012d1cae1f38354898f15c4444835d134a035c27784271356131c4d486110c8619ac363853109de1b4c44489a319c21bac2008849109e215c3f48e9300ca) (ReplayFast.packedGroup 6 0x2a9264ac35f1a5d32162fc8cee98170dac60542ad87e60ab2332c60b1d3d02d606580b482d7002c0b5465f8cbe1144332474d99121d325e0cc8919091a3665b8bc087eb11f434642dd87ea0b7224dcc9509351da624c87688a7f120429f4cb3890233325ffc5ff17fd08061b18200994b0d8c659437386020dca0fcc1f503f132462fd8c9097f713c45fd4aa58bfe2a924b0c03512c1328e3538de098131204604441f9aba107a650c4831b35300623e8c00846b00e411a4c9f8d96348a34dc6c70d35287e1af8a1e8143120405042ad89020ab2638c6bf18e1326e1d08e3095e317d45784c7d800e34f25e5c8df199d2dde12e801e955739f45554b6d86d2376a5a9c6051bf12d4616b8d9c96830e546514b2f86b62db205ac30d016905ae372816a8bdf17bc5a043478d920d1a083c125020d2c562cd8b5296170e8469b45118db21442581c03b17952c067218e1e80af015c4864af58caa372a570c0fb19ad2b260768c9a851f25541474129939204a2554c0411c0929e63718dde94570c446e444278086109a502c1f704ad27e609e8a3704c925860268960931f0d8409d8c9f12c3011c6e348998f0a099a447c827101121660788225066920766d587c88fe7301c09e47ab818e29e23d4c4930be610d23a7cb1502711d2e1678e4e8d1f15042a580128d1b1a3c346472b8f6a0f9234ec4a913ad0f062c885ef0b590ac61e2838103e20a6212fc30f06660d4c063872a82d705ac18f800f000a116c42c8e33070104be3438125025e012402b890d05620d9c4bc88a513920f044f4874f12c20f0c18b825f17722c6c1a7835111f60f8c4f7808f0466042408f88ed107a06ec067801704521a742f589af09e61d2c3d483a913ed1ea6370837d16061bca3a5c4930cd61b1c4e388a30c5e2b8c4168831106e288440185d11a0a14ac29b85850d661ac42b08b510a7214cc3a589f713ae05543428de68f4f0c6c41e474f871a0ac212fc9c9114a093c2cd860504be2d2406085e3107a37e43408d950c3a1722263c0d70857101c26243c1935e17e4249836712f2265c4f7824f071a2584195c3c3062e0d3a193cd130e0504ce33585ed1126265c404880d093228844188b5f02661d3a158c04912550ab62b18ccc84bf2c6c11080ab174d04ce31f82d50d25028e20c85c715c216742a285550011018e3028d4480af0da44954049825e1a1c09284c704be018c0248e0300ae04cc386890f01462424301881d1b4d028e02b886f0ae2172c21380a3120613dc254821d9a6608742898c3a843b28fc27b84a91a6630ec267851b0b6a106408ecd1b1479028e0928e030e1a243c47c886d11fe28aa02bc1251c06124c48385f901460c9c02b40a3920e049470188f910da23fc051852500ae040e2fc849309e61b4c31d86eb1096213c42888530aca1f2c3f888030d221614334866f0386362a051c907014604940818e02818713dc25480c30f52133a081c9070bf2124c2798571147e13dc25480c30e1a133c210890f080210d431d87c910162c2a061c4f709522b0c61d80c3099d028e0928e0312061e9c02bc70d121d0126051805700c6131c0978571023a040c10e804909ee0d7409bc03f111e010c0428b90809317cc2498049132e2742024c0390be619ac363849309e60cec06b832b191e0ac42c88ca1080e01245988a05098a347457186970d5a129c23f8631055a1bf460980a10aca15dc3b0804f022210fc60381368563035c19d89bb15921ab457484f301ae323c63080390be619ac3638367092614c41588ced0c66190454482b30f7a15943d5839107810cae2f9866b092613cc3f587cd14261fc45718697059e0cac386864313d50cae2c8840708550876081811d0072131c2f9866b0d8e015c0318367092613cc0978571024a27e44b2896b1cca0c9c2c8897b06ba25bc06b8407140a0874167804915c618bc19587eb0f9a284c215c43f16ee16ba195c4071662131429286ad0de6019435e8b2e809320bc4188a1110161f2c024832a843b035c34b8df5105e20c410e820b1422375c1954103898e17cc335805700c60d9c249812f0c2228fc5a481a9020625bc06b87f3059e1a5c21583ad16360d3c70c86c114651fce13e8e7104423862215c5f30cd61b1c279882d107220bc51088570e7e284437f870318561aac35680970b9e130c2628317085615dc71f472b821204da0d4c03f0e5621fa08ec4c70be6015c031812f035222643088a3f16920474081803f0e571cac716411d825e015c2638063035222645a48611147e17cc1b3849309e615c4343872112de035c57a8e19044234f2081c6110e1a040c08e86c107fe0d3c3d7c3e71ce1047630884f3146604741f787f30f5e2114420862f19d922662f9836709e631f45548b01131e22644dd8973147e1c344e88d1113d531f633586c7007e21fc44d835518f638541d68097103221746154b018be60d9c55485cb084e15c44b9835d0cd61b1c4e880d71592128c35686b10ba2206442e86fd0ac21b342704ac999ca2ba20d4c4c70be619ac3638057092604bc3f287eb1442215c3f88e150baa174457186970842163c355862f059e1bf437f8561075a2c6c1a783550d860c6c01f84e1023a20843668e70823b184451983f90b81015e2638493025e08cc020824f048e109c05186c70cd617cc564861100ae)) (q (ReplayFast.packedGroup 6 0xe844e64e4b92da114c22a844b07320e7c48f8c7317cd2c16188808d011611541bd837d05322c140f8833698e70c446c74c3f838e1cca5cfc23d0679264618489909497014c4d149c581f62b5a3fac45308aa112c1d383ab123e2f9c56b8c29153e1fd20fcc45308aa112c1d581f906660cc45f387f5805a30143fa48db901617ba39bc487011a122c2f08baf0b4609521bac531157617ba15fc35b17690aae69989b483fb0e744b641fb890e122c5cf4133938a07f44e6813303f507f60fe89c4848b0d4c05b87f483fb1c244e441fb874225b20fcc3a7153e247a085c30d02160d0a099c717139101be15f806f03f204cc386896c82672a84006870d122a25944b5887d12ea1c2c4b8831d0d0e19ac099824707c6395458d824501220eb44b985ed112607ec4cb880905aa292a099c70d12ea19ac370870b12e22a8448a896512d621f4343893103fa0dd422f855b0de6196c4b985ed112607ec4cb880905ca0b54249885702660efc6a041fd92ea19ac4b2896b10fa1b8418e86870b4a0a5c46d837b02be0eb439b83d30c5a0aac0fe862f0ca607fc4b98e230bda07ec404899705ca292e42b8e6483f301bc15f83d70dc22a8418e868703f21bcc2ad8a4b06ea169414b862d0e6e0dea567c59f1cd507e638581f91542292e1cc891e8e6f0b2c34141f98d0e0f5c0fc83750ca60c7437085a50d8a18bc52541f98dc22a8418e855b0e161bcc317865b08e6292c3628737099e1b3428281f894972a8425487378e6e0e64492498d84662c3a39bc3d70e6e19ac17185ed0d2620bc40581fb124217bc48d4737924e392c4e989dd1356086c33fcb3d0bf2124c39b43758dc20c7400981670a920e0437981f70526091433041fb8c7e0dd2037caa1125a273415f89f1133a229c18e800d00de163c35c859f03f616944f5837b0702224c2f683ad02ce20240098a2110ae117c525897b07862acc4a480910e3219ac0328703047e278c36b80a080df19fc037897a8cff2a84237c39912590dd644985ed187d091611086111ced01be4e68e73057e27c44ce89cb114e1a1c00688fb1542252449686cb0e32278c3358e67131a0b3c17282d5048a0eb455983e900de0dd45678d410dfe20b424886ab1442265c2e889eb0466088430880aa86eb217c3f88c7315c501be003800f14f20dd4037818302fe155c2378ba50209091618e800d1c8e0914149837b059a1b8c33f4e678be626c24c6c66b154224b473989cd063a1a1c0068693105e202c44989eb044218442e285c30e3211cc33189e308b61f544c683ad156602447334e738c5e18fc4f58e6b84422982733c66b0d9626744e588a7000e1a4c62e882d105e1aac51088571016173c11f8d411126108422f89eb1a660884308841b0b892b3e4e6831d001a0b3c172871913c6399c5678e469ccf26744e588a7075a2b8c732c4911a81292e449880d106217b431f82e3149514562d1831d0dc21b14370831d03d6145272ace7f07c6023a15fc687057d394e59e85f9101a20c42498690857f168c124860b0bca178c18e86cf09fe136436286e31c3e0afc040894c8a2b168c18e86bb0de614542ad8013052e236c316867d06f6057c1e94e4f8d2619ac4f74c119822388a726c407135539264f28215124d0d162fd82170822372a19ec3450d520cf271fc7bb14b538ce02984f104da28dc09d4e3186b6251a717c525157537fe6ff891506be2442716c6b30d4a0cfa5ddca2110ae2d7c63584211775387e371868097332e6438042bf857e1a0270ecda112d1386606b88ca98bf1ed44188c5f07c9385e42b86d300c9381649482e911e137ee30a86ce9bf330842498bd09bef22bc494891b184223c26f7c6871bae17e44834de1925201944934ddf91ee0e744874ddd9bba377c4f285f513cd377e2f885fb13d93776483890b0bda24226edc4cf02f6134a6ebcdd70bf617fc4d44dd793ce17f44d64dcb8c7616ca6e4ca99066d2dfe0288b7e814b06040c280a500e526461db89909b8f0c441994a7b88a229ea6d5c0d70985332606a8cc89b2b032c60c4d7b85d60b5c05046898d1219bc2c2857d038602822a1c1710a8624f453280fb1b2a0ccc1888cbb125e00c444b85591af5150e0b88c050a860ccc72a8cff11e62a7c6d5893f0e32251a2a1c171180a36546918311065e32ec01482251b8e24fc0ed818702fe150c0b7808900fe068417d83ec9b8f05c46028d9519760894479822b1b57348c4a28d9d928224dc6cdc4071549365619c8331062633fa6c5c29711b5360629884c89af70e544a44cbb862632ea6b1c701056e1bf26aec3c5052a0dea6a5c78504dd34f65088a251bb934be5088b6891b71b8c46d4d238e2e251a638c6e502ce0df23eac6230fa92ec60ec806d030d2e562588bb0947b038c0eb8b9482230dfc3af811087070c5c2548a6f1a6630ec01f87050dca28f4289838303f631c268fc21304061ca268ec6570c9e32c268bcc051542395c4204d1396862cf2688c5910d9208f42f885d3103e20643d2885d1a1f2bb458649958bfa26523cdc13d0f360d12677c4a914722fdc0d38e81000a048a676c7ef102639d42624c818466320266cc1670309335e0b38988999f1afc2e04ccd80b6052a5e0c6c91781126e01c849a8ed301343b4453f991e14fa659c3f3196507e600381f89867089c6194aa58422) (ReplayFast.packedGroup 6 0x268c38c89da939b035c1b486a9139a35823f3c05306d214c41c887e6939b15c406b8b0513461a9c3cb87ed19ca1c344e689ea960b2b2c4d183990d8e25d44b78b051c3a25ca582cb0517ba29c25a1c4af19ad2c16301859b12de035c34383690d4e1aa4277896907ba014c2108b1105031f443e4879914220a02565c9a307322a8e1d38e4494e30e9c4bd47e78fce35fc0848c7a946329c41a949cd842a0da435386a901ae368419689b1134e1e5c3f68ce49277279c49d89ac9347268c4eb49c18d4a27024e4c5fb0b59268e1d389f701ae1b1c4f783690d4e1aa4106832d0f2e27243f682df134627cc4f489af15ea13c42008b24939308341d389f70d8e27bc1b486a70f2e1e543f6873b134627a44d784f118422c944f9840115e9270631f85fb188526f606380d7117d26e65a18d46936b0e146bf49a39b4226ba4c0c3171afd25b65f089f692ab0e6c476494d8736237249dcda113a91f9e35380d709e21f9c6d5491f87362392480c45b0a8a1152470c4d1005e346a45fcac313a51e4e0e286a71b561fbc3f487bb0ffe1e4a3fac949127a156446947938afe1be41f245578f260cb2245c9d711da15644fb44898e1226b2243c5630aca02845e588a70ab2224222ac9d911de155c2a38cb088972b0c4ec42fd8e7e1eec1a9834f02120eb409e83e5008a2ef2158c31706a50a06592832d080217320fdc9ef0c2627b2024c04913921b1c36489c1056224ea024c049139107e61878b548267182c53940498266112c4e681f9090e122469989b5009213fc6d986cf13461c2c4de85eb0c1626e44e084930cd6023631f80838bde2a8c34840498896273438589b9117e121c2448d33136a04cc480896d03f2268c0fd85cb0cd617cc0418629011a01241718bfb11c22a84744408d8896273438589b9134622fc0998493038a07e4046845505c6096c1d687f5075e2c6c4aa829901170c5c1bd40838266112c4e6870b137207e44d18493117e24044b681c5011a020c49d82810762022c73386cd04b60b3c565894c84b734e41f2408b920207e40998687090e02340458083091213a427081230d9a0014007805d04b60bf414141fb8266124c45f8487091234cc4da84ef120225b40e281f9091627040fd82b11ad6182c4de893b050208cc2f084070bf20ec435f84e902120cf43cd87a10f46287402787cd10061ec421a8d0518a61594581490188961c344e6488b9016224a3fac44b139a1b841d789548e6f00c420e4641803228c22dec2251abd112e4e483a112da399424384891a6626d42258133134611ee3218453892617cc2988da886eb18ec1ba444b83f20e844b681331302222c243847b091227040fd860b137a1b3c38c89b91a6613fc4da88bf134614c408142bf89fe36ca0fcc1f912010ac60fc8901049e182c5d7426b89fe139a0fcc1f9139105d6158837c82e705d40b9857e840718bc15441fd81da2b5a0fcc25d090e02340458489091607e448f8453127607f44e6870d12da0f4c62f89c10e6e1b341c28d7f0dc239ac1bd81f70b7907f60fc891f03fa080c4e0825d08a61cdc4d181fb137a07e448f82150d9a17ac49d830106b6112c36482bf0c8209ac1a1804500a61e7445f8a0703aa054c0638b2e8c83114c12e820313821cdc36684870912122c11985bd8bd21afc27042bf890e12246b9420388a624ec0fc891f02661b4c1018d4f057d080e582882d0fea04cc0fc891f08a624ec1ad866b0da608f436585f50b7a26e4180898111160ef41df8203068616643cf859710ba31ac2b18c0115c61a5c3208d7a84070eb44b685bd137207e448f845312760d6c243848902122dec45f820309cd2dee2de89b9089604cc0ea83ed059e35c44d14b058266114c49d823d0d9616f44dc81f9123e0c041ad84870912287470b83430212139c27f8203117d1fd6229893b03f2317c48f45bd83f216f448f445383f2247c22989b90b7b1c2c38c81fd1399114e0fc891f08a625b438683a71399114e22988bf090e122469989b503f2247c06b81331aaa268a121cd9f194e090a229c487091213fc5db444b83f2247c225845308aa2f9c2de83a9139916f6225845308aa2f9c0fc891f0e1a0e6c4b642ab81ea14145398b7b0b7a088c1158245895a0ff20fcc1f912da395412e808d055607ec3fa830f18522a7c199822b04891fd609982ab03f627042fa870b137207e44b682e9011a022c49d83d306be0ec46718d7f1c961b8458288bf0de607143178c950d5636e2155c70b137204cc2438489137a268c6cd82aa848b095c12241f983f224ec38689cd04ba30a456b802d0fea0e541178d7f03de0caa0fcc1f91382268c0fd89bd0e3226e438689cd0266114c22a844b07560e546cd8be71afe26d4739c3110f0107e6364870d139a04cc2fa866b047a0b7c32183950d2635fc4168311144207e470a89bc9abf03c419c4b6f880e18ec2608ae70dd5292e0768338840724ec1de8a4b127604cc364830109d62604445848708f6122469989b51346035c1b98da10426080c4de81fb138219ac11e8d5f16de0bac0e18bfe84d70d0c540826a9cd7121c046848b0d820c7412a85e883ef07dc12a4e67890e022c2448e669a7334e434b41fb8c0607ea62fc3b102660d9417485f50cd60e7415f89cd0f3e1c2c42e8c5f1371399e27384b10245399638c89b89cab))) (q (q (ReplayFast.packedGroup 6 0xe4472240c1849e2d2439080c11b321a042f28a3109ba0c641aa87af08b118c61ae80c3074e243a1aec0d30dd20d743188e450d5324044da4631824a034c1ae860b049e13dc38684eb06461a9c354863101ae19945a4866711f224046bf838512e225cc4b4812f0bf2101c24984c70fde1fac3cc87cd0fe20cb421f869703fe1d2a480c24f16921994305831707c6177451846318c16093c2758125064638ac4d98891130e25bc4e78665169207144d28667092623e44e885f91202201c41c8d050d2e1a442b1856505b20bb431e863114f9240617e8385130123e62cd8b531466354a1aec0c30732320a069c6c901a60d7438c89310b731c2c1ce894886bb1b241ae80d3127a035c35386a3127e16e44a4886d8a6233943f4839d109e24c43758d230c8625122dcc6c901a6155e3868399126104c6017802b0309034e36380d302621c2c4f887190d8e0e744ba41318d8e034c09889ed0e1227c41ce8e408263012436380d313ba0c8c097835d13a613bc06b80c30aae1a9c35286cf0bd626ac2138407098e31243f787eb02121cfc5098b390b5625d431d813081a7034c06185b88f2713bc2ebc4f1134d034e069870b018637ac06987191bbd034e061835d0d4e1a8c6f588ff1206241427785d70a4a034c47b870d1b4e243c4838b6f11f9034e27786a71b561fa43ff87ef0e7e1eec191812f01ae030c35481c518a62ce43c980d3027e161466d82ed1895175e0618deb120a0d7448184ef0d0e1a9c35286cf0bd6121c30189cd098e101c3f58a130b562464487870d156e23f437084ef0d4e1a944838def098e101c3f58a13170e16aa1aec35d01861b1c2eb890903f61b3a2ebc0c306ba16e66f5890b0e121c5c6ef435d8d8e1b2406185d706ba12a42dc84271a66144c2c38c3a8b730d740618deb0b721c642a788f70736233a2dccdeb0d8e030c480835d142a149425480c30d8e23fc47c886d120a040c48785590a8a155446785b90dba16843628317071e23d21aec6c70d92030c1ae85d79286285c479435d8d8e0d7438c85d712ea1c2c1ce89f08baf0d7438c80c30e16175a50bc60b147d175e367860b1bbd0d7636380c30bae24242138a6f007e0d722ebc6c701862b0c25484cf005e24043438a170b4e10742278c3b0086346c21085f908021a9451f860b0bae241436284f3092636dc48c890f0e1a1b8455bc8f7070a23d250bc0c3142b28fc4e6c60b0c06241a480c9ab090e28fa2abc9091b662792243c60b11f904762fe89ae81870e9c061811d13e60e644bc82818e2227da08ec3a7064604740618aeb050212d41b486a9135e121c27a89e11202122c06785570ed924063638281018626bc24384f513c2124c275825d023a1a1c30b805313ee27a42fd832315d612d434e89ef06d21a9435489010b5e16b4200862f09aa1bcc06386b90dba0cb4613879708421f3c5f449018d52204c40887990f9e0cb421f80c708022e32243c281018626bc4fb811d13d217ec1918aeb096a1a741b486a9090e1494245854d019e278419684f3037634a2243c6a50d52133c48084d081870a041cc86c70186121c50a8e410d92273438b8944942b1b1c4ba89770c0e28fa4dec4f709521a943548ac3099e240606384011429121e061811d06d2097436383230d4a1a8c34384871c9227946ee8a170c7626f471785ac890f0da41cc8281023a030c480825d0d921a943518ab71bde2b2c4a08215090d2b2e1b48281023a030c1cc8901139b1c644e64ab78e321b2449b89cd947e0e0c5bd49018d4a1a8c4b982150bf6121e50b863b018e16b47178ac281870e6472283990186115438c8e3488ab2f6c4bd40c3824a1b241cc82811266014c08e84b506d215c4279849301862adc22a8dc50fea1084067876d180e2fa222ac28104ba0e6436389cd1266014c27980c306d204742498ab709ee28fc2b88def0e1a27ac10a83831afe0e3c4ce84a90a4a124c2798571096a1a944808455187618642108be90fa21f243e5878510161ffc61085af0afa0bac16b8405090d0e0e27b832b0786176c1c14ab784ba37bc35484f7158635940638401087e1f443cc832d042a2ba2061c6c904ba0e641408933092613cc2b8811d1bde0da4354893112e625ec25484f7042a030c292855911ae033c0dd8d2a81871aa40618ab7158527360988974926724cc4b449a38dba1b7c094411d823a22fe1c68d7e823b1b1c08e89ef0b360a0425a869d0d92251c18b86c50dc21f9e1d389f6823b0a041cc86c7023a103c4ba411d850212d436387e713461c6420784a909ee28fc2138a6f1a6630ec01f851b0a260ea445f84cf11d203e42da811c93471b1c3648281081e250a3f3c131081f180c51f42818d921b1c4d18b050502250c4e98d0313561f9c0984281960a268c3648281127a2b2c1cc8369134a014c2ff89cd13a238f410a86a50c7616b41c888131afe1e14207832a939b0a044d18acb0d0e1b2449e8b050732180c6d383dd175e38f2140c369139a268c2cd8603177a13bc1408acb160a1a1c36483dd08421c345f4893713620e446d38d7f09ba31ea140c0d70d4e1aa41404bbd93462c1438c86c913462c144e6860315961a1c1ee8399127e369c71a8baf89ba31ec5bdc3911afd27364e68b7a942f1a9435482150bf618ec50b832c96f72c144d18b7b1b421c644d34b7b960a) (ReplayFast.packedGroup 6 0xc3c08d8b1306a20b1c12b81ef06613a9e27f897898630c5c1588c3106a13a9627f890c9d4723b428288e29d430e6c27f88ec940b0c5c1bd834f05830b045024e9f8e4e15943a44e9b87b615fa74cc6f30caa1c8a5d5c6db17553a561cc8e8d873e2342745c5490301399e73383349d13038c0788c929d0f08ac4204e8581d620a273cc56f09d10b46203880b142208541684c2587322fce1d0892c929f0e645f94595929e20a2038c071030d0b462d784bb05a2164c2ca8c248977101c4058a1109762cc273bc1b50afd21b669d886d125939d657a8655083600c458a41438226050c738ce35066939ae73284ff061e046c58982511c920cca733c07f0336052c02fc02300bd392607180f110790f7630183dc828f051c7244e6589fe24ac27f85569cab1aec2578e4b9bca1bca724c1d314e1391e258811f018a1c143144e35843e089441e4d8d8d9e181c390438395420ccc1c183309a7f1b746c64d399a7e30e469c4e2f81f62b4a5ffca9f1b362312562c11f158a2d2237bc1c5018223c41b589291c0a2c9c37b8bfe9c5703a407e8c929c3b058c06240638d82093c55680629c2f00bc2e24e0b960610d26fec02f0b8d36c63178bd299df093c1aa47d388321f4a207c24f15d10e0e016883c818303041c188cb081e1b244a38dfb117d27360ee81cd011d2466364894490eb1b244a44383881e030438c838309b233bc58246b78d8e27c21c1c0c1081e1c3438b87190d6e0e0c27f84f7119224644664383881e03043868717070623244fa86c9128a37ec43a4919918a230c46089cd11750e0e38c870d01821adc6d88391012e0e0c46186c91bf624fa1c1c7190e1a030435b8db10722025c367860b0bd60e0c6fd86c9123135ce0a98abb89a6009474049198d4625046b988f30c762aec48c4dfb823631ea1c1c7190b12231445d8383139a23026d8c6cf0c1617ac060890f119a27ac4f189b10d920854249894901e6046c4ec8acb184613b420384211b611ade060870d0e2e180c6d384ff147e162435b88cc8c9f195c3278128980f301c4764ddf8452088441e4dd389f22b526d5c6031a8936a60e9814b1b3f03ac6ccc0e1107935f6452835306aa1aa43d349cd89da27322dcc2e91ae1103e20785b90d92251a2dccb050182162427f8deb0b711fd6353840709da13022dccb05137a1fd436485b8960b1b1c3648942937b1b2449847f59c021b2447989bd0d9224fc35385eb0c06181c4a08945126e08541ce82e909260e6c4a487f509da101c6118811101a1fb4418838509821a645828096937b030459b85888feb24f43fa89bc9ae714942988539127a382c46945898d9222c2207c0c1081e162446589790d8e27bc127811b056226d2556c60514651aa602c8e07029e2ab4016827a8b1303042c488b50d8e36444ba45899ae61aa413bc5071bd6046c3678427167e139c3618589161e09dc0a84d738d5213fc08d8acb1ac31b3c6a7c60b084d1aa606084d90d5203046f584d898471a946114d398dbe2e42695c39d13ed348e1d78d7e881f103c2ab4c238bfa308a63acb0f0bb62cfa207c40f11f103ce08d80f3147d103e385840e958b176c565440f8182348c20787210c0e030459b8ac51169103e0608709081e31d426c84ff1bf534a647b8e3d1c6a39144b48d9b12e531d663a84ff02361b3c56585db056221e2079c4a91ba203cc2ed8bdb161d31d60608c74881f1c24060840f1a471364677c4ff19af046c2138aca89b31b1c463440f9b4e103c27f859b0c06369c06088b5070a22cc370831707ba13643624c9597222b0263ac3991169317e2ad8cde94731e9c5df883c8a83150451c4c4998920e6c1c288d4989725bc1ce89d8929f0e144a74c4992960e3c46b4c078a92156c09448fb91f601041954be98ca6171a5f3c6c1049e17947388bda97c32fdc2694063849e2f6c0314bdd89621b125edc31b1bf928e62a584f50d1e002400883fb14712ef627a8b911ac92ebe2008ac091c3153425484f50d8a23846b24ba78022002400988429723106420a845d0022004c1fc49198d4a24625c3c59f0d8903fe05b80fe8f4f0c643d34b53807e010c2724b39936227ac6d089d8961700fc0208354960b18bc2928cde84ab07bc12a4af78aaa2fe2579c4a919de139228ac12d086d102e20584e08093012428a4aa780922a9a347c0490d1d2bae0248e46814701240514ae98092374a47dc04911f50db6024836c959701246244ac7809235f255bc04915ed002602480088023012400840138092004a559c049174d2ab60248aac955701245634a7180922aaa520c04917210bce02482f2839f01240e74a1780922aca50ac0491481023e024808e939b1a9c351853116dd260616b8b029233085431d85ac91f30e64538486d9afe2c2c63a47af95e623bc1ce88d689af100426b474b875a1c0a318c60511f1030e19588be818322fc06086c9128e1b1c4f780c3121a093c1958557873225e21aec4cf005e1342069c5450aaa04a2060c6c90182034c1ae894881a71b2406080d309ee24f406b84fb127e1a9c351886c86bb030436485568353284c2d540c181861b1c060890906ba06a44f8435d80921b1c1ce83a9072225d44748d7f062e39f447d41a98d8e0304386839912e9030606984fb0c62093c305835d01a6049433289011afe0e140d480c10d0e)) (q (ReplayFast.packedGroup 6 0x124c6098dd50ff61ffc42b87cb0e0210d4201850c8ce32ed4335879f10ba1c0a2b3c04b0286159c46945d38bf60b4420384930f9220bc21f8697086a0144337866b1605159e0a18566848717ec31f88930485159e1cc8911085f03b41998177862233da0aec3a11291012e0258978812b14cc06d842f09861dbc39a84a7037a05742c2809502ed11ae66e833e80970e7c02588ec88933794391404b80962432170c1c705c20f92025c04b04c30e844fb404b82863aac76089d71ce203b4033812514ea27a42b3804b0b9626bc4518999138e0c8c1d884ed0bfa101c224879d0f4228743cf80010e761f343d8885d0aee15d466a83e504c210fa224c4070bfa13b42b088a313320c8c1d88b9d066e07fc64684070bfa13b42b283b105b611243d9877d0f920f9413381c70af608e4705404b8aca158c2b089e913ae228c4cc83b113de08f42f8859100961d743ce87a110161f7c2e885d30ce2108433a85ad0b5e11ac659475d8b2217c411e8b0d173e0c34084810f09ce1d742108d190ba6288c687404b8096109c33ac1ff16d1159e4f481431d56275c4518999138e03b40928675135e0ec44518999064613b42fe84070ace1e743cf880b0002217429287011056327636d8d7e8acf101c2fe84ed114626641918567191b216c40580010a4a3874415ce2d1caa1c8a2b3c4070bfa13b41d888a3138e1c0457687030d561ab436d86d7067e35fc11c831119da1eec16d8d9b07ca159c058882a8ceb0ec411e85f10b2232746888809191a108c3e087c51a1e346458687a10fbe174433a80b1143f0b6c50f4d0f842e343a646c5f106460ec4276804b0bde07fc31783371b920bfc2928b0d00021e7253ace1d01da29d41888eb1066d2e7617f86c3173a0d0261fc223045620925b4ca83066d29d60708c8c80cf13e40334a5f85d229d4682406789fe019a3adc3110dc23a24199406793c2019c753443386221b84199833106f6038c07881f1106510be06d8b690986129c68f406780ce3a921bfc6db16ca025c0638dc680cf13fc03340b1836a30fa033c75b00ce27dc1d188ec80cf1d6c4768ec31d82050c7558723135e06fc4eb8533076213ac0928ec90f621ecc3da87b90efe200c52f85851d3a159450889af13ae14cc16d8067016227a42fe8211097502c64d789d71332271c32a80b11d6a10bc2198b15098207fc253823504c902c632a88a5114626644e3837f13de2c5473a81ff044608ac2268267016208d2764c1bf1d8f0b6c1f24ec5806e00e419e4ec392aa24aa760c143128d3afe249868c9d7b3a6461c86bb0dbe2e4426a4ebb8056107275cc0ed06660c444acc38712b11d6e27f875a9a17180c6854eb7921a3aae4bc835f128d1d6e3ad8978991b0c7c646475b8eb603b47558332991b0454646495786660c441c389569d0f0ce454f8c051d0d1d6e738897881bf10845bf81c88003101c50884bb166213041028217094e00043ad80de9d6b27bc745c5f7135d17860b38e8a859317942f081ef05913ace11588429c5b0c443af83370b1e07fc2d7475f8622294a1bfca21143a0ec411e8b0d193a2e7c64f830b061a064c33a810f0eba1d7c1bf872683531fac35581a89a17166c68585e5000e07bc4cf4449880e202c1088d9b0c7212ec2d7852f0a4e1aac71684490dfd3a7e604843488f3061c379847900e5343e20885ae99ab15942b18407101616bc25d86ab0b2614bc2bb86ff0f7a0f9466a82e70e91112611c8448993b287442b8d0e961308ac111881a925f0ec41d7892e809717dc4e389991146275c4f48947080e16442d788091026287451088570f0a2c3464f8b0906160c3457686750096014474f437f86fe0b9c64e4eb18456088c41e4eab862238761c38d7e991b12c470e4a1f847a0f9450f87b505fe1dfc64683369d033a0401884d2811b124c0464b83861e09145c18e6a848b016401e80f5066a087c11382451d0139ae07a814f066a216401f821f1d060fe42694cd79442215c2e886ab18d52e0e0718113029d2c2e0778b82958b00fc0208085010e2c2c15883d08287050c66b8ac495a316743164ac595a22b144b84ad182862b4466bceaf19ad2b465628ad11ccb23e448a4ad19d56050c7328ac512de3aac0a186cf0dd2391466b8da712e62b444b44e6581e63992657c2e912a12b4620384ed092617ac08d8eb108422aa421a835506a60ac43e383ad0d86025c42b84e30db632ba562c1431d56335c367814302362b147588e6b1552381c1aa82b103362b441e84eb182362b2a755ceab12f12bde2a28af69d5f0c3c08d80a91596383c756c0e301e20fea755ca71028627bc7388ea1861e046c0548e0f1c9139c61cc892a9cd7046c5658e0f07f529c62e5814319ad02a608d814f029a02a45384e658236109c5374c998ac63262730c6c317b62cfa568c3cd129d050e27f8142828f087c11288328287051c1878e6502862b42723c21f044a2112568c1471cca39ac213830f157239245688e70828f051c4bc484787fa211a568c31b1c8d051e7358e65028e3a8449546f58dfe398433880a08b2b1aac37a85d0828f046c0a380e101d61e9c1a982471079051e2138147062e253a0a3c11b1cfa0d441a981471c8e091c163814b00b2016c2ca8ad1011d30f652a8c3d162535662c884071ab216ba754c3a303fa23b2732ce651cd6) (q (ReplayFast.packedGroup 6 0x24c400083b7129601244bd80dd122a31cc06fc3ab11ad037602488f880970e9446b404980be012c00083ad028624c41db894b0866245447b8dff077e019c4c080490df625a42b0896f11ee24c443e896512d613b42ff849301be25d40da89730c06342c21087dd0f2a0b7c1068d7116d620e441880dd019a1e143e5826716fe08d206fc3010b9608f421384e702120d0c3d087f105be35c2024c05f12de012c00083ad028624c41db894b0866245447b8dff077a0efc43e896512d60494024897512d213b42ff81e70a4a14cc297852719be18bc75f882f106220dc16887cb100625cc68280df1a15079e4b788f710fa25944b584ed0bfe124c10987fd10020b443388972809308f4024896882e719ac66b40498bea124c024852519be36c406dc2df1072083444c4049892613b43358a8904261aac528400180be036c4bb896f009225ec29888f710fa25940258067024a23e448a8d8d0d9e39044b484270bd618342768973000215842708a8309460cc40ff8d58800313b42988b9310b621845088001100605cc59840db9032012602586e900be25bc43f88f7028624c4033804902e2036c48a8e45085e1b3c0de85eb1296079c4ba8da71a51079e2b0823d0cd6079c615834710be04243ef84e708421752217c53302e221fc0de894b0db61c04430880312d2084e2768dd4837b18dc007875a81b7017c4b780490a66012c47b8143126221f44b2896b1c02036c21785651302174c4ba896909da124c0da882b12e606f43018d0b08421f743d087950fd622045b5876f042608d2415c97512de23dc43e896512d613b424981b50b0a25cc40086718c06342c21087dc885f012c02f8143085d012602586e900be235c024891501da0ce46028d8f062620cc1158d288093050c033804b00be0124217c42f12d21ba4722896f09da380447b893110fa25944b58671092625d441589730c06166c68584210fba1e8442f888119021c0a415c4930bfe13b416884070f3a1f243fe885b087e22146ea872f0e0601440c6882a809315845ca8981009225a24c0c6e91c8901264b784ed0ac2380447b893110fa25944b586870ba6124c4ba81b512e6180c68584210fba1e8442f80488fbb17fc3e687f1086a36c45d740498b36180c4988881009208cc4a58bab0bc506d624985ff09da15941688407036a1f2421a82eb130110be0a18e010096017c4b788f7126225a43748e4509da21f44b2896b0ce217fc68289750ff61ff450e885705a2220438189730466199c3018a4680bf012c033814300be23cc217839b11e21f741d1890e8fbb05c43ee8561172a19d418883330c6e03c4006881a8fbb240c1d887dd06ff14cc0df8a870d5a0dfa521c3a1121d28062518a00903b17e4203881d0869255e650850d0dfd026e17683e50f6a1f2c04d442f8096017c4678399085e23c246fc7030e021b6465047dd89da23f23b7c0cd18311d866b6891a8ebb038c078801480bf0e7c02f46758712025a31bc6e106221d6c19881f503e21b141bd8381095e15e60d0816c8acf0ba42768d71186e2d2a087c1f11069017e0258067024a159c02f886911b2238c2bc863711de0e7440c88eb0d9e183446e810f11cd18de1af83b10e1223ac2e988e91b4e239c6cd88dc8ba7079c2e986af161915e602f88e30ace012c2bc8595874223ba2bcc8d911be21a438488eb05d219d446e405f80be15e42bdc3a113b115e602f8567009615ec03383990b2a0e842bc410f8a621b4c1af83b109da1dbc3ce87fd1d3a043c375884f0fd22034684410f8aca158c24086370c8e02843ed82390ec20cfc19e830d021d165640c85650ac20d7c1d885950da614c41c5809718e6245c43885cb0ac20d7c1d8891b084e13b427384e10212128c5cf879d0f461e7c508880310ba130474e84030de916562e58125133a229c496859518e627ac04b85910eba109c18486db0f3a138425187dc90331a1c39045d38cd617d403281e714ae327a2bdc56700be0e64025835f0762019c09285d30af615e42988b9310c6216c3d28ec50716025c6398917124a246c3b7c4ed0bfa00022bdc57b0e41174e1af83b1047a174c04b8c7317e5174e36d899114861c022cac9f50af7183436745799b1a27c2168c4ed05a1017e025805f0af2025c1c2892101da255a2bcc05f18e60e64490405f8096017c67b41d39b4e109a02fc39900be012c2b3806718e6074c6398709125224946cd891a83a71c2470289290ac20d7c1d881d30f4228743d883e50af215ec0f3814f924e180c0a7891a83cf1e7c42e87a10fbe08f42fa859500c9074e370870906be0ec45ce81d3124e166c30186c517ea12bc60a8c4518bd074e494835f0762172c58681e70d5e206442e8de0836b13b42e9414f8bfe2f52024c6030b361b844408b9d0466178c02481eb07f617040188c2c80bf012c2b3835f0762019c3b780970db61c0443187a50cee04240da8385144603b45018339029e074c02f4a238e1224a20dac35f07621b6c38088630f4a19dc0848ec50f760ba41c283e5035a280c0da84ed1235280e076814c836b0ba448b891d036a246a3b7c56700960e6463987090ede24a2415c52719411dbe48e891710e20ba448d867589da06d2190c3b10cd61c0c431885f0f4a1f7c0f341b586be0ec42ff8a5f09260c840da81c7140619ac3348b030e66) (ReplayFast.packedGroup 6 0x200c105833f0a47235c0dd8585092625a219fc9710826337c317833f098f086c4b9433f8fe207fc43e896512d618442e2859b12ea0a7c14e82070cd61a543ac873109221f6a105c01d080207fc43e896512d618640a689730416283216ec4ef09861ab426480650dfe295c16e89750cce24c43fd8969143a101c19f89730466293a209c55b0a922fe2122c8b5064604bc7018e21041e25e2082c39912de25e437481051c8a23dc00088b512e225e406b82450f221e5c3ca8a1d10ae2c5c3f6880314260b742638931000222d4442810d12e2035c4bc82dd0a66235c297852509de3184374896512d61ad44a586e119be01bc54189731872196c5fc8167095e328c2918b250ac2104c38087bf0dae1c92541cc0d12d1104e370887d12ca25cc61c865b17f2059c0b584af0a4620cc2b0801711be104c0e18d048d6b21f44b286db0e020f342bb813f009e25a2263c53311ae149442b86e909de295c36886ad0db61bcc4a5831700de0f8c5048973098e25a216ec4ef18c221f44b2896b09861ab438086ff0aca19bc3348c0112d216140e182dc848b23dc00088b512e225e437484ef01ae21fc43e8965065a2dac17f86af0d6a0c0c498894b0dc20f8c52b886310b61cfc508880b060a30d4592852511ae337c1e7806f0c5e023c0488a0912e61044711824512ea04ec1278c6694131b8461c865b14122fe252bc6ff00ca199c3328974820b0e644bc81050e1225da082c399000222d44b780d7074a0e3416f88d712960414196853f8f2a1cec53a43cd8dfe14fc3804105873225bc52b83170dc20b7c00088b512e213bc06b83230d662a0c3c4880b060a149466f862f139225cc61c865b17f2059c0b5837d07020f3414382990552001c030810503092a0e3be8a75984225a252bc001116a25c443e8a5192620dcc4b44a4987462392339c6730fad011e023813e948f129c4134a1f88e206124c0c52506091d5e5088c61140e1b84182832d0a4a14bc17f86af0d6625fc379837b0fae18bc14386690ead255620684c8906b14bc24885848e87182c127827c85b332844ab82d911bd15d63358d410e060b6616c857504811c7e62983e512ae1594632453f8aca3282219c50d14fa32842c98756860b281c69742458d6a0c1418384c70e4e1d0c02a41e98d5a1b5c29f40d38db2158c74d8700811b1b0419a4001811a000406981e91245034e04680d283d32a842de8a9b108505362ce8be8828b16743298b96815b14144bc408d811a02b40a28001029a25e20ccc6050b890516046800109f21d6c4bc80ad815a02340008145029b066451f41458e3e02b60468001015a14143ad40ad811a00040f48e7101ea12a456a84d309a215140a6819d172a09141898a8309c62d4c1fc8145044a02b413d84270bb60a12122c2451cd506760ce856e829b03d40a9814d007a01641228115086520ae304882a8eb735842548d3314de36cc0d3856f089e151469041e989f202320ccc6130e4102b60a98199015a07a2046c001106a02343ad8914811b023447c48998f5e213a41ac399011a000433fc3a10cfd1ebe40687e91af2130233fc92d154216f454d88408287031c19c408d811a000433f84ff0f5e0234000867f0e1237ac4e989d512421b3c6d989a50bd629244e8408d811a00043ad891502860234000867f0e1225dc6f589750d9e36cc4b485eb149225ca0a1c4ff0cfd023633f8001011a13b40a1839b12362a8454d85bd1009050e27688dd106a13b41cc891a811b050c1d8867f000202345508a9b0b7a0fec41a882306fe158427f8a8309ce1384198803f1d0520d654d8aa101da395c19c880503fe089c384882107160052046c0010cfe13fc6f58399124e1c24494866b0d9e36cc48d85eb011a2492415c59b157d203e2ce86530b851f762b28e76838f071c1f2809f0b091ebe5508a9b108a391c6af475b95422a6c2de88328cff155c00086719256174e5508e4906720ccc18a8e34885f0e7c47643218906120438141438002050c4988ec1085e244419086751cb110be7608001028624c449e84ff0e1225146d989371282086c1c5c63f05c619fa190c31115420ccc42c80e31069034e1cc897080cf0d7c1d88066800300044b8839912460e7c75c88e480cf174c190400180ce0e2c2178d8d0001012631d85fb0dd6203c6df4001809210bc000838b10fe019c3ad891501ea19c4069475b885e00041c580670952157c07787ae8abf2b0c2138d3309ca069c6e1442f8092019c00085f1122a2b54025438b809225e2069c4a91586134c6c68471084e157c2898d32809310bc024800100ce0e643ad80d30746234407a8dc70716025a069c4a916a624b447780f507120aac06980968eb7019c0008049085e0e642548b5317e619c607784a905563a0419c46378b96109a2bcc37b0af20e02306c4730cc110be0008067085e17c62548b5301ea134c19c8a65066600c4219c31307f110be000806715aa3a521a1c6db173219da168c5a303cd084e1cd88ea83cf0c74529404980920982069ce811715017e1d08ada8093243400080670092050c56a84a9125623b407a84d101a6017c4f481e713de16843af81b483cf23b40df80f5128e0ec475585f1143d06d61c48d7e81bb02041e9405f895203d426880d30dba1f4c6798984809334ac033800115aa2552000c05f0286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71445184ef0542218c43087bb10060f942bf8585135e26642b082d2854326bc04c81c5114602f4277809b0776201c3fe88010f7628441f282a105460b841c38d7f0622104c543841f091e100c3a843bb8132071445180bd09de026c2bf85851d3a123c1dd87b31422387420fc9990ac21b8418882451b6a04a420986f513de20ac69f8a0113d1104e35684c30982031c2038337044e27a21ddc1c50afe26642c2856107ca0b4e1c382d31afe302437082450c3236d409440bd921a02640e2836b017a051640387bb1d8d02f604c809b017a1ec43da87bb143a215c3b3877f028a26ba1bfc46108ca1eba0e3c49d0fc61f843de807b0dae33120a2c999038a13bc3fb836b0002014c7088509027a035408481450afe160c57687010a4a12e425f8495194a1b4435589471d320c3c4f485fd19d905162b084e709c6109c35d8db51cea27a416d8994817b02640e2836b1d8d026e04d804b038e23c4491870912520dfc1d683b1075e244404b83170dc20dec1a883e316360df40cf80bd0e0a05140b6845b0531051648d814507750dfe025837f1d190cfe299833e86ff012c491809901361c24494812f038a0dfc025891b0096248c04c81c701361c2449481c509de34141dc83bb871624921dcc561125223c44a781458c221ba4037824502890dfe6178806867f07142778b4b123505163708c450de6156c60a859d028a20a418f8bdc85ff0f94176871e848b15245a141c7813602641b5825d0096248c0e28001048a234429981c6848b026c04c836b04ba012c49184ef123a245c43887091c0a24a412285250a5e149c05883ad07620ebc1da83b31222025c3708cdf062e18bc3ea837d06f6059c1438a35188a0d5c49281090bf61da45f58433105d0916000804b124602640e2825d06d6026c0e3c7091252381448d8df7164635b2058c929164e246a04dc04b125502660258001115e230c04d88cb038e031c04c88ad041e02c446488ab117606fc29984ed1ada1ff450884c9166a100443d88c4813300044618b810002012c457809b06be22c418788cb04ba071c12288c30dd20cc40168243013222ac080837f001e02dc05d856114aa0d4c16384e904ae177c3af86c505671bbc5bb424391862b2438488c917fe22ea0e3c1c706be2b5c4584177884e18a204dc00101362324384813081a71954113860f1a99026e00088c3009622bc12280d30a6622ac05888ad1702026a058c243198d026e000804b115e230c12280d30a6622ac43288b7117a05dc0638ac9153e231445d85fb05d2149c2978493080e37d4337866b0cd2304c3eb80b10f86297c0508425013505de000804b115e04c40bb88c5056622ea16ec6c106650ace6cd88c2848b0eb41d888b1061e29541a78333066202dc0f7802d107d034e00088c31702034a105c067118d034e02581310002230c4578865116e22f410580c701a622b412188ab037e0dfc2b1856511762d2c3fd88070ffa215c3dd8a1107ca314c26482ed0806255a121caa11591034e10580c7026200044618865116e090c46288bb168a18f406942438002012c4578243185222c403388c70c06166c2e2802f083d090e000822315920e7c455420b8002230c1058242838f331c45640d38bf612ec3d987fd105e216c0e387dd01a632842dc4243918a0e2c45d420b809604c400088af02ef082c0bb8336841708ac1118a85107d04c600088ca809723e41cc804b0415041615985d08097090c08283990aae012c624820d11ee131c1d684128097012c1d6820d11ee04c426342438732090c105c6e90415018e2cd8063160d090e1cc896f000225c412282dd12f214cc46b8525020a0eb412188f7082625cc62686e9116a035c0378cdf0c5e0bfc3ca8a1318ad0bfe370832d16d60bfc498837b0faa0f8c14c4243873225bc4b882dd0a4e14bc0828001048a22d427780d712d60cfc4b985fb18b612dc121894b0db60c0c1dc83bb065a1e443cb8827162e1fb42c980691969090e00088b512e213bc2fd8c5b08220914293852f0a4a0eb406b887d12ca25ac1b78cdf0eae18bc3b2877d105e216c0348c910a461e545098c6305be1ddc65482428a470cb45b586af12fe1d3433487d6867f0e644b7897105ba14cc46b8525020a313461c8971075a000445a887d0dc2337c32d8bf902ce0df418b8a5085bb0e64082800112e209144b788b501ae13bc18287fd067e23dc29183ad048a22d44bc841312e6035c16e87ef0fd61e64509832d16d60bfc498834f049e224c4ba4413989a04c630886e90dc231e40378833028a08a420981310de50cfe4b788b512e213bc122896f116a035c182877d05850c9632d86f2858722d416f8a74820b1ba41cc8105041739142ab41058aae0e644b88001048a04144b7820d11ee31344b8820b0a66235c29281ff0dd2337c03782c28417082c62642dd966225a2105c001116a25c4122820d11ee13bc06b887d12ca25ac10587e50fde1fa442b873f0ffe0b7446b81bb0a5604fc2c285370032126424983cd00aa1b5c392874085bb07fc374806f05ba337c161c4c702631844329865b17f2059c0b5883305861b0409885c48587194c32d8bf902ce1b841c08a0905860df216ec1ff0826131c308880e8417000445a8971048a083447b832509de035c63084c30992365435686b10802007416e886110be) (ReplayFast.packedGroup 6 0x4fc00d84c885ff071427782ed05c2314c6b6883505fe218c39f8641027d0a861508cf68343068447742a1854201a2185c069075e0a846bf42b186d6232a150c3110e710996466836b041e243a0a7c91b1ada124c2b388010cd6053a015c02b0835071e13288ae828b303c476413187ae04c2088ca971afd01a61eb84b500720e84034890f00962fcc68b80c5873e23ba034c3d7096a031467b83d7096a00e4062804b17e60e8400088cd02220c2c27781c5139626744538311028a14cc293852f11de0cf419980c700d20b6c52d8241054204241588948828b0f5c25a804b007203145f983a100022334088830b038a05141eb84b5009600e40628bf306220e8400088cd02220c2c27781c519321f742c282db14b6289c0e3433d862231dc198430b875e258c18883ad076225241a7823306a2042427781c51362014c16d89f8822323341eb836b121e083c3904037806e0442150c4ef0f621ed41508767008f035402342a190ae287465284330d5e0c3418586ff0e5219ca0e3c7b50ece1ecc50887b110ae07142778069038d09fe1d088cc84cb04bc1b58929041e23c20f4c4b1023e138a0d0c0f7108105ee20388990dd503161308039873e00e204dc09701330c3c3708ded03420dea01cc0c50072026c04c88e503d23974482836b02f507a61d683b1075e24fc04b830f15ae1b8463c83f106f505ee01c809b018a02640bd85d712b226dc4c5890505b624fc472838b038206c409386e91ca2019c4ee82a1047219bc0f488630f4a1e1419e812b04c907a637f87030d5e09fc0f442a19ca224fc4828895131626dc39a8749079e276c2fd863f07a6308463f826704020a84253879d0f4228443f8846909350f4e3bd877d143a332415043cf8dc2166c3af83250c0612bc5fa8ba6864b156c192438b87ca1ed43bf8e511842269a0bdc8e5061e2b5c6148cc103e207bc0fa822306a6276c48282db12b21b8472883810ebe1a1c2fd863f02f6137c60886f313ba07ac2f442418e9e0f92096c26704de329411c8960824f0354065812d024e08d419e8a8104c9031601c89e0817b0c3c19a8225043e38d451c811f09622d2406282c70c4d00e604c809b000202f401c836106d60af456b8c29005a09040b881010cea2b5c05b8a55061e0d4c16380bb0172003c37083810ebe18ac14c424186c20dac15e8cf715ae30a40168241079e107a15ec10711e509066e38311066200b43708ac504822a841138c931cb603941c588dc8483371c46780e51612080e483838b11f900e605e8099013600e41d683b1075e025c1cf809283432b5c05c83f081270c44370837b1bda371c05c83f119fe07c41984039873e33dc1888dc7018e00e40d08093083d0686198802d079d024e0e282db07ca1ed43b38de3091100e66e380c704820cec18886e1038a13bc17183e50f661ed43db87890ece1fc409f804500720bb4034804f0126149410186f30c5e2bbc15485eb050e0e040d083d3058e0af414188fc8073071427780c70f6a1d9c09c810d0f72200c41a8c990f62215c19087b3142200e437082e10a4a1bcc3178c8f05b109066e380c709de09042098c29005a0f3c20f806907dd0f3e5508709079e00521f7c0c70dc20714277841f05b60f943da82e10ece149409c86f302121122120cdc7018e0c4437081c509de0b8c1f287b30f6a1e243b3813f027204241f782ed093201a404985250de618bc12082a90cd60a1c1c080b908c62a846808cff049e0ac2231c44911e50fbe0e284ef018e1ed43b3813902121ee44018835192e1ec442b832106221b8417085250de618bc2318aa107de39642ba8353049e3402231c6e10a4a1bcc084844911e61186593893688930c443708c2906a62b1401681ef045e324c329865b02d60042170c7b91006071427783bb05c110ce1908ca505421abc712441f8e12242a209c70912890fc66148ac5005a07c464942e781ca0fc2034c1c500d20b9c3b3872a87df236407280f707dd0fc607b801485db0bb424c876b07c9006e1f8801b05d232842018054879f039447543bb8aca1f7454387fd06ff28445b842e189de161464c87b10f661ed442b8a110ece071a01cc037006a00e43cd41c789de325c190813f09922dc423183f1038d0a8668c8ca482ab0a846f640bd817a0ebc1d6809b02aa14942998d7f11da0b4e3708ded0de6059c22442038dc20c441bd86f3050e080a0aac099114602f41d983b5075e0ec41d6809b128e35fc1878ded0542243416d8155012210bc370837b114a0f3c0b38723011e36d414a812885430c3c6e380b907050556370837b050e37b40aa8999138e0714277839f11da31e40b387231b6a379409486f30c320a5c0bd82a1107a0cdc11589e905a6103432585850f5e1ffa169c37f08ce11943c542a1814229f4286857f094a1d4c3fe40bd817a10ba0e3c431079a071a13fcd350fc902f605e872281a709fc48640bd8136026405e80d306c230144a3827f861e0e0a069c0bd01320714277809b0542149406988630f761cfc1f28387059e35fc37083110de61a7c3288de502d6059c71a8381066e28d40638c4f04fd034e04d80bd054202644d7852501a627a4277840705a61c042b083871afe1b841228e4a85a7034c4f486d10d561ab436d86f31afe18bc6f283110b6205ac4088e350fda339c19b42a18132)) (q (ReplayFast.packedGroup 6 0x23ac6148a9f15ae30140168014826304c400c82e9070e025c1d0846f0ae204fc4f5896d0d9e2b94477833d16923a1c54f81a0827f17d409f420f875a0f6c1a7873d027904c66128ad7003204c413f80ed01e2038c54f882307462102098c30f05fe141c45688cd1192231c65788c48227083c4d78113041e0a8400c81cf06ce24ac1b08947061e0ccc1b5890d06ce24ac1b08947079a0dac486836712560d844a382e3048e093c60789ef11da0e2419f811103fe089c09889e8879b0c3c1a980b707050eee5a4807a85632c6c51c42a184c2083e089801907ae0ac4107870b1c25083e158811306d60d9c478801904120ac4089836b07ae0d8415e820f062e34ea107c3d702260ac47348367024a0dac478820f1c420d8415e8019054224941d9c4fb1b650ac600c870b05610d666cb8d528563044c00c82b109f61b3c1d08ae5058f345c47742b186d6290a13bc4fb1b4d044e00c8113056209dc16383590ba60eca1dac1d701da054a1d9c3d71d6d0b1e00c8113056209dc2838deb058d0e2e1a38912858f0064089870b07420eca13bc2770412232a158c11305620e2c16385d306b327ec4a342c787160ac408980190e2a0ed41dd82c7124e0d644a143bb92520d644a242c787b2044c158838b076a00642838db3079a0b1c1dd83cf8e1600621e6c92506b225021ddc92d06b225221dcc3a113e1067e0cf863f11b620ba1dac0190e160c8c33f438b85620f6400c88c7119613ec10788c90e1636cc46682c711890ac608983d907ae09dc75b80190a0e0ed438586cf0e2a0ecc2f5838b0c860ac21dac94306be24221d9c90f06be25221c5c94506be242a13bcb751161067e1718d6e8227044c0fb819f00320e2c1278277023635f21c5c5071bd50cfe4f785f3039f1c3c4f9419f833e109c08981f700320cfc0e7437f9b3223b20e7c8a502362cfc6be8ab909620ff412581cf1c0d0cfe0fb827789fa00620cfc11303ee09dc00c40e181c20e8c46840e181c23a12089c113033e00643858c2485ff1b3c38a8614822707dc0898019067e0f5c17f43659b4e27c219fc36500320dfc18783d70a0e1b3c562870b067e27c21b2c01906ca0dfc18780190a0e369c05480ed074623a21b2c01906ca0dfe4f784fd1d410d96187801907ae141c56286cf0e2a185419fcb0f015231d412882ec85ff0c3c27e811b01520bfc55c8eac86172a6c75842ff861e13f408d80a9167e2b1455c82ed81e2038c1fe41138b96109c1768113061e07dc00c83d713ee22940fe84fd023606f45db8b1306a215ac6c242ed83ee044c75442c78bda18ec158c6d307c236e2089c1f7003209dc00c81f70a0e1b3c2f587150e16172c18783d9022627d4487866b1362109c15886ab058e1c0c42f87df131a1742163c0190a0e15845db42b185d219ac00c850700ca216c42f8a110fbe1fc434b80a9161e2cfc063823309461754214842d0989044e0fb82b100321c5416389e702260e8c47541138e2a141c0eb80ed140633e408982e1844608ac00a42c787b207dc1f082c685b30fcc1fb85ce858f1b4c00c85070d9e17ac3218db88563006428386cf0e2a172c2d3861485430f844a841f783ee232a14fc1ff0285082627d8dea83ef00641d0870b119907ae3af8a971b8e02ec01683fc833f24341b2892a829f116c3718774827f0844098c63f182101ee71a890c80ab233c11288228073089c58440198032015448283d7096a012c491807b13c600e40ff8e5d152e2b7203dc01900aa24141eb84b50096248c72e8a4880ab00644f0801900aa08444ed83d7096a012c49181ff185224fc12e83a113c63944384806713ba30b4301859b0ca6196c5d3807b19ed02c650e88571322320437f407b8dbe0c443af81eb0a3e178c6f68381058e07da034c38911c901561eb8019096a00e456c401b84462b7a00cc3d7096a012c03d892b07ae000425a804b00f6071c45784ef038a247448b8871074224b403481ff029e02c44788709125204c43d887b50f72215c3b38803193220d43b08525033e006c09f801900aa013c48d4055879a0b6436b85650e4a34143a08054833f18bc31f86f3124a1ae4530401b87ae000425a804b00f622bc06a80cb038a13bc0e383a100d224b40a780b10e1224a409887b910061d843db87f105c6006c468891d122e21c40cf84990d2a160c33483b9182624941048730833f0f5c00084b5009601ec45781c509de071c1d08069125a053c384892902621ec43dc88030ec220d464c8857123a245c43882d90aca341448d401b89de071448e891710e20344299833f07761ff41bf801a816301ec1eb84b500960e844968001115e01a40a787090161053e457814f07622444478870912520ebc4898317075a0d3c12789270cd60d4458d83e30dc20ed41d988af038a247448b887310e20df41bd819f011e024448d8733092617cc17182990d2e186441b8c13100635b20a7c3b112220ebc48983170dc20eb427781c506fa0b6c10889250e1224a41cf88d102ce311466f8525029d071e0e3892a80f701a40ff8339073e0a8403d890d11da2a846074131838a0a7c1f2407b80d20c2c150807b07ae000415881ff0672031c0e281310f6a1d9c6f189ae82630a7c52d407b854204c200dc4ef038a0bb41708c5300f61d041f28a870ac60bfc3fd88070ffa215c39f8a110dfe) (ReplayFast.packedGroup 6 0xba40e0413f827e026436389ef01c201c434383d7075a0ebc6bf81b10e4504fe09f8019013201c41b582e901c21ba409284b5041e085c476855304832ddc0d683e50f6a1d9c3bf89af165a0a7c6104217836a083e04c813f00320ba4070807103831b8410788ed0aa61bcc31789af042e07044f4421784220f4a107c36b040b06e41f287b50ece341c4d741c19bce15a4122413f875e35fc09f83ad0032026403880e103631b841878125096a07042cd81b108ce1d7c19b84b1095e04046f38dfc83831b844f481c111da154c379862f03ef08441e989ae838327a44e38999114626bc06885fb09e2101c68383e10eca081410b8a11101613146ec84a516b504fe1d78d7f075a006404c830f0382026417489ef027e27a20e0c0e1085e06c6370855318e20c9461c8128833f0cdc09ace17133502660708071024e1b1c70e83d7158a0c3c1b582e904ba2a5c6e381ff018e04d43858099075a067c2cd8a9f03d5067e1b582e90d0e375c0cf89a7038a13bc52d82410f6a04243bf8b3b06a5067e59383e113b504d63708a050e160eb44ee81c509de09040848c3103de0d4a070c68707ae070406086c701c224ac4938135031a23c20aec63b09e22dbc29d819e826b03841ac81c101821b240708911062e04d448d807106d60ba412e868703821b1c06080e1124e24ac49686a509e21bdc2ff8053124609dc492863b080e16ac6de88131022203424b87bb0f9e20c41f2843b0d2606c43378b02826b070407080c11236070406086c901c224441d68351021201c41b582e903ed038607081c10d920572070c2610d0e0f5c09a80e1031a290a09ac0e100e2083c1218c0518522b5c0ff80f7026a031c1b58687096a13c402983e11a8e1e0c58b813b0212383c1fd83dd1d1d090e03880e10b2a083e1b5868707ae0e8c1ec872083ef13c42ff8053041d03860e083a10d6d01c634380710d4a1a9c06086c70d92090c07081f71256244449383f1023613fc3858da70d9e2b2c491891b1bae249421085db09da124c203881d1b6e2c3c292862f153107de070824300e21b240fb8b05128e13fc3858deb1b4e24fc6ce88f283ef0384121807101820f5c56281fd03ee10cc0de81b481c3090c03886c90d8e0304070892b13de251c08d8b13049e2434176834081c3090c03886c90d8e03041eb827f125a2444493811b09fe383c07086c31cc2363470484e284ff01c4364815d03ef090c03886c703ed090e03886c911621364465846b00e21b2445880c1115e232c13f870b04861362235cdf11159090e353846b1afe0e24455824315ad11ae1eb8ac51b8e11ac385824288d7371c0638a97005a12d44558101001e047c5a480bb03d6177c31484e50e1615842758b6511850fc6060892b11e23644493434184ba0f5c18781f713de2ca408d8b131c1e094c72481a5834a0f420fbc3d7061e2b141cf81f701da13fc05440e181c202a2176c26107ae2b141888c73073e07de47481d7823613fc70786cf01520bb41f8418d84121c82038c071024e27f2038c39f03ee00640e0812700e103760c68c8b0d5e0d02038c3d7119623b4738855303ae1b841888a3d01da03741bd86f30bc20cdc03881f11c510376370831101da061c19b81810052057c06e84788473215c50e866f047211aa233c59b17ba3ac2232c16b1d61118e25287548893243433888ca886723b40fe892a885b0b7c09f40678d8e019a190c32112ad10a63348688834b069473340638c0a018a041c5f3010505ce3638172882713dc3ad43f787ee33421f9c0030d510fc627f8c74804308a401043ef8bda265a1edc59b155903ce27f80f2857b33d415e41998b3606621e7c1dd19990ed6060888487670304440435987ae21b2153c6551a390a5623a8eba85270c3c65d41f7873e049c0fb88ed03fa39c2105c03f0242023a038c293052a367c41e8071025107060938260826314ec32386ea824f049c09883b30031023630882271aa60d640468a3282630f3c09887150031067e27884070bf237642d580cb01aa3342098c33f024e00640988571074227c44b68dea826304c409ac3a1136104c609883a113d504c633585f3033d04b6464820b1161049e00c870b00321c5400c81310742243c1da812704ee12d459c4127803204c41d0812704ee27aa093c3a10032044c098890f076a24b415383d9129227d4174812707b60f92093c3a113ea243c00c811302620ed449682a707b2252417489cb133a229c0d881c1025a1e743d087a31422202c39d82110bf60ba463f8b17038206c4093826f04ce04ac09a8239046a263c3a484a71b2a1d1c2878c62825b17ec4e5899d042204b43be880b0c7e17ec4e485b30d661044652412d98fe04b21f0c5fb09e2101c6a38df30ef90f6e089863f07b5068647780e503410f6e3da877f05d217ec63f87b70fe2272c4ce8699136217ec3d9880b0f62287420384970b561acc65243d993ea0ba413b89eb1362375c2788053080e311c3f7881315ae30a406381ff16650a9e49689f505d20eb41d783b1012e25241888a55069e09dc0848233067a26c46eb82a71c650ed61d088cd0732006428383a1125a0f6404b8389153623bc6c783b514960c4c011884087b331cc06243d39a26351a1dcc05304d904c609883a1121e27d44f88067129104c652183b902620cfe1d089f48543))) (q (q (ReplayFast.packedGroup 6 0x13cc491421d89522d4c10e41c7838e371217fc4a916a60c5c213855f14de34cc61d80b70a261b946b2835d0d8a167c1fc42fd89521b1437181bd0b0e1502176c4a915f226145de42e38be617d447e40b18d9202c215ec3d706c20af214fc5611a6509fe060804a8483018c48c812683f708cc5e440cb83f6032a107c20f09a107ee1eb88f8806b00ec01a843c837311f423f82408197032c0708125074224b427b81fb031a109c0dc8deb121d06e6070812501960e8449681fb031a109c4a483d71cf613dc4f581b91b1907b627980530ece1f2c70887ab087506e64d885fd01c20ec427b84a90e2a29dc4fa88ef05d206e40f683e484ef215c50e834283f713dc25483d703f629dc06242659542299407e8840848b0d7471b424385d21cb45a68a5a8483160c6a4843c841f133c1ae80e707f108264938deb11e1081607e80e9002907ee27b810f038f3634213418d89ee2bca087c4f709520ca2065c3d7019603040938c4a8197038409282090196043c4908925125a246c4918063024e13c42038531038a071c49486a70d8e1b242608613124e244469d87ef049e0c5c17e410f81960f5c10286c70d9207ec10789d3127a043c0c6420f8d921b1c03183a113e225244fa810f8c0e093c332830f14622d2433d85dc81970824070820f040a1a943538241021e24844388917123a2494496891b11e2248c02984f1080e17f429881c50fea2e243f787eb0fd2123c39f8a130ffe38440238c230b5632640658dc0848315ec36486a70d4a038409283a113d6243c4a489b104ca0c3c02984f1080e17f416d8c4719d9085e19c833106262b82107c20f00c60cfa107c9a513b2274448189d5041e273c2498def0c760ba45e88d468413082410286c709f607ee3678deb13a6018c0fd420981c21c54104820f00c6279c108890a841f2744108890284130814352833f00c626944ec89d1120618ec4dc89c8840b049c2bd412d80620fe2070c0e1025a39c2101c4cf0b6a1b120dec6bb0dc61b94079cb91099d0386101812d037a038407980c107ae000438580c107ae000410284b501de153c2254205873623ba101c12d037a03841ce80f283ef031c26b40f3874224b41eb80f303af1c2c00040f38d8e1b2449380f31221073e079892681c306f407080c1024e0f5c000839d039d038609680e1124106f60968399115d04b619180e107ae06f409681d713ae251c07a86c90002140c1d089f71c5e371c5f641d7825a075c0fac5050be107b631f82110f661ed43db880b0efe1fc42d9826f08621a620ebc32301c204b40de83d7127a1b2400083a1039f1c2c4ec412d837a0c8c07088c1119604b445683a1119a06fe3858412825b22c41d8835f0742233409688c70e12232417484f71b4e1b3c38588c50bd6230c45d84931c5e22ac0df83e51b061eda096c3a1119a16242e58709025906f619180e1039e06f40eb89d7121a13e45c141d7837a073c19180e107ae0e840f6890313b236443858a7113a5073e187832301c206f40e78b5d13ad073e0de83a1064603840e781d70e1607b44e984ff1d5d075e19180e1074206f40e789d901e627c20e7c30f1cfa09741eb85cb0d8e0004283870b13b20aac17f41bd864603841d088c1119623341878e7d09ee12a471788ab071222cc54b8dc714a61b840d2c1f51c5504fe115833481c30f5c0e786c70d92038449588cb114a27bc4a3811b061e39b47078b1306a239241298ea913ee07f40de81a481c3073c36486c700c60f5c0708a23027e2b1438481d681c3073c363806304fe22bc49480e1124d075e18788c903ae27b20e7c127074227dc093801900c6073a09fc589128e2c144a280e189fe3622038c11b1199018e03181f71369018e10181f7012601c41eb813f1256049c36386c9124e244407082091236199449180630926199c0e289250bf20b8c12d40e1812624ac09380e100e1080e69181f78126080c06086c70d9224ac488892703ee24046f541f780e2080c060809301c30384495870b12461a1c0fb4203824e024c73841f78dee246a09fc09301c201c41eb812f06ce39bc385892a821f0dac1b388f08127024c087813f073e05de476890d15423014607815580f60ce209fc09301c201c409386a70d922c14479860b1cb21c2c36781b9126e24fc275813e821f024c1eb810f121a055436381f713dd0556038810f01c20c3c049890d038223b40dc815505c60f5c08983e50f62215c0bb81f7849e0f346e380bc82ef0c3c4f7866b0e0615840bb8382838330141c14155875a0ebc0aa8d7e821f0c3c04980e100e21a1c09386a70d8e1c2c0878171180a30a456b803903fe06c40e0860b049e37ac62c8a148383080c48241b192122a84680410f97fa043c6f888fd120a233c278813f892630d42998a9c821f0e7c474409b87ae0eb41d7809a81330eb41d8892f1bda0c443708a971b8e0dec01680b9021d024e04c8071027e0064364893f08c2038404c813f00321b2449f81b107ae0eb4049892e836301c427786a705d2034461a8b650fde1be471f413f8132038409f86c90e16251a09fc09900e20dac17480e10dd2049425a8127128e0ec403389ef027e23b42a9824106221b8454b86f308ce18bc0fb89e8827f049c1d8807106d60ba4102409980e2026409f81b113c22c9c4d741b1827e026403880e11c3a) (ReplayFast.packedGroup 6 0x235c0f882a70d0e037c15e883310fe21ac2bc82a10dc21a3c39040df805a03a4419832f044607c4153868701f60ad44a580df12f6337c370857905a7113c22d8660856b03ec15a42d189ee3592153c0fb054d0af61c9894a854f037c15342b58726235a153ce4512f10a863718578853f288442b8bc916be0194635823308420eb42b08ab084fb288450e866b0bea08f4516426f81f2039c41942458002030448a4243861e2efa120c973042223da109c22b04460ff20f9c187032e05ba02fc05f1a6e25ea0f6c1ef03e60d3a0c9c1930769077e0ef89cd000107a610a826e83cf151c66c41d389ee28fc6d98d4f15e507165c8833e8383151c655403799b600da0dfc6eb0d5627220dac42709d10676495890d11da0c3c0e0413f934e276c093c21b16790386297895481931fcc21d40c5894a130a05ec0f7027d02ce1b082bd128d02ae72e890481371b5429684628133322436989ca80d30ad437f40678dc601a2015c4750055012e34585c28033012c00c8e70803f0324059813880333874025801f00320c440624019803e06d402583d713ae006436386c9017a27bc4a38311049e2d241c1401f809606d403383d7003e026404d8d7f071212d437488ed0916049a04dc31114ca3ac41984099809627a40708067009606d400f89e1038a026c48689af00a612d42fe86e907ae02641c3839f075a35fc476848b05a5007e025809b036a019c4d786e901c204944eb850900c600644f986a50d4e1b1c36489ef128e0c3c05589e90caa2bd473a8b15089e11c4758846703d21b840ce801e81570c3c486805313c213cc0e285fd080e33b439f8785165a031c19c81ff05b609ba04dc0e106c20dac04d8947121a02ac4eb41b580ce012c45280e1024a1c3c4f9806313ae1a742a684f5048a133c0da8c3901e6167c5c888e10ad2300c34241b58096019c38789f300c61a744eb84f514ee23b42a684cf1bd211cc37986e10369026e1b5809b121902f636386c913de251c12783cd0179049e07d8ebc81370d84062830f128d026616d82111431012e033804b037e019c04d804b00ce1c2404c8d7f024e213472b8c0515422112093c3d700c6049c12086c7061e27b43328b5914d239b204ccaa11b8e0264570839f11c50266031812704821b1c6f889ec80d3188c1c0404b80ce0384092804b00d2079c48184f70e16074c12d40698096026403380e1024a01a427b81ed0e16096c109821d1afe108414f8709054e090c176425b89ee09f20f6c04b00ce01a427b80e1024a38bc0f68adc83a7074c10e41ed8e1612a4109875f1b8a166c213406980ce026c033870901c2019c025870b06d6026417880691afe07b44ea89cf05d217fc2498243038a096c210866b07ba274a0f6c06304820e2415041a5953e0b9a034c05306d60c4403489d5139e0ba42ff8d55038a283c50c406987ae018c09382410d8e27b454f8ac50b3607aa025c0670e12019c034870b07ae069447880c1009613dc1cd88cf038e26d20d2c06901c2019c385886f024a079c48181a51afe13dc7178389119d069625484f70dc20c4416881a50ebd079e031841e80d3019c38480e10132019c17f81e71afe01a415382fd03da0a7e1c2891a83db13dc14f8ad3018e3554176406983da13dc717806907122372034c4f71c5e01a41c488ea80d3014c27b8e2f17fa0dac09282e907ca1ed43b3877f00d213cc1218bcd084237120f6cdd705e20ca44ea8241061e0cf20f3c34105fa13dc0e381ed053e079c494429f97fa0dac17483e50f72200c1a184f304863414210829e8687247c49142fd9bae0bc419482fc86831b840928311067a13dc254875f16a60b440d2c1a51d010b4627b84a916a60c443708c29066e371471582d1084d0cf66eb82f10652279c4ef89d5038a0dac09384f10482101c35286a715ae33b4063873f1bc50ca6029836b00c60ba44e88891130e273c52d81c509e6124c60587b71432297c12d84050b521fc42b2856315de328217fc70b00cd0bf649d892885e3269403189ac81e71aec36e86df01e50bb61c28922854f0e1449441ed929a246a04cc0e100ce0ebc6bf81ed024a026404d84f704261c2c13ecda704c3109c6e24213895213dc370831714a6166c21382ff0a9a0bb20f6c1ed013206fc04d420b81821c2c02541ed813207b448d80c1024e269427b8709038e25320f6c0990762026c27b870b0e12071c1cc84a909ee24444788923065224a4468810f1bae124c6aa84211b9e07b43ff41c789522d4c3708559041e1bcc0e38d6483cf1c2410941c783ce1694306409b873224840318a228133026c04c411381fa03a441e40cb861e031653283828157018c4f9825d01c20d9c089892b0d8e0c3c4f78e6d049e1824055811f05e201ec13e40ab84ba39b41278609023e082c03d80aa80cf09841d080670196038470e812507ae031443a812713b213dc0e340c587ae0c5c17e86030b3603144ec84a90d8a1c8437186e5054e3252062c59b0c060c5c09380c1125a1b3c518833d01890bf635b812713b213dc17f40678742032c1a089d900ce184451f406787420d044ec85010196243c17e89490e2a27d4033836485fb0e841a089d90a02032c1c38d7f062e0d0c213859b05f90d0e2548af90686152c6588a7913090d0e0de82ec8683018c38a89f4867f195c2e043299236)) (q (ReplayFast.packedGroup 6 0x27c438c89dd0da61c5c2d381fd12860eb405c83ab11d230141798ddd12120b7c0d88b0518ba19a4337836305ae07fc4df8993113a0c44739833313a6031c17d8ce10a62011c15e840d0366216c05088de8363227c0488a1702930e544ae40e3867a0ce205cc8c7017201ac1eb8a9b029224244f7871913ba0fa472080e303e2274a0a4caa10b7a2092071c0f506720ccc1898825004622e205cc0e313c901ae03589e50172231c071ca9b036902e64f78d0300d6279454f813b0172274c1eb81fd1c821c344f88093072e09644ae809b86222d52049c12503fa250c4d5808d12120d8c5bc406b80d6227c0498ac7013623a2049c1490672038c159825d0172274c035809302e206c20a4c0e3056602e44e9806b044a087c4128c050127022404081e5012627ba071c2b300d6227c4e682ef01c6089410f8a9b1049038e19c80f101c6052455a882485f713bc68142b385660d0448480b913a627b40f8cd9b1355011e29884ef0da61bac42a884f10a61cfc3f4880d19d2200c0238d951392103464c83f68173227c53280b906720ccc3618313025a134c27b89ee8173299405c80fd01f620944748313066207c4194406b817201ac17d831306621e040f888e906530dec19f42fb94ca227c41280fd06720ccc61f812d0d86279426a84d30a4a162c4ee89ef07ae26fc4c9889d1c821c3428289f1118e040c4d54291844a2962035c06b013604ea0acc61113dd04ee4f288e905ae301461f409b82da0eac4f8406b82da27c41d585a713a60fb4167816d13e20f5c0fe8943137e264c44e88e913de024c38b8e4105ae30144ee863b03fe14c436986eb10922154427885110a6215c3c7880d0fe20bcc4848ddd0c720d14653813b1cc61a64206866f0932389405087450f0e1c9c3de809b00d6056414882a885e7395c5508824836b30fc54f8328827b14cc5b040b9817204f40da82f312b90ace68189ee836b257435e8333066223a4680878101da087c48482fb0dd20aca09ec1fd0172257435e83330d7604f41ca89f10dbe0d0c47481cb03b615bc0da434381720cfa17dc39513e10bce1cb89f102db1c344f740b98d7a0ccc371816d001e038c60280b906f205e41f68299010202240f282b98e3227ba0bcc2b9053105b637089f10dca1af41988333005a031c0ff86d1113e30fc41289e5043e07c432483790686231c0b6878102f2057c4e983ed05e60b3c4f68ddd1c9a16cc670880d13ba20c438c8e4e82db05b4044807f032e0bea1a1c6bd06620ccc016882503e20de410f86e501da05b4044807f039a0bee1f682fb06831c5c4f7433d81fa20920fec9ef05860d044e9809313ba0f5c1a089d3061e0ccc38687171c8227c4369833d11d206c468081fd04ba2a7c46389e51bba13bc31d8cea867b0c3c198834315360cf408d8c3c868705c438689f106820c3c1988333005a040405b8c7b072e25721a0c30f06620ccc016878114ca23a441281ef003225d4195833f87262572049c7190e2a25d404989ec867b216410f882486530ce4078882485af0ce419883131a010b0e00c897483af1c340eb42af9872106457e8008855703bc0c340cf80be15c4060800104ba380c31f85fb019e310c4098785041a0b0a067c97911f20b7c12e8e03116a083429f86b304ba380c45a820d065a031c06780d7158625ba130c313043e28ba12dc5f9048b017c4bc423b81822be400041e989620454272414182821c5c0f4421d9c0e38320f4c9d50e1a27d428281e91b4e12a410e88eb048a03d411d4245843a23ac740833904770ea4494421d81de07546b941e987ae390c28288a1147e12a430a855f055603bc49481c7875223aa0a0c3d71c36141472182bf147e12a46a78a6f09c20464157856e827b050405b8d248277372c2d7859113d9043e336823b0ba9014602882eb04d900de38586cf0c061844087813b006e23da09dc24504c1043e213821c806f25c44b48245116a13cc02f84f709521a1c029803706761b241b1813d1b8a252c2108b110fa21f2c39f87ff021e04ec46b81c71b1904ee3b681bb018e3694595410f848a00dc19d825a806f13dc254805f0d0e24c401b89730b36180c10e83290e421b145ed835d08321bc42e040379262091445a896900a625c427984f70952172c02f85a7021e108458887d10f921f2c3cc873f0f0a202c3ff803701be245201bc8b500a617fc12e84f310fa25ac4b282151c062db40f4883b05ae0bac2928037020604ec067897a84cf0834133432980be1a1c39086ef01e50a9e29e86eb10a603443f684c8827b0edc2b8833b024a371427b84a908420a9a027c04f038604f206ac0d517ad0bfe2fb83b885fb13ec27b827e80bf390c7228b0100be0bf41d588d705fe0eac46b8aa11cae326c41942ff86221e0412288b50da625bc29884ef05fe25cc120817b12d10bfe18882fe820f041c67a88f685ff02f46028a9f10650bf64bb87091cc90916054824481bf30a406f8ad680bf25dc384805e85e32d8c37542ed85d60b5c53e40a985e20bb400089bd09fe0c3c05442f181c603c4419831305da000436389bd12ea094458742ed8e1625ec37483ab00be31cc46b42e995c2238a173c6e30d8905ee324817a857b284440584c30d62272215ac29706f50a9e13b87c70e59033e06b80cf12de156446b40df805a0cbc07480fb1066) (ReplayFast.packedGroup 6 0x1aec04241e7800e24a404683b311d603e40368bb103ce11dc6554007800e00141888205066e0b8432f43b3875227d20a0c9f3028223220e0c9770382077e38689f280d301a41d941c18c46077c2178477038110be07c8623171a102e20c84730cb9077e47583ab13e9000e00181de8427000c109412d800604b2107c003041d07ae00181ea87ff000c42343db80060f6a1fec00313990fe60018aa6870b000c575436d80062ba21b2c0031d050d7e001836c85e3000c56342838006346a0fbc00306bd07c6001898283cb000c1fc41b58006115a0d8c00308b106a600183fc8287000c226413780062aca047c003155502360018a16810f000c0474085926a32ac32e8bb314c501f6730811b1c0d011e0fe82f30b89010e2b28c8b0afd010638b86cd070900fe16f8692807b2cfc08d84fd1cf100ce20584e4801b000c36d83b706120ff41ff83fb143a215c4c88677161a08cc08482b909d2199c2b08706801714c42fc84070c7606a435686b105e1000e02388a5001a002c001803d03e2210c0a18033100a124c3088821036206d419d8087010a01f4021866b1b8a2a5431f8082807b229427f81f1026d00ce0f888a5010a010c01f842f001a002c001883f03ca011c020803d114a0a0c0f88843028606c433582cf036a1b2c0468087010a01f4441888d00661c3442086d30c86201424985f31aea07dc6dc8d15105e20dc22e8a3f077e0ef42b18a251006186454a8cbf19e229f20fbc00d0006002c0f88843008e050c0d8866b036a1b2c021803f092617cc68a84af16cd06c602381f7114a021c0218041057a0d9414986250d01011e02388a5008600fc27b8a6e808f000c006800b10360234043808500fa2a54402841b036207c4452808500860034001803f0016011c41f842f89fe2902023c00d0006002c452870d10821b4c0f888430a6206d436483d71c72124c2768085008600fc6428821008e19ac5448a410ac21b342748ccf0c5e29b46ba414383ee2282023c89b0286011a213c5cb187902c60588046883f119c02344139cda011a207cb59008d0fc63a180468333066402342c98592011a1eec3dd008d0f96685804687c334fc02343db881e011a1eccbe7008d0f4e6778046879b0f6c02343b9890e011a099c133008d0b062e582c0876337ac02343af9462011a1d1c631008d0e7e2e58de0873b1774023439b8cca011a1c4c99f008d0e1e6f88046870b309c02343759582011a1b3cd93008d0d966b5804686c3369c023435f956e011a1acc5cb18650d5e616804686a7332c023435197aa011a1a1cbc7008d094e1298046849b093402342498492011a128c251008d0d0633c8046867f19f4023433d8b46011a127c24f008d0ca62e5861485f7176402342f38c06011a16bc609008d0b0e3028046857b182c02342578b96095a15cc5e9008d0ace2f1804685271794023426b8b961a0a12cc5a1008d07f62cd804683c3180402341798c0e011a046c00d0006002c0d8808d0e322292046c88902f211cc23b88a5010e021403e808d05a22a520a1c8a5008601046d5408d83c20034001800b108605e4317808d114207dc32c865710de08bc454889b04223684298887302862d12046c179011a07f445488a500321c3443f42398cd6020a0fec6870dd2197a046c00d0006002c4218493096a07840928179114a06d419d80430082196c45483a710e602344378d0b06c608e416f80e3008e20e411e878505fd0786452886709fe07820d4c40709da14c45b781a9098107862278085008600fc2b784e682f30034001800b036222940f0886f001a000c00581f1108607f44508451089e021c0428043008200f401f86810ade29046b584e91a66011c36186bb108a222438686cd11520a0c36983e702f20dd41bd8b41113507c645280190e3221fa0f0c00d0006002c0d881fd1142114422780870d02229412c81e10e32227c042856f03e1078613581e110cd09ae45281b5010a010c0068003007e002c1b1829311362224029826b09d613dc27d8845108615bc24984e90d7e128c38688a90a622e2420085c703fe06fc3bf883101c509ae4528085008600fc38c8a4083c322940428043007a00fc0f0856f04d50a4e0da823d1792205c405881f0f4a229400189910e1a22a47138af103fe21cc515833084b3010c02085eb0bea179c44f41f7801a000c00581f7036108e62f58043008217dc2fe889f1a8a226a0fec687114a0034001800b003238e20fbc8a50c26010401e8a8e83e3010c020803f16f906fe0298bc2836b06d40df838d10e50796006800b000606c20dfc87700060a4c73e41b590ee021c042807d00820034001803f00162e6c18b8357078606c600c883282db07dc21f4047858605b4023408b8786022a0d7c853102206fa0acc1c3036632820a4c1670149011e4f88047074e249a09dc0591cbd04e625484f909a1011e02382c2826b0c5454940e38c862f4a05cc3bd0471024e08681af0271011e1a089ed0172011c09d89e501c6274c06881fd12860ae44ee81bb012607fc113890905be0d8c4d58b2d146e3082049c04713ca2a7c19c83310d820c54412802f0b8a056402389e5153e27b407182b913ba274c09d80b903fa096404989ee81c72a7c5328c3f01c501ae19c83310d8204d2023c9ef0e1a27c40a4806b13de0f5c720863f0e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x242aa84d483731b8445f41798c5e35d204cc70d13ad01e628f85210d8901de290816e80eb19b416a86968003271c0bc89b304fe272c4d08001076614c4276809880030ecc35381b91342000448e827f139605e44d984450886110403c807700ea120423e853109da32f43bc87fd080e28443ec8b7305e6031c3658ad7127106e64d08001123a09fc4e5817913661114221844100f201dc03a848108fa0ecc29884ed197a1ff450881b90d461a9c3fa884b0ef22dcc3ec862f0802031c16e85c0837309fc4e586d3134205e44d9827f13961204241847d076614c42768a8882f326844e38001123a0ecc0bc84f303ea22f20bcc9c709ee12a44d08001123a0ecc23f847d02f203d4539813909a617ac2928401169e32f20bcc9c709ee06e413f89cb117a05e447f84310d9d05e64e384f7037226840298a5d134209fc4e5847f08fa05e421e41b99342271c000891d03ea22f436384f7076223fc029848913420ecc4e38001123a07d445e84f3088a110c220807900ee01d4240830f0d9e1e042f58bcb037606e2244c6c912710ece4e3842f0765121e2548d2084ef1b2413b41af8c7606ba06ec18f01b906fe2fb81be8293113c0a440b98d9202e20e2c44f038910c621882bc83831b1c0e042ab83aa0aaa087c5f5021d01462ff8050809f13cc02741278c7e049a001c0810005033e38880ce890b15c438e44798ae2142223bc5710ab911be2b8848488db15c424f446b8ae215ba006c58d0019078e0f1800c83a30744006446789ea0032231c4fd001911862b5800c88bb152c00644598aa20032225c54f001910ce38d800c884f13ec00643df8a0200320edc1db00190bf6389800c84df11dc6a840cf8e1e033a0bcc4810906112a000c459117a000447f82fd08fe109c006826f13960f7c2f5817905e6270c4d089bb0c761cb42368cb687bf030422c88bd084e09bc4e58433084e0f7c006445988b211744e180190e2e25aa22ec00111fe0bf40608267137618ec2fd8481090611f43698d148003000422cc9cb08af1c3438580ce80030bf40608001117a109c006844d13660f7e27783de889b0af451f43df884e00343748531013332f43fd88570131000622b82fd026626cc37480c1084e003429880010da6026438b885b138628941ef442f8e32003217ec9c7085e113447f82fd08af0afc4dd42fd85fa120c23f847d0182164422b89c30c7617b46b34457938e1c5438b80ce889b00644b582fd134217dc241847f0182113442f87df0baa08cc11e893906560e444a9444d8dd20262217c427001a22f417e8481090611fc23e80c1085e23fc4d084f30bee014c21e844b8f8e215c749442f801a271c060843108661204241847d018213bc2174433947e26ca218c48308fe11f42f586130c22270c4dd863b0b22359a217c5310da62a22213c9c70e320eca205c70b00190ece00c896a85fb272c13fc9c700321c344b5426f8e1a033a12bc1190355033e00c80cf12f2206402f40cf8dd225e402f800d04fe0e341d28d7f11ae156417e803712e6033c47b806f04de2b0a058c3b70161079e1fe824b163a2aba006c1e7124600344f0420196920f2412b404d840209b4026873485af087c12482d71b5d0aee15d82548543164444783c083cf0e9c0f3426789fe0d82078c1fd0d89003600688c303ce03c41338d8f07562392078c00d1186079c078833306220e5404b41c18da617d432182df0cd63172006c00d13b6102c17982a100d60a844e781c101a2079c29e800d13b600644b88a9f08161b4c1b084eb0e2e07f41798b0107661ba40ff822b04ce210c32182df066602ec1538d3d0d8a10043be8375134e188402985ff1842198c1348363089e08cc49f832b0dcd070600689db153e23940e08c051d65102e1d984270816277a213c0190e2e25c2205c1e7001a276c54f840b127e0d8c6718d7f06220ccc1d58cc0881700344ed8a9f0766097456b8c29084e00b405b88428767241400689db0c222d5454881f90042099a006c2a10b4e273c00c897103ce269c38b800d13bd0a861d983110542025a1d9c1e707561e0447242a1872a079a133c313062a210a0f3c1e7003225c20f3c9e10e1a278a0efc2111819071e6ab8b3c82bb0a0c362413f80b60542098c08d06f902ae16f8266807f222c40b400d880e17e431d8895131626dc3698793001a16ac09886b1109e2dbc3f4852d02b900363c986d30c76101c153800d074e248a006c8110f9e23943c984070bf202ac0298bc5087e108424b842d0382239460280ab101228744c589b7007e2b5c199893f06220c4c3648363012e003400b8bee807f20344188cc1067a07bc15c8667007d04c63c9863b0dd614f4472852d0262101c44a898b136e17e42f785ab19a61ac43de815d0f821fac3e6813f084a10ea0e0c33906620c4c660413f80a602ac09f892282832cac6a4872c824713dc51f8d4f14dd02160ef8976800f25dc0e0808508b61884045800707020de436183c7000a12d44bb89f3028204940918b010ae215bc5c7400792ee070404281df000e106432f400793ea001c49481c7000a079c15086c31bb613dc4f942a18c3e1884102c4a90d89079e22d82a10d86225c2698a7b0a0227ca042c1c112ee077c0f38007125202144fa81c781f2071a042c379081602143618897126a1464655408586f6) (ReplayFast.packedGroup 6 0x1bb438881d907d601741428013084202ae4f9890d02ea232a009c0d3149a13a2008c559055e30e457e84d50022004c0d4408b895224d2003c71105a615643308b8d0c3a188c37687110e1a15642008295083a061c0c282ab000a072c17883e907d6065c0b78d5d059a022c00386c31a8608cc526849309d613a42108637068637bc21a87d10f0a02ac486408581b21c3407380f9107a056c042838d13d235fc004859f063a0812042c8bf0436031c37080cf148a0c74042862f092617e40f3879514260f0419e820483cf086c1968b6b0d6616b440688310d320b7c0eec03d128d036606c891508ae25e206cc559006303ec01888970f0100c607d81dd042e00c406c8a4508e616fc20e40d98062156435d86e1195a002436f80d908ea286c0f941dd8f0203ec18a81470671074636d80b082b70bf40ad41b981f6135444b84ad06ca28ba0c5c4970d31056e2058978816b1b8c18e82b4803f12241d980b50ee20dc400f818b02b5068e1e2837c833b0d94198419b8952119c2684197834606e20aec0fb04c20ce4602812c82a3167c18e86c4829f084c19b413f861a291a08dc6fd0dfe0efc25040f1801203c2079c319170d034e26a82af0b6e0572065c40f03f60d3a04ec5630db232646b1809d00860722061c25905cd023e2fa87ac80f7069c235405b921a2994550807b02260ce201ec0f3121a0134061824b007a0744191808f00b6054203ec6490bde26ba01ec0f30646243403e803d1196046c6bf86db033a034c0dd80cb0486275c1d685331196275c277811f09621b1c543856108f2138a08dc0f3061e243402683c304860e0a079c90d011e0134061824b023627dc09f838501e60c5c370837d07da022c0cb8a35029e0014158411b9256066c1e1811a83372dec495415187da0f0c6bf411b87520fb417888ec8187046c02680c3125504fe49583c3117d03fe1ae80ff09a1046e1dd8c28811f26bc03e803d121a01341fc83cb011e24ac08d812106a9046e17b83f904ea046c36086c30f4e0d2c4f9863709ca13a4230849308f20fbc57d89e882370f2c5dc408f921a01341fc83cb061e2ee203ec04d121a126c6bf838d00b70e4c0ce403d921a00f40264059861e104a001c019007a3a9c01e811b157201f4419805b122a01640608151011e0fcc0cd824b0006021a047c11b16520f4c3618637167d01f601e8b49049e12c431b8ea7167d016e01e80a912f100f608d8dfb155e00f455c8d7f07fa05440a584ff1c92367c634892a807b00f4138805b026e0d5201ec07d011e092c01e83fd023604fc1af408f86da09ec02d8137007a023a08bc43313e501f603e813707860f9c02d8d7f04f60a14123834d0d9a36a41e788ed1c920e3c495407d965200f603e803d04f6079c1a483ec807f00bc141403d87f2073403e8117029637341b682750d8200f40ee802f0b8a1b1c1878317007e244c1ca8a8a807f0db411982f7062e00fc1c6895e807f00fc27f89e8807f00f4335803e83bb0db413a823305ee0c6418d830f0d8200f41418829002a1714060866b104200fe01f8e1480fb01f4139836c80fb079c02c807d09fe1e9a01ec24f07b600f41f8827b00b2016c3d381f6807b0f6c01e805b04f20f640fb403d849e2c3c25d81dd00fe1b0c18d83190236052c0168bdb036a00f225dc13702360f4a25cc4ad035112de0b48378894f23d44678e73120503f607e82ae813b02742bf449f83fa170a04ec09d0af9127648882a38a86234a11dc23b0545126e127832a892b0c545ee448f85e607f4159448b81822e12237c6c3062a00ca1afc137175a0d7a1bdc08d06f5078e5718a67185507460e881e3010d0ebe040846e86d300644b742a3823211aa0dcc51d08d505d6106836905be308460d872c81d30c3c36240d9814a259c0c24011801230e4192801080cf0c443708067012f05d454b40638e520a8a004c6e90372036400c8009044e115c546400981b2006464181b90916036400c800903fe03a435e86b9091e125402f80a912d21a1c16f85ff116a014c278806305e60f742e08421080210ec3e88785184209a467a8233075e1b3a031c0d9003206e4245849512d202a445a805f0bfe0b7c370809703fe018c1ac8930892b1c3406c448f81b2006407486e91c79026604c896e891700643748a8d01b21b8443c404d803225e2000c00100990bb600082ec8913000450543f780020fda0e4c0010391025600080948907000460941038002040a240c0011c4911fe0008d40846b000411a447d8002349a222c00117d5110e0008ca88883000453e443d8002318a218c0010f790ece00087da8613000439942dd80022f6216ac0010fad0a8e0008734851f38644eb4263849e2d2206cc0d905a903ce1318d7e81b306e411186e11afe1af419983930289018e18483b7047a0d8c5f840098dba1b7c2d38c1d0372196c0088009002603a406c8063106603cc622870d1d6103ce32d80f284171c3410541b9837200643748b57151909fe249866b1aea0a8c34b40f38dbe1b74370838d051d03a636f86dd0d7a1ae45c880e90b8e06e41988c4481d31b7436f8b910d7609fc16e855509aa03cc16a822301d2050a16ac1b9125503ce16e855501e61b3416a42dd8dba1b7c5c8827f0022004c00c88330e1a268a16ac6dd0dbe2e4435c8bde84ff1b7c36e86bb005a)) (q (ReplayFast.packedGroup 6 0x39e02786db014a2484097891b09e6124c343891710e2014c2ff80b10a62002c49280e708420f74363866b151203e421f8403081203cc3fe882f19e235d45a880fc81e714c424984f30d8e19ac54485630aca28445128d950dd618cc1768489046e03ca07cc5310db61f1c3e487cb10ae28943ff8c87197e1bac67880fc81cf14c4279872d02821f243e581b3144a1ffc4188cbf0dd6375431984290ac60bb46b8404f80322a346bf80a5124204bc07c89111236013c47885ff09e6124c48b88710a62002c49280ff01e608f4179835110021fac0738cf101aa0b7207fcd7f009e0b7c47840fd8c66028207cc04f11e2006448a80a5124204bc48d891710e20cac1198a8d05be03ce29886d30bfe014c279826d0efa1e0c3bf8a25100620c465f86eb085235c2027c019122a03cc4688a8d11f6246c05289210016249429886d30032245409784f309261a1c48b88711222190c364804f0dd6212c0868849109e2144429856310ae1f2c3f888031aea33c453f83dd035a04ac21080f9086d03ce00c83ab1519029648d84f3024a124c27b84a9021603f448986db014a048448883610c6e1b1c3358d3314de15840d38a8908d6149428d80ff01e6083a090c6db025e1a1c33b83b70f3e21741cf8360821713dc0848a6f0c6e04161b080a481fb13dc0978019122a03f40528911078631ec1958317147e0d846d9812115520b046998197157a11aa07ec0fd0f8e13dc05283611b6609f447840fd923613cc092833b020a1cb4478844d123618dc07e87a8820b049419d8421020a23c427b8db30319041648d849309e6049419d80530bfe10fc07ec40109ee12a45f040e79236006448a891710e202640678a8d1252002c492804f892614c436984f1096a1b2432186eb1096212442a884f10a2214c2b2856310ae1cfc3e587e90fe2200c0278d7516560f740d6842101ce03e62018ca10dfe2c8434a40e789e214546c040d98a621baa064c6c9077e110c11a8dba815b18ec5d040a58132249448d80b1019e24a431d85f9015622bc48b88710016248436980a5020614d429480d912221b241048525025e246c249891710e2014c05680c902b2345206cc91b124a02c405588af122e21c406789290c761b4c0058921014a040c294853911a214d4292812f092617e41d888f100a602b406481b30386328419384a9158635941d6820f007e09441a740c980a613cc2498d05100e1ffc39f87cb02da378a056c525123613cc2b08577095234cc2718d650842042420080c881572494055891b0162033c49480990016248431d86d3014a073a055c0ab013310bc04c40ab9236249405880cf1252002c490863b0dd202b46bb86d3014a0ec447886d312221b2448d800b1242124c31d85f90156036429286eb10a2214c3f888030d222e8437d82cf1b5a160206ccd6508022a92069c46b089e144c243407f80fe07340d3821c819f1c5c04c40ad815a02c600c8a8c815b0eb448889251236006448a842f0e2e24a436486d30c76002c49080a5076223c4055c00b124218ec369891710e202ac42d8a250dd6149429c813901de2342055c4930c7617e436986ff172619bc2b085630aca34cc21080ab0d321a3420285350dd6213c3e5880d087102ae5c985650ac61b4c37f866f105e20c451287cb0dd614d42b98b7f06410296494891b013f35d441684a91775026600c8914800319ac2fa823d0d96190c16f81c10d260ef41df882d107228743c2810b0001022e36984ed0a6208440bd4085825e02c202ac8ed085e021404588ef0132097455080548133239c471800b11b9022e38688ec810b23b45f2839111a10156532805514b2208a040c5631b0d01de29384c080df0adc082403193ee0ec4487401185ca27fa002c005135e00143868968800f19ac21187c50f86001c5718693013e124418483bf08fd001e31a8645055a361c16a40058132001401880070e1a00446e980578646015c465401184ba374c01e83230322232a003c5590e1a001c386855900de00445c6406f81f603bc02b88ae80231c3400887811255004638686bd148a022c49580110e6e085a018c55900de00c448a406f800a1564122806f05a225e2037c3230ab2100403b806f01ce12b42688081116a25e409783de8103039c2ac84ad015a134203bc8f71c0625e4282803708162a944b9406f864601dc419806f116a25e4097840a80df01bc317863f12e62b3c4bc406f92f203043748505006e01bc0998b0b12e6252c251821b0db60c0c150407781f215645618978802713dc01b400581b20014386801300ee03bc2ac82ab052a225c5ae892a80270364002815b00ee004a008c009148a156461c832501f603f400880a5172216fc0b28a2f06260ffa03bc009148a0c942ac892b1bce03ec07e84ab15fa33cc69c8a2e80e713cc4654013801e004c6f784931256016c46589e905be084402ec63f17a23082009c559000f001c495400f8e2227ca003c15d0371001606c815b0ab20c8c042870d0e22001c52286bb0dc2002436f84d5052a061c0c282ab03960bc40ec83eb032e2c6403b84e9000a003c210863700ba08c4055824d04f5001e6e985590116001c15780a5187200445c8816507fe05840a484ab0dda004c0c380730102029c07983d507d9004e2ac8c390e1a022c0088b91055e12ac2df85bb032e) (ReplayFast.packedGroup 6 0x47407d841919e6065e1d38084831b1b14372812a823b375c0f3811c82e709742fb82e3135903ee07d8019027217fc0a8c933135d04e672289f281f7006434380ef83ce0a0412240dd8a920152069c45d15fd02762018488812b0bbc1f6405192d201444bd407185b60b7c4bb405183b625da024c1e70099005648681e7002900de07d80548063243401880371afe1c3402440379b8e2a5c016803710363014386805100a900de01b8903153e241c0f380150e1a10bc487800b11f900de25a803706de129c00c88f70e1a01461d5890e806f35fc01b8049872a243a01bc019190500c600c88f6800f00dc028800703ce00644bb870d13ea04e45804007806e12d400c800704161c34054804e800f014401b8007009e01c401886d30c760364427880d112601c40288031006e001c0278b370c761b4c06c88531006213c40688550f32212442b800b0a62030400c81250772221c4b4821500920d144e483a9081a0e546bf8dfb126e2cbc06684bd013a0fda018c071006e00c4028407f8182063406e8d0480e301440388037000e07ea038c019085e25ea003c019024a0264003842e80df0a6c2b283f4800f18fc01886d301b221443f8884f101a212442b800b159a049400c80990b4e25f444386cf0bd6001c1dc834505be038c31c8ca702da27041ca8499092219bc6bf80a11bf631cc5c981c300aa0efc22184450e4e055c2884007910e25f442b8a210d8e164414f8b5f00ca01bc0038936806318fc27f89b10926366c11c803080a313fc10b80510e1a014401b84b5003202a4105891480a300644bd89eb085e079c4fa801912f600dc133866b0c6e1b1c4d8899d114e04942768493057e07a403f890f021201c44a4823d01a6013c1ad830119c609f424585990ee61dec3c887e50ff620b43cf86ab0b2e2d4442e806518d602041df809500a1034e11e866b0be60b7c6b8882d143a05cc1a385611afe13841098a96806f08c40fa8231042e00dc2d381d701a600644bd850503aa03bc0a984a91575034e1d28054806f08c42828217006e1c34118850501a6085c01b842f03ce27d44f583610c6e12a46998a6f03d22cfc08c87d308d6146c420894902a20d6c0cb4037803225ec01b814083af03040eb4231842e087600c8e3c81a7085c00c8e3d042e006428281f501a625ec47b8d610816048c11d80a481a7085c386890f0a0a10bc15f8123014a04640694217872a35fc1d3804f18e6083e1d5805483eb07d402740a5814a34ca002c399074a001402a4209889601520edc2df0c861d8a099c1db00ab0154476410586262e1a081c3090ff102ae512880b1a1a19246d1409f83fa00246148ad701d202ec109405580aa23bc386820e80ab027c47380ab06c2109c0f388eb0c86015446782df0da602b447180d910a21fc446e8105174102b61798a3e815702ac217820e8157079c475864300aa233c16f86d30d36158446e863708a634cc471409f83ce23ac02a88cf085a083c1d3804f013e22ac46e81e711d610bc00581f511c5027e46e8055119e08440f388eb0bf60b7c04f8c210efe20c41d080ad085e235a04fc055119e079c47588d910d20dac46b842f0016040c55288e30a4a1004168407f89ca139c257807f08d50156107842f17ca237410481e711d6015446a88e70c76027c469838707860c5c06588151ae9027e46e820911ce079c475800b11c618ec36980ab11563a8c04f813281570cec10481e711d62374473800b11c604940554209841e2f94104839511aa2a5c0fd420f8032235a104c227009e082422b88ee8413089c0fdc3a7009d07de1d786a083e70edc6bf41e78d0e006438b805e839f0e4c6bf41c3928224dc0458948802b005448541b9980a33ea0d9cb4712d106b61cb8d7e8353017c38b8190834b0edc13b419799c635fa0cac9f3003239120c8c9d513ea007c0c88195075623aa0cac1a5180a0b8419c419193ce04e600a890b011626b200fc9f3085e04e200ac01513e5007606b86ad0dae1314234801d003d005609c8193125200540c888ea83270f5c5514015980a2a8472b8014832327cc00c83ab1c8906360ca819282f71b5c66140519ae201446bd81c9106905be38688ca82c3232c386816082db0b7c6b741658c7e2f4a0b0c019116905764f58611121d043e2fa866b0926124451088570102043c37e86ab0dae173c2188d30821f17d43358493093212442b2847d0b2e0284156810e82b70f1c25b415995362a7c170875d067105266e38d7e828300644b941398032017a08ec11d13d104ae1ca8d7e8243307c4f9410d8c9e0dd41b38b90821708ac679410591ba17fc47540ff953e2a6c72480fd9d620ce207cc1451b8d039e1368bcf1ae1017610885fd05be124c02e40cf934a14c44d840b1896a089c308806a815713dc57980a59a9e28fa04cc0a911690216495804f809e033c494404f8132013c45784ff015636cc02788af010a13fc055863703d202c43698019122a23c405289211a6612a46e88a6f0ac201fc3e98911021231ac2358829047a218c28d87a502a20e2a052c91b010a11ec05840858162013c457891b020a1414490826700162492027c019151a013c36d80a5124214c432186eb144a02944908531009e1b6c48d812501ce23c400589250c861bac4248611105e35d40fe8085122203ce131824f0745))) (q (q (ReplayFast.packedGroup 6 0x5421940ef822a20f206fc2651b8d022e07680371181005604583ab002a0652045c171002a006409c86e901be064200ac0ef0756005203ec32b1b8e0944089401581de079c0b8801501be275a00ac015011603ba00ac1710032091407786d3016219240f3801500b6275c06c884f101a01f416b8145150a055203ec1e700b6275c03e80b081df0064077408b8162079c045417f8862110a0b8c085074e05c2045c08b135d05c600c81411c8a0064007824482b7232c4d783631bf1051e0ea80ed0666371c19c8313045e008c014814b017a015428c8b18828327dc0f389f48167072c059413181ca03dc0d841238e62120a075c0eb06fd0406124811281d3006406ac01312f102c6058892501aa0e9c4f540d582821c344f4409d89de035c060882d105e215c508830501021dbc26480d5040e0272058c0b113d1034e098815f010d02ce0eb8086816302cc4b9842f01a627ac07480b101bf00dc1ca81488163274406989eb0162241c0f38ba313ce1b4c06f80d881d3034c1d589ea81bf21443f881db135102c606989eb01be02c454b839512b5037e06989eb062a0ccc1d580e481a702cc3868972817711d40c240b387ae0502058c225043e2082056c9f313d217e44d740a9800e27da052c11b030102662668e96811304ac4fb4071946a0b14159405f88b6022414c815a80a335fc1c68084805b116c0b3816b02620e040eb829918de0602009c02d122a004c47c402d805a0da406f805111ee00b41b480a903a5014602f8051028e071c028c1e7015a02c405980a512e60bcc0fe81e700e2004c4bd805f0c8602644b4805100a6124c27988391b7a1e1420085cd1841029605881e700e2004c4bd805f0c860264052802d06d225a402980b6816702645f18969016202cc49881e700e2004c4bd805f0c8602940168369016e25cc17981fd0da61b2425480d30176252c0e883b70ef6317413686670466123a05dc02d06d212a40fe80a50622030c1028bf90a2e06f205bc99504221df440580ab075616cc292803709ad02ce01680df06d102c604c802d06d2037c05940a5805a13dc1b44083872a0eac01b81488027020c0168369002600b41b481e7081602c427b80a506521b3a058c099081625a4279805f092625cc12d863f005a0da40f384a909ee0ec447b807100a601746de80b308020c3c16883e115ed02960168369014a048c0d3846b089e1514243407b80f61392016c02d122a12d4105897b005a1932041c457122900b6041809900be079c05880c702020c3c61480bb12e600b4550833d03da07bc47b8e7f0bf625a4278805303be101c40887cf0fda10ec215842109460ae407482cb1c3e0f42016c02d045e20cc05b8058817702c40808c29005a0c3c04180ba820302c40418101005a0cbc0b889730177088c0bf883301760eac078897a82e302c408081ff010607141d88aa102fe109c04c81b300bd040604c80b1010602a425a8171057a2a84198817f062a0c44080894b004225cc4b4805f168e0e5c22a4171813202cc02f81e711ee01c40ce8973048205c20e2c05f013202cc47b81e700e205c20cec0b1010612d4179849f008e11cc74b40b18672026456b80b300be079c0ff80b111ee01c45428333062620cc115897302e318fc0b8417f81ee03944194147885a25ca058c333062a051a041c63712d202a402f817f010602c44b9863f0bde0714404880d106235d4237840b12f61b4c5dd8c9b033902c6058817e810705fc4b48083038a07e44b941c580be18fc2f7880d106235d462a408380be19ac6d989730c7e17bc04188090926102c4bd86d3053d05fe0f3817f0d9e07a4194417f91ee31540bf805f12d2366c0e2897283d323dc0e3c17f038b0d64614417f92d202640f3807100be19ac2f98637126202cc11e82ff0ef61dfc510885704fa20c40e281091ae21aac2138c6d09cd05c60e38968820305c4080405582fe01520c1c18300a906160c280548303060402a41d988b201520e5c1cb00a901b6036805481d703ac02a40f781ee01520ebc1d900a907560ea805481cb039402a40ed81da01520bec55b00a9059e0b3805482c705f402a415f82be015208dc16300a900061b18000821f1b1c08740f38d92046a001c00301e505962fd816482db17ec0b64077894a01da0e2c6cb1475053e361814e811f1b1c04741bf86c606fa09ec4ef0279035627880d483731b740dc410783ce193a059c0b3020e25e20dcc65315a1063634b86930926190c4d84187935e079c4d6417388a2071208ecc7100a902f60c3805480f3047403c8019017a079c056818d009e1c340c881730bfe04ac54f8dc70372083a0c6c3a7017a00640b9c9330bfe3912090c053119502f6090801912f23a2c03c85eb0e2227dc1d580550e2227dc0b98085025607f4188819f017a3ac423280e502c6193c1ba804b1ad2287a0b9c7110fcd04d61858a9681f7271402a40ad982e25da03cc11d00f205cc056812080f301e404283a701f501e600c8687048a10cc08e81e71d1617ac0c6849f0446044c1ba8419097233cc75881fd04ba075c0f486c500f20b2428b813509ba13420f4c11315ad075e0f3849f0446044c1ba8415172204341a08ad703870aec0fb8254831b04740f3864f09563a2c0fe80fb031a047474581fd01f617ac35e81c30b8a065c2598eb08387) (ReplayFast.packedGroup 6 0x1f40518afd01c10066071806280270064009406380c627da0b9c20d1ab5018e1d3806282e3059c0c1406380c6042e09b8a3e80c727dc0318085075603ea002c10b000904d609a800482bb06e4002409b8136001204fc09f00090416082800480bb01740ae4107820e001207fc0ff000905660ac800482df377c002414f829e0012078c0f1000900260048004827704ec002416d84de00120b2c3e50009056e1e6800482af0b0c002415583fa00120a6c375000901ae03580048293078400241478712001209cc357000904de1798004824f06640024047808e0012025c04b0009048620f8004823f067c00241178406001208aceb1000900e601c80048037006c002410d93360012080c14d000903f651480048147028c00240f5953e0012070cde700090086010800481bf31f400240d99522001206acc390009033e1a88004819b2d5400240cb8ca6001205bc221000902c61148004815b08ac00240ab84460012049c4170009020e32d800480fb1064002407b8b82001203cc5c7000901de2e4800480e71844002406f844e0012001c0030009018e002808500c6232c09a808880cb001454d80fc80c727dc0318085075600dc0328209033501964a3812500ca190c04482df006e01e4188833703fe056a032c03704ba27cc044800503c207f40b98311066e3ac40b5810d0252041c1a081c280c7001409281fd010a24341618afb044e33cc19a81011aa501762d3800480b7352c41c4059860e0334196404981220c82021c1b718a202e40498440807f10bc08b401585d6062a008cd43007e3592006cba9001701ec270400580320354006842f000a006406a800b00220eac1518005002a02c402183951afe0eac008801901aa10b412e830f066630a407b832b04a208ba008c1970009002e00283a7010a020c0588043002a00141d3808504ba006406a80110016016446083ab028d004600c80d50162010c00a85fb000a0e9c04286d30dd20b7c108825d0c7e221c4be89a5019e0e5406c81af015635fc424884f0fda20bc42d8dc7101a00440c680c71a1a0d14653866f0d621204672843d0e4e22ec2888157028d0016006801901aa10bc00a80b1008617ec16f8211001a006406a863f009200140038073092605944168839105e20c442b878510161f2c4e0807d119a2524029872d04d208cc696832b075a04dc6bf809103c629ac6438b02800b0054021800d0162021402d84b5000e01cc00288cd025e0172024c043001a006406a800700e6012402cc01501620d8c02e4043801a006406a842f015a01dc04180b1002a02b4021800b00ee00c41ca83ab0229010e00a80ad0da61ba403b8031001a006406a80b10c7e269406780d91092288442b8043126e0c3c06583ad079201941d882bd00b2093c1cd84dd023e0e7414940438162005431f80ad0da603644298803109e1fa4424885712fa221c03b8031001a1b2403783b109d6010c56688bb19e236541ca8d7f152e371c0ff80c70f5e2dcc07080c5082232845e080630d62186a031c289051a018a056c00d00320354217807700620034056844d0032035403b800d006202b405b8015016218fc6ba882d095213dc3868bbb01be327205bcaa114ca0a4440240ad801a006410e8933002a01dc018800d003203540588493015a0ec438684ff119a2d1c16340ad8162005431f823880ef02141d3800d003203542178015001a01dc04280b1015a243c4d8849307de1132056c0e300ef016c0068019085e035202dc08500e601f4058801509260fbc006805b043618fc4ce89d9080e049c72984ed00ed01f600c80d50e1a0032039c0191266003202dc0b10bf2115c4d8400d8032035400a80b1001a01cc02d842d072a35fc07a8085015a01f44a340ad802a02c431f8687015a01cc374805b05be0e546bf80f5010a00341888b5d024226bc465805306c6119c05b41218d0e121207ac3a700e5016e039800d074e016c0424073803203544fb82fd002a048416f800d135e1a1c05680b10c7e124c34c88390e7e04e404280f5128e0c3c6148ad716ba00dc08988cb00e607bc02981bb04bd03d600c80d50272021405880150d0e02b409082110c7e0b7c12e800d02b603d40a38dc7039d04e600689f7096a0012090c00d13ee12d402d80a681c712d4053c005010900364d780150d0e02b4451899900320354058863f13ae04e4369800b074e02140a4825d085a0b7c0ef83950c2e2024408880d1afe0eac42b87cf109e20c40998cbf0dd6038c0b68c410a4a14b424684970cce328416a843103121f0c0068121128e0cac1e1835304a60fb40a28087014e02f2090c6c908862e4a006c0b10ac2003421284eb08c604845e2414982720eac09c83a702ee021209cc9d7135e006406a8015016227dc09c8d9b05f904e64fb801901aa0bf44eb89af002a02c409c832302ee2d1c224413993ae26bc2768015092604e405884070d0e02b44cc863f010a086c0938e5300ef2044406866f0cd21f3c3f68803106210d403b8011084a2c0c3e085650e5e10c209cc01901aa27dc05880150c7e26bc4eb85ef101a20c46ba82fc822b35fc0a48a9701ca391a037c6c910a21fc4427880d1092215c51080150da602c431f866b0b2217b47138c6b047e1a4c348808100dd01260b788cc803f115c48740158092005400f40498092)) (q (ReplayFast.packedGroup 6 0x24340ea89af0be626644518009000a00846bf88370046200c1358dd502ba158414b80eb00660bd45d2806d01de0f3a019c1d5011a034c043837704ad00b6001890d03aa26bc33580090de618bc0708d75095e20b442b80051afe059c031898907f215843a583ec802f003c00f89af09da02140668009096a232c147812f074a00b401e801702e6083437989810ef900b600189af003e021400788cb019a04bc1d285f30cd62664451802d0a4a301c30c809d04fd00b60018947019a26bc00f8085001e232c25a812f074a11e400486370de618bc0708d75095e20b40d28d7f006600b2007c00f019900ae00186c70cd602042498d75006a1a5c03a86450c6a0b9423f84410142063c682402180061b1c3358081092635d434b80750c8a18d4172817f08fd007e05380cc802b000c33580148033000c1008a38802f038400b8050802b043c16f86968027000400140059c76000e00a8013002a1c3400a81370d9e13fc00a813700321b3c275842703ce00140c88003003e14cc1d588cd136203440dd849316561ff44008a1109921004023806f00620b7c2ff80ce803f0eac4ec4019802a013c1d280038042000c0748015026e1b3c0aa8c2915ae03d401280ad026200aa001c015026e1b3c27f80150026008409b842f0d9e000c027800502aa0e9c0a088cd003e26c4097820d05be05d400c84210c5e0104228804a8043008400a8137000a055407a806b004a01bc05680be80570fec0204025862a03941994021802a004c0128021085d009600380148043001400a804f004a010c0a08e91119a26c406b84ef00420594487842102e900864a48015002604dc0f38005008a02c4010815b008e04e4126802b0126198c059845b01c602f2022c015002626c40a0899d114e001402780c1026e05540a381ff016e2dac42087910f2e12c450e885703a21fb4401807f1afe318418f811b0d8a030c3688a7900e2117c1bc83ad00d20122021c1fb002900960028015009e0e9c4ec4015802a009404f89f7004a0054017c3ab18522b5c0728114804b033401282fd009900960268015004a009e6fd8050804b00144eb88cb09de021400a803d04ba015c14780cd0e2227cc16f820d001226bc0b980190efa18bc58f8304802f0c5c1e1811c802b005c02682fd019a005409a8088803703b403240158112232c017890d13ee1b4c00289d7009a251c4cc88a3002e26bc278801b0a7a03440128643002a1bac57380c4804b005c01f401b805e243446589af00860134066894706c627dc36980170266006c4f98a9705be190c0ff81151842009c17c877c80370c4400281550292041c08f801b0049010e02680cd119600bc48689f7128e00144eb89991146005c2858045135e01544f98643002b17fc27880d10a7a0d8c36986c90dd60a9c69e884908061d94417885b017200540214055862200140aa8149023e05ac08a40458dca116c1888167012d00be05180cc805302b419c402781ca0292012c00502aa01ec025812d0056076408d8182802b1b4c22386330cd205ec00a80f3077e040a011c3c50129005e05d8009128e00144eb8155009a1c444f9801701fe028c465890d09de0d8c16f89af08f2124c2ff805316f2008c6bf8495022a009431780e10d3212bc0d2882c804b0024379807902fa100404c843f029e06943e34023809a008c070816700cd008e66f817d062200240aa849502421d7c0a784cb00f1005e0288947010a02ec01783a5135e013438889f300be24342ff82df010a0d6c1068493000a275c00489991146075401386f3180e05f4236804501d6016c00b80090de6037403081d50bfe0d6c2498025020200a401180550106057c361837708d6057433382fb067e1a5c2748087105a20e40848091143a1e641da80590191009600b80090de6037403081d50bfe0d6c24980050056009402a815f08d601f402c80830d860ddc0ae866705f60cfc34b84e9010e20b40848091143a03241da408383aa03c40a984db029501f627686c90f221e5c50e88570f9e1fb4401807f00f9016e20d822d020101160048297063a02d46c5815d06f60f9c0b18667015e1a5c022805a804f020c07080dd004d018600481050de5017e004800502aa055c03086f301c205ac0b7810d01be04ec02f83f880c31bc4082402f935e001404280bb009a1c444f9894713ae228c46583a5005e24341068372805f055c0178c0701960412017c009000a1bcc070816b005a059c0b781f1024e00bc0158184804f002406a86f3025218bc0b381710302018401380c703e22dac1c08795050e1e341544105800a05540a68471009502ee066810513ee0eac48686d3000a275c29889af021627cc05d812a8217076c3218a6c81770c4400281550292047c0558115024205140b5811b0dc6041c094807b08e202ea082c9f704ba033404d81ad02ed038e0b68476819b065c4fb40bf87f60b22051c157019a2a8406c806f062a00840f2812680fb00243798525197205f404c861900121bcc292800502aa100401584c100aa128c356815f01e20ddc3168667067e1bfc37e8087077a3a7c0488b0280930eb4024808c80c71b94257828b039a04642b68169035500b60168167034500ce27280bf006500662ff8df8800b042c031800902aa006403e8005040901f60048155095208140828cf30226) (q (ReplayFast.packedGroup 5 0x1c00480ff0003000c008800f0012000431b83d70e1a24cc72288cd133a19ac2f9849309e6008c0058a11043a0014572853317f6034409e82df0992200401884010fe201bc0bc8076800b00140044011801e0eac00186e9001200041eb80fb004a06a46148ad701ea190c05682e908a62012007c001001230a4000833b03ba097400480ab015a006408a400d801200bc000400581ea009442081a100510006000800501520014004870d01fd00160008005128e1c344a44005801a00040088013000617d411e866b0d8e0024007801505be03d46b8882d1442215c2e880050b1e07ac6bf4015800617d411e88cd06c6014c16f80e6802300040088013885e005a008c0090062026c6bf800d000a217c3f88003001a000400785f304fd003e1eb8150801b00040a08711032900060018009001e00440008007026a251c0f981c08003002400083ab05450006001800f002217d4335800d0002004c0ff864305be1a4c41c8785037e10bc4654013801e0044001800903820edc0884001800625f4443800111750046006803e801f0eac0068009085e05da006c3ab00060024006800f064612740768333067202b451583b7003607040f38158801b0eac001800d001e17dc36986c700120044335864303b6114c4168a2105460b64047803b0216004c29288cb1182022c56140118006002437486370022079c00f8190802303d407c8088801f0eac004802501ea00e419c803701ee04c4035881b028606d40398128801b24dc1d58009001a22ec0768a9b01ea0ce40568804801b000c00688fd110e25f40008186801b002406c8aa1004a33f2004c00d000e0022006c00d085e0022006c009009e0e9c0068161119900360088021001a002402783a5000604bc004804f0be60e9c01388a7133a0074028802b001e243c3bd877f10620052015c3e301660f0c18b83ed17720fe2013c70d0011007600184f30be60e9c33580c1114e26744ec89490046035c1808a0714220cb4630827f053a07fc10682a50432081c416883900ba1cfc07e801d0c3604fc091809c8043002402783d7074e24ca008c0090326013a006c003001218dc010800b9a6612a427b8a3f0016003428d8011022d008600180090c6e007e25484f7001a2fdc26840098012065c00bc2fd13ed003e487892d02e626c2004c01f019a02140078017004e000c4d784ed092617cc335894700420e940044023800617cc3e487fd105e216c015402180060b7c718823d01b61a5a004c003024a26bc24985f30cd6228c1eb802d0a4a0024430885f10061fc42c28dd50d2e01d42b282e5039100260018687005a05f42368c070a4a) (ReplayFast.packedGroup 0 0x1d200042178017000210bc00640018002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h22 h30 h43 h58 h60 h63 h64 h92 h100 h107 h122 h123 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z865 22),Z1712,Z2674⟩,⟨⟨(R u71 Z321 71),Z3912,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1020 u92 92),(R u37 (R u7 Z1973 7) 37),(R Z2856 u127 127)⟩,⟨⟨Z488,Z3989,Z488,Z488⟩,(R u57 Z1239 57),Z2261,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R Z701 u94 94),Z4082,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1498 u94 94),(R Z2459 u64 64),Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1765,(R u101 Z2734 101)⟩,⟨⟨Z360,Z3932,Z360,Z360⟩,(R u30 (R u22 Z1090 22) 30),(R Z2059 u100 100),Z2908⟩,⟨⟨(R u107 Z538 107),Z4025,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1282,(R u101 Z2322 101),(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u71 Z745 71),(R Z4103 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 (R u22 Z1515 22) 30),(R u121 Z2525 121),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z938,(R u37 Z1873 37),Z2767⟩,⟨⟨(R u65 Z428 65),Z3951,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1167 71),(R Z2138 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z573,Z4044,Z573,Z573⟩,Z1364,Z2356,Z3351⟩,⟨⟨Z775,Z4123,Z775,Z775⟩,Z1574,(R Z2588 u122 122),Z3644⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,Z982,(R u37 Z1906 37),(R Z2802 u86 86)⟩,⟨⟨Z467,Z3970,Z467,Z467⟩,(R u22 Z1196 22),(R (R u107 Z2217 107) u123 123),(R u121 Z3138 121)⟩,⟨⟨Z629,(R Z4062 u60 60),Z629,Z629⟩,Z1400,Z2382,Z3430⟩,⟨⟨Z803,(R Z4150 u60 60),Z803,Z803⟩,(R u30 Z1617 30),(R Z2641 u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u22 Z871 22),Z1727,Z2680⟩,⟨⟨(R u71 Z330 71),(R Z3916 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u22 Z1027 22),(R u101 (R u71 Z1999 71) 101),Z2862⟩,⟨⟨Z493,Z3994,Z493,Z493⟩,(R u57 Z1248 57),(R Z2275 u100 100),(R u128 Z3301 128)⟩,⟨⟨Z705,Z4086,Z705,Z705⟩,(R u30 Z1503 30),(R u128 Z2471 128),Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,Z1819,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z365 71),Z3936,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u22 Z1099 22),(R u121 (R u107 Z2093 107) 121),(R u57 Z2922 57)⟩,⟨⟨Z548,Z4030,Z548,Z548⟩,(R u30 Z1300 30),Z2332,Z3321⟩,⟨⟨(R u71 Z751 71),(R Z4108 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u30 Z1519 30),Z2560,Z3591⟩⟩,⟨⟨⟨Z156,Z3873,Z156,Z156⟩,Z947,(R u37 (R Z1888 u5 5) 37),(R u22 Z2771 22)⟩,⟨⟨Z443,Z3956,Z443,Z443⟩,(R u71 Z1174 71),(R Z2143 u58 58),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z583,Z4048,Z583,Z583⟩,Z1378,Z2365,Z3384⟩,⟨⟨Z779,(R Z4127 u60 60),Z779,Z779⟩,Z1584,(R Z2593 u122 122),Z3653⟩⟩,⟨⟨⟨(R u22 Z266 22),Z3897,(R u22 Z266 22),(R u22 Z266 22)⟩,Z993,(R u37 Z1910 37),(R u63 Z2808 63)⟩,⟨⟨Z476,Z3975,Z476,Z476⟩,Z1200,(R (R u107 Z2222 107) u123 123),Z3158⟩,⟨⟨Z641,(R Z4067 u100 100),Z641,Z641⟩,Z1408,(R u107 Z2409 107),Z3436⟩,⟨⟨Z808,(R Z4155 u60 60),Z808,Z808⟩,(R u128 Z1642 128),(R Z2646 u123 123),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z877 22),Z1732,Z2688⟩,⟨⟨Z334,Z3921,Z334,Z334⟩,(R Z1049 u5 5),Z2025,(R Z2880 u64 64)⟩,⟨⟨(R Z519 u43 43),Z4017,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u121 Z1268 121),Z2299,(R u128 Z3305 128)⟩,⟨⟨(R u7 Z714 7),Z4092,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1507 30),(R u57 Z2490 57),Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z915 u86 86),Z1831,Z2754⟩,⟨⟨Z387,Z3943,Z387,Z387⟩,(R u7 Z1139 7),(R u121 (R u107 Z2106 107) 121),(R u57 Z2926 57)⟩,⟨⟨Z560,Z4035,Z560,Z560⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2341,Z3327⟩,⟨⟨Z764,(R Z4112 u100 100),Z764,Z764⟩,(R u63 Z1560 63),(R Z2566 u58 58),Z3614⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,Z958,(R u101 Z1892 101),Z2781⟩,⟨⟨Z453,Z3962,Z453,Z453⟩,(R u22 Z1183 22),(R Z2166 u122 122),Z3105⟩,⟨⟨(R Z597 u92 92),(R Z4053 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1390 u92 92) u123 123),Z2370,Z3392⟩,⟨⟨Z794,Z4134,Z794,Z794⟩,(R Z1603 u127 127),Z2616,Z3660⟩⟩,⟨⟨⟨Z291,Z3903,Z291,Z291⟩,Z999,(R u101 Z1936 101),(R u63 Z2817 63)⟩,⟨⟨Z480,Z3981,Z480,Z480⟩,Z1215,Z2238,(R u128 Z3198 128)⟩,⟨⟨Z652,Z4072,Z652,Z652⟩,(R u30 Z1457 30),Z2435,Z3449⟩,⟨⟨(R u65 Z843 65),Z4160,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2651,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z881 22),Z1758,Z2700⟩,⟨⟨(R u7 Z340 7),Z3927,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1072 u69 69) u86 86),Z2031,(R Z2885 u64 64)⟩,⟨⟨(R u107 Z526 107),Z4021,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u121 Z1276 121),(R u101 Z2311 101),(R u128 Z3309 128)⟩,⟨⟨(R u71 Z736 71),(R Z4097 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 (R u22 Z1511 22) 30),(R u57 Z2503 57),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3832,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,Z1841,(R u22 Z2760 22)⟩,⟨⟨(R u65 Z418 65),Z3947,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1158 71),Z2124,(R u121 Z2939 121)⟩,⟨⟨Z569,Z4039,Z569,Z569⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2345,Z3332⟩,⟨⟨Z770,Z4119,Z770,Z770⟩,(R u63 Z1568 63),Z2574,Z3618⟩⟩,⟨⟨⟨Z181,Z3881,Z181,Z181⟩,Z967,(R u101 Z1899 101),Z2793⟩,⟨⟨Z458,Z3966,Z458,Z458⟩,Z1191,(R u107 Z2198 107),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,Z1395,Z2374,Z3408⟩,⟨⟨Z798,Z4138,Z798,Z798⟩,(R u30 Z1607 30),Z2626,Z3666⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3907,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1012,(R u101 Z1941 101),Z2833⟩,⟨⟨Z484,Z3985,Z484,Z484⟩,Z1228,(R u107 Z2253 107),(R u63 Z3230 63)⟩,⟨⟨Z679,(R Z4076 u60 60),Z679,Z679⟩,(R Z1494 u94 94),Z2442,Z3501⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1692 65) 101),Z2659,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,Z866,Z1723,Z2675⟩,⟨⟨(R u71 Z322 71),Z3913,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1021 u92 92),(R u37 (R u7 Z1974 7) 37),(R Z2857 u127 127)⟩,⟨⟨Z489,Z3990,Z489,Z489⟩,(R u57 Z1242 57),Z2262,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R Z702 u94 94),Z4083,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1499,(R Z2460 u64 64),Z3514⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R u65 Z64 65),(R u65 Z64 65)⟩,Z899,(R Z1787 u43 43),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z361 71),(R Z3933 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 (R u22 Z1091 22) 30),Z2064,(R u57 Z2919 57)⟩,⟨⟨Z540,Z4027,Z540,Z540⟩,Z1288,Z2325,(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨(R u71 Z746 71),(R Z4104 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1516 30),(R u121 Z2529 121),Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z943,(R u37 Z1879 37),(R u22 Z2768 22)⟩,⟨⟨(R u65 Z430 65),Z3953,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1169 71),(R Z2140 u58 58),(R u121 Z2944 121)⟩,⟨⟨Z576,Z4045,Z576,Z576⟩,Z1365,Z2359,Z3352⟩,⟨⟨Z776,Z4124,Z776,Z776⟩,Z1580,(R Z2589 u122 122),Z3645⟩⟩,⟨⟨⟨(R u22 Z259 22),Z3886,(R u22 Z259 22),(R u22 Z259 22)⟩,Z986,(R u37 Z1907 37),(R Z2803 u86 86)⟩,⟨⟨Z469,Z3971,Z469,Z469⟩,(R u22 Z1197 22),(R (R u107 Z2219 107) u123 123),(R u121 Z3149 121)⟩,⟨⟨Z631,Z4063,Z631,Z631⟩,Z1402,(R u63 Z2385 63),Z3432⟩,⟨⟨Z804,Z4151,Z804,Z804⟩,Z1623,(R Z2642 u123 123),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,Z873,Z1728,Z2682⟩,⟨⟨(R u71 Z331 71),Z3918,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u22 Z1028 22),(R u101 (R u71 Z2000 71) 101),Z2866⟩,⟨⟨Z496,Z3995,Z496,Z496⟩,(R u57 Z1250 57),Z2276,(R u128 Z3302 128)⟩,⟨⟨(R u7 Z707 7),Z4089,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u30 Z1504 30),(R u128 Z2473 128),Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,Z1822,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z366 71),Z3939,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1129,(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨Z551,(R Z4031 u60 60),Z551,Z551⟩,Z1302,Z2333,Z3322⟩,⟨⟨Z754,(R Z4109 u100 100),Z754,Z754⟩,(R u30 (R u22 Z1520 22) 30),(R Z2562 u58 58),Z3608⟩⟩,⟨⟨⟨Z157,Z3874,Z157,Z157⟩,Z948,(R u101 Z1889 101),(R u22 Z2772 22)⟩,⟨⟨Z444,(R Z3957 u60 60),Z444,Z444⟩,(R u71 Z1175 71),Z2152,(R u57 Z3014 57)⟩,⟨⟨(R Z593 u92 92),Z4050,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1381,Z2366,Z3385⟩,⟨⟨Z787,Z4128,Z787,Z787⟩,Z1585,Z2594,Z3654⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3898,(R Z269 u5 5),(R Z269 u5 5)⟩,Z994,(R u37 Z1911 37),(R u63 Z2811 63)⟩,⟨⟨Z477,Z3976,Z477,Z477⟩,Z1201,Z2223,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z644,Z4068,Z644,Z644⟩,Z1411,(R u107 Z2415 107),Z3437⟩,⟨⟨Z810,Z4156,Z810,Z810⟩,(R u128 Z1652 128),Z2647,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,Z878,Z1735,Z2691⟩,⟨⟨(R u7 Z335 7),Z3922,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1060,Z2028,(R Z2881 u64 64)⟩,⟨⟨Z522,Z4018,Z522,Z522⟩,(R u121 Z1270 121),(R u101 Z2304 101),(R u128 Z3306 128)⟩,⟨⟨(R u7 Z723 7),Z4093,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 (R u22 Z1508 22) 30),(R u57 Z2493 57),Z3564⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,Z917,Z1837,Z2755⟩,⟨⟨(R u1 Z398 1),Z3944,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨Z563,Z4036,Z563,Z563⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2342,Z3328⟩,⟨⟨Z765,Z4114,Z765,Z765⟩,(R u63 Z1562 63),(R Z2567 u58 58),Z3615⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,Z961,(R u101 Z1895 101),Z2784⟩,⟨⟨Z454,Z3963,Z454,Z454⟩,(R u22 Z1184 22),(R Z2167 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z598 u92 92),Z4054,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1391 u92 92) u123 123),Z2371,Z3395⟩,⟨⟨Z795,Z4135,Z795,Z795⟩,(R Z1604 u127 127),Z2618,Z3661⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3904,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z1002,(R u101 Z1937 101),(R u63 Z2821 63)⟩,⟨⟨Z481,Z3982,Z481,Z481⟩,Z1217,Z2241,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u30 Z664 30),Z4073,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1473,Z2436,Z3451⟩,⟨⟨(R u65 Z845 65),(R Z4162 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2653,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z882 22),(R Z1760 u100 100),Z2722⟩,⟨⟨(R u7 Z341 7),Z3928,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u22 Z1077 22),Z2033,(R u128 Z2887 128)⟩,⟨⟨(R u107 Z529 107),(R Z4022 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,(R u121 Z1277 121),(R u101 Z2316 101),(R u128 Z3310 128)⟩,⟨⟨(R u71 Z739 71),(R Z4098 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1512 30),(R u121 Z2516 121),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,Z1842,Z2764⟩,⟨⟨(R u65 Z422 65),(R Z3948 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1161 71),Z2126,(R u121 Z2940 121)⟩,⟨⟨Z570,Z4040,Z570,Z570⟩,Z1341,Z2346,Z3335⟩,⟨⟨Z771,Z4120,Z771,Z771⟩,(R u63 Z1569 63),Z2579,Z3619⟩⟩,⟨⟨⟨Z184,Z3882,Z184,Z184⟩,Z969,(R u101 Z1901 101),Z2796⟩,⟨⟨Z459,Z3967,Z459,Z459⟩,(R u22 Z1193 22),(R u107 Z2200 107),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z623 u5 5),Z4059,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1396,Z2375,Z3417⟩,⟨⟨Z800,Z4147,Z800,Z800⟩,(R u30 Z1609 30),Z2630,Z3670⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3908,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1017 u92 92),Z1958,Z2839⟩,⟨⟨Z485,Z3986,Z485,Z485⟩,(R Z1231 u86 86),(R u107 Z2255 107),(R u63 Z3231 63)⟩,⟨⟨Z685,Z4077,Z685,Z685⟩,(R Z1495 u94 94),Z2444,Z3508⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1698 65) 101),Z2660,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,Z1724,Z2677⟩,⟨⟨(R u71 Z327 71),Z3914,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1022 u92 92),(R u101 (R u71 Z1988 71) 101),(R Z2858 u127 127)⟩,⟨⟨Z490,Z3992,Z490,Z490⟩,(R u57 Z1244 57),Z2265,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R Z703 u94 94),Z4084,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1501 30),(R Z2461 u64 64),Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,(R Z1791 u43 43),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z362 71),(R Z3934 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 (R u22 Z1094 22) 30),(R u57 Z2070 57),(R u57 Z2920 57)⟩,⟨⟨Z546,Z4028,Z546,Z546⟩,(R u30 Z1293 30),Z2329,Z3318⟩,⟨⟨(R u71 Z748 71),(R Z4105 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 (R u22 Z1517 22) 30),(R u121 Z2532 121),Z3579⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z944,(R u37 Z1880 37),(R u22 Z2769 22)⟩,⟨⟨Z436,Z3954,Z436,Z436⟩,(R u71 Z1171 71),(R Z2141 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z577,Z4046,Z577,Z577⟩,Z1366,Z2361,Z3373⟩,⟨⟨Z777,Z4125,Z777,Z777⟩,Z1581,(R Z2591 u122 122),Z3651⟩⟩,⟨⟨⟨(R u22 Z263 22),Z3895,(R u22 Z263 22),(R u22 Z263 22)⟩,Z991,(R u37 Z1908 37),(R Z2805 u86 86)⟩,⟨⟨Z472,Z3973,Z472,Z472⟩,(R u22 Z1198 22),(R (R u107 Z2220 107) u123 123),(R u121 Z3150 121)⟩,⟨⟨Z632,Z4065,Z632,Z632⟩,Z1405,(R u63 Z2392 63),Z3433⟩,⟨⟨Z806,Z4153,Z806,Z806⟩,(R Z1631 u64 64),(R Z2644 u123 123),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z875 22),Z1729,Z2684⟩,⟨⟨(R u71 Z332 71),Z3919,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u22 Z1030 22),Z2011,Z2869⟩,⟨⟨Z499,(R Z3996 u60 60),Z499,Z499⟩,(R u57 Z1251 57),(R u37 Z2278 37),(R u128 Z3303 128)⟩,⟨⟨(R u7 Z710 7),Z4090,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 (R u22 Z1505 22) 30),Z2483,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z911 u86 86),Z1823,Z2748⟩,⟨⟨(R u71 Z368 71),Z3940,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,(R Z1312 u58 58),Z2335,Z3323⟩,⟨⟨Z758,(R Z4110 u100 100),Z758,Z758⟩,Z1553,(R Z2563 u58 58),Z3610⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,Z950,(R u101 Z1890 101),(R u22 Z2773 22)⟩,⟨⟨Z450,Z3958,Z450,Z450⟩,Z1177,Z2161,(R u128 Z3095 128)⟩,⟨⟨(R Z595 u92 92),Z4051,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1384,Z2367,Z3386⟩,⟨⟨Z790,Z4129,Z790,Z790⟩,Z1590,Z2606,Z3656⟩⟩,⟨⟨⟨Z284,Z3899,Z284,Z284⟩,Z995,Z1931,Z2813⟩,⟨⟨Z478,(R Z3977 u60 60),Z478,Z478⟩,Z1202,Z2234,(R u128 Z3186 128)⟩,⟨⟨(R Z647 u69 69),Z4069,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1416 u60 60),(R u107 Z2421 107),Z3439⟩,⟨⟨(R u1 Z825 1),Z4158,(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z1653 u92 92) u94 94),Z2648,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z879,Z1755,(R Z2696 u100 100)⟩,⟨⟨(R u7 Z338 7),Z3925,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1064,Z2029,(R Z2883 u64 64)⟩,⟨⟨(R u107 Z523 107),Z4019,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u121 Z1271 121),(R u101 Z2307 101),(R u128 Z3307 128)⟩,⟨⟨(R u7 Z725 7),Z4094,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 (R u22 Z1509 22) 30),(R u57 Z2497 57),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z919,Z1839,(R u22 Z2757 22)⟩,⟨⟨Z410,Z3945,Z410,Z410⟩,(R u7 Z1148 7),Z2117,(R u57 Z2928 57)⟩,⟨⟨Z564,Z4037,Z564,Z564⟩,(R (R Z1338 u92 92) u122 122),Z2343,Z3330⟩,⟨⟨Z768,Z4115,Z768,Z768⟩,(R u63 Z1563 63),Z2570,Z3616⟩⟩,⟨⟨⟨Z164,Z3879,Z164,Z164⟩,Z964,(R u101 Z1896 101),Z2790⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,(R u22 Z1186 22),(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,(R (R Z1392 u92 92) u123 123),Z2372,Z3401⟩,⟨⟨Z796,Z4136,Z796,Z796⟩,(R Z1605 u127 127),Z2619,Z3663⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3905,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1003,(R u101 Z1938 101),(R u63 Z2824 63)⟩,⟨⟨Z482,Z3983,Z482,Z482⟩,Z1225,(R u107 Z2250 107),(R u63 Z3225 63)⟩,⟨⟨(R u30 Z671 30),Z4074,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1489,Z2437,Z3469⟩,⟨⟨(R u65 Z847 65),Z4163,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 (R u1 Z1677 1) 37),Z2654,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3791,(R u1 Z45 1),(R u1 Z45 1)⟩,Z884,(R Z1761 u100 100),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z343 7),Z3929,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 (R u22 Z1081 22) 30),Z2034,(R u128 Z2894 128)⟩,⟨⟨Z531,Z4023,Z531,Z531⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨(R u71 Z740 71),Z4099,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1513 30),(R u121 Z2519 121),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,Z1843,Z2765⟩,⟨⟨(R u65 Z424 65),Z3949,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),Z2132,(R u121 Z2941 121)⟩,⟨⟨Z571,Z4041,Z571,Z571⟩,Z1362,Z2348,Z3337⟩,⟨⟨Z773,Z4121,Z773,Z773⟩,(R u63 Z1571 63),Z2583,Z3620⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3883,(R Z189 u100 100),(R Z189 u100 100)⟩,Z970,(R u101 (R Z1904 u69 69) 101),Z2800⟩,⟨⟨Z460,(R Z3968 u100 100),Z460,Z460⟩,(R u22 Z1194 22),(R u107 Z2205 107),(R u121 Z3136 121)⟩,⟨⟨(R Z625 u5 5),Z4060,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1397,Z2376,Z3424⟩,⟨⟨Z801,Z4148,Z801,Z801⟩,Z1611,Z2632,Z3674⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3909,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1018 u92 92),(R u37 (R u7 Z1962 7) 37),Z2845⟩,⟨⟨Z486,(R Z3987 u100 100),Z486,Z486⟩,(R Z1232 u86 86),(R u107 Z2256 107),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z687,(R Z4079 u100 100),Z687,Z687⟩,(R Z1496 u94 94),(R Z2456 u64 64),Z3509⟩,⟨Z859,(R u101 (R u65 Z1703 65) 101),Z2663,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z869 22),Z1726,Z2678⟩,⟨⟨(R u71 Z328 71),(R Z3915 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1023,(R u101 (R u71 Z1997 71) 101),Z2859⟩,⟨⟨Z492,Z3993,Z492,Z492⟩,(R u57 Z1245 57),Z2268,(R u63 Z3237 63)⟩,⟨⟨(R Z704 u94 94),Z4085,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 (R u22 Z1502 22) 30),(R u128 Z2464 128),Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,Z905,(R Z1814 u100 100),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z363 71),Z3935,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u22 Z1095 22),(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨Z547,Z4029,Z547,Z547⟩,(R u30 Z1299 30),Z2330,Z3319⟩,⟨⟨(R u71 Z749 71),(R Z4107 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 (R u22 Z1518 22) 30),Z2541,Z3582⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,Z945,(R u37 Z1885 37),Z2770⟩,⟨⟨Z440,Z3955,Z440,Z440⟩,(R u71 Z1172 71),(R Z2142 u58 58),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z579,(R Z4047 u60 60),Z579,Z579⟩,Z1367,Z2362,Z3382⟩,⟨⟨Z778,(R Z4126 u60 60),Z778,Z778⟩,Z1582,(R Z2592 u122 122),Z3652⟩⟩,⟨⟨⟨(R u22 Z264 22),Z3896,(R u22 Z264 22),(R u22 Z264 22)⟩,Z992,(R u37 Z1909 37),Z2806⟩,⟨⟨Z473,Z3974,Z473,Z473⟩,Z1199,(R (R u107 Z2221 107) u123 123),(R Z3155 u127 127)⟩,⟨⟨Z635,Z4066,Z635,Z635⟩,Z1406,(R Z2404 u43 43),Z3434⟩,⟨⟨Z807,Z4154,Z807,Z807⟩,(R u128 Z1641 128),(R Z2645 u123 123),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z876 22),Z1730,Z2686⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3920,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u22 Z1032 22),Z2022,Z2875⟩,⟨⟨(R Z515 u43 43),Z3997,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u121 Z1265 121),(R u37 Z2285 37),(R u128 Z3304 128)⟩,⟨⟨(R u7 Z713 7),Z4091,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1506 30),Z2488,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z913 u86 86),Z1830,Z2753⟩,⟨⟨Z386,Z3942,Z386,Z386⟩,(R u7 Z1137 7),(R u121 (R u107 Z2102 107) 121),(R u57 Z2925 57)⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,Z1322,Z2340,Z3324⟩,⟨⟨Z759,(R (R Z4111 u60 60) u100 100),Z759,Z759⟩,(R u63 Z1557 63),(R Z2565 u58 58),Z3613⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,Z952,(R u101 Z1891 101),Z2780⟩,⟨⟨Z452,Z3960,Z452,Z452⟩,Z1182,(R Z2164 u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z596 u92 92),Z4052,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1389 u92 92) u123 123),Z2368,Z3390⟩,⟨⟨Z791,Z4133,Z791,Z791⟩,Z1591,Z2615,Z3658⟩⟩,⟨⟨⟨Z288,Z3900,Z288,Z288⟩,Z996,(R u101 Z1933 101),(R u63 Z2815 63)⟩,⟨⟨Z479,Z3978,Z479,Z479⟩,Z1213,Z2236,(R u128 Z3187 128)⟩,⟨⟨(R Z651 u69 69),Z4070,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1447,(R Z2432 u127 127),Z3445⟩,⟨⟨(R u65 Z840 65),(R Z4159 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1659,Z2650,Z3715⟩⟩⟩,⟨⟨⟨⟨Z35,Z3786,Z35,Z35⟩,Z880,Z1757,(R Z2699 u100 100)⟩,⟨⟨(R u7 Z339 7),Z3926,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1067,Z2030,(R Z2884 u64 64)⟩,⟨⟨Z525,Z4020,Z525,Z525⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R u128 Z3308 128)⟩,⟨⟨(R u71 Z733 71),Z4096,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1510 30),(R u57 Z2499 57),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z921,Z1840,Z2758⟩,⟨⟨(R u65 Z415 65),Z3946,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1149 7),Z2122,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z568,(R Z4038 u100 100),Z568,Z568⟩,(R (R Z1339 u94 94) u122 122),Z2344,Z3331⟩,⟨⟨Z769,Z4118,Z769,Z769⟩,(R u63 Z1566 63),Z2573,Z3617⟩⟩,⟨⟨⟨Z179,Z3880,Z179,Z179⟩,Z966,(R u101 Z1898 101),Z2791⟩,⟨⟨Z456,Z3965,Z456,Z456⟩,Z1189,(R Z2169 u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z606,Z4056,Z606,Z606⟩,(R Z1393 u123 123),Z2373,Z3405⟩,⟨⟨Z797,(R Z4137 u60 60),Z797,Z797⟩,Z1606,Z2623,Z3665⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3906,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1006,(R u101 Z1939 101),Z2829⟩,⟨⟨Z483,Z3984,Z483,Z483⟩,Z1226,(R u107 Z2252 107),(R u63 Z3229 63)⟩,⟨⟨Z674,Z4075,Z674,Z674⟩,Z1490,Z2439,Z3500⟩,⟨⟨(R u65 Z849 65),(R Z4165 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2657,Z3746⟩⟩⟩,⟨⟨⟨⟨Z61,Z3792,Z61,Z61⟩,Z892,(R Z1762 u100 100),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z344 7),Z3930,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 (R u22 Z1087 22) 30),(R Z2058 u100 100),(R u128 Z2896 128)⟩,⟨⟨(R u107 Z535 107),Z4024,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R u128 (R Z3313 u127 127) 128)⟩,⟨⟨(R u71 Z742 71),Z4100,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 (R u22 Z1514 22) 30),(R u121 Z2523 121),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,Z1844,(R u22 Z2766 22)⟩,⟨⟨(R u65 Z427 65),Z3950,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1165 71),Z2135,(R u121 Z2942 121)⟩,⟨⟨Z572,Z4043,Z572,Z572⟩,Z1363,Z2353,Z3339⟩,⟨⟨Z774,Z4122,Z774,Z774⟩,(R u63 Z1572 63),Z2586,Z3632⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3884,(R Z190 u100 100),(R Z190 u100 100)⟩,Z981,Z1905,(R Z2801 u86 86)⟩,⟨⟨Z461,Z3969,Z461,Z461⟩,(R u22 Z1195 22),(R u107 Z2211 107),(R u121 Z3137 121)⟩,⟨⟨Z628,Z4061,Z628,Z628⟩,Z1399,Z2379,Z3427⟩,⟨⟨Z802,Z4149,Z802,Z802⟩,Z1614,Z2636,Z3675⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3910,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1019,(R u37 (R u7 Z1971 7) 37),(R Z2853 u127 127)⟩,⟨⟨Z487,Z3988,Z487,Z487⟩,Z1235,(R u107 Z2259 107),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z699 u94 94),(R Z4080 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1497 u94 94),(R Z2458 u64 64),Z3510⟩,⟨Z864,(R u101 (R u65 Z1704 65) 101),Z2666,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
