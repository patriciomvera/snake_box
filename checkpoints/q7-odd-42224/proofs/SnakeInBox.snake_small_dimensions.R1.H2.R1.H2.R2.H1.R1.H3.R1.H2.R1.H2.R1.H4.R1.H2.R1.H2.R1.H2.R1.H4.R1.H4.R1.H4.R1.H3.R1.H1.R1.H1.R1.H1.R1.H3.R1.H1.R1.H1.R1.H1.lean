import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2383237 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 130303739125901) (lf 972895731106496662) (lf 8523833435)) (node (lf 12013707411) (lf 35737953558553) (lf 12913288357382577635358) (lf 3178761)) (node (lf 972865490711117960) (lf 35737953509409) (lf 131407277777095) (lf 3424599)) (node (lf 1335331) (lf 1679437) (lf 131407411994799) (lf 102265050841116))) (node (node (lf 13221798021) (lf 16040468655) (lf 136903762026649) (lf 141304224768237)) (node (lf 117108525670533) (lf 4362559517) (lf 1585320401457250336) (lf 3309861)) (node (lf 990879889489084564) (lf 55531042021381) (lf 66527500738633) (lf 3457381)) (node (lf 11611185315) (lf 6510223433) (lf 1657385143260282928) (lf 1736788))) (node (node (lf 900803498022609028) (lf 12953460881) (lf 68725987057755) (lf 141304358756543)) (node (lf 100615985488019) (lf 69823350956079) (lf 15504023779) (lf 3408193)) (node (lf 14966579355) (lf 1026937276964839556) (lf 16040960235) (lf 3506545)) (node (lf 15503646887) (lf 14295916691) (lf 2056371) (lf 123158187999296))) (node (node (lf 2214731785) (lf 31339772796951) (lf 139103322218701) (lf 1157564759124410592)) (node (lf 31338296188949) (lf 140200551866551) (lf 125909316706469) (lf 3457353)) (node (lf 123705863954589) (lf 12101532530700077023240) (lf 130307900350637) (lf 3359103)) (node (lf 127554490237064) (lf 990910679573217428) (lf 8121139304) (lf 139653278580836)))) (node (node (node (lf 10872832132) (lf 8707655931444491223180) (lf 136903762043093) (lf 16980599003)) (node (lf 14161207443) (lf 1405189058732695606) (lf 140202833862871) (lf 3244303)) (node (lf 102814874558611) (lf 140750441922736) (lf 1044962122311188646) (lf 3318163)) (node (lf 11476967587) (lf 14027432133) (lf 139654017630382) (lf 136349911810076))) (node (node (lf 40133852274697) (lf 12819226791) (lf 136903761928345) (lf 140754468946140)) (node (lf 30238247673875) (lf 8389091357) (lf 123709890961569) (lf 3424567)) (node (lf 1302559) (lf 112713432342661) (lf 15638257893) (lf 3424615)) (node (lf 15369347237) (lf 123709085524113) (lf 974947) (lf 1884262))) (node (node (lf 95118293082253) (lf 3691405347) (lf 53332555767837) (lf 1153061708313116862)) (node (lf 819742003801809042) (lf 69823216672799) (lf 15504007331) (lf 3522881)) (node (lf 1318945) (lf 179227241136199) (lf 16040943787) (lf 3539315)) (node (lf 11879637157) (lf 981902380739747986) (lf 137454121795762) (lf 125358553464916))) (node (node (lf 10805715085) (lf 93696104730989123407855638) (lf 121510330736797) (lf 3195139)) (node (lf 10330428900450345598984) (lf 140200551833759) (lf 1044961022799544484) (lf 3195211)) (node (lf 88521223381137) (lf 119310502109321) (lf 130307497500845) (lf 3473791)) (node (lf 10994520702001000833058) (lf 1761367) (lf 141303956185305) (lf 139654620758136)))) (node (node (node (lf 4630683653) (lf 3288719399) (lf 136903762043081) (lf 17114816699)) (node (lf 46731190542357) (lf 102816351084699) (lf 140202699579551) (lf 3375385)) (node (lf 120409073868947) (lf 140750441808032) (lf 7047274597) (lf 3440993)) (node (lf 15235080355) (lf 15906480325) (lf 7449944113) (lf 109962706092076))) (node (node (lf 110510650499205) (lf 4362477615) (lf 14967087323) (lf 14093884496544902529118)) (node (lf 47832447049751) (lf 8388976669) (lf 9445746397716005126304) (lf 3211577)) (node (lf 4228112407) (lf 125908377247941) (lf 136904835899593) (lf 3391851)) (node (lf 1368103) (lf 1728595) (lf 1007699) (lf 109963377180726))) (node (node (lf 918828891648401540) (lf 12550856883) (lf 123709890978005) (lf 141304359002305)) (node (lf 1253401) (lf 140200686117051) (lf 57731139264581) (lf 3342661)) (node (lf 53328528777241) (lf 15436792007) (lf 8389501035) (lf 3219847)) (node (lf 15637815463) (lf 51132995510293) (lf 8121147447) (lf 139652204838996))) (node (node (lf 11879456905) (lf 105015642841255) (lf 8265136760400524181660) (lf 3293443)) (node (lf 88520954929289) (lf 1581121) (lf 61029942616103) (lf 3342667)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 1957999) (lf 105563317338136)) (node (lf 129205167038635) (lf 12618104422856248573974) (lf 16712007896) (lf 129205167038635)))) (node (node (node (lf 13221568645) (lf 7449600047) (lf 136904298930389) (lf 8389615725)) (node (lf 117108525670547) (lf 1126004372998013082) (lf 53332690051153) (lf 3522841)) (node (lf 1286173) (lf 55531042054213) (lf 7047274569) (lf 3539297)) (node (lf 1351717) (lf 15906480269) (lf 7047094321) (lf 1490998))) (node (node (lf 10268844169) (lf 12953460911) (lf 14967070875) (lf 14093884494345342271550)) (node (lf 118207768879251) (lf 69823350956091) (lf 6913040483) (lf 3277117)) (node (lf 12819112095) (lf 1026937276964864197) (lf 1117020816129425608) (lf 3408241)) (node (lf 12282290339) (lf 6107619411) (lf 679987) (lf 126456051843126))) (node (node (lf 1433745) (lf 12550824083) (lf 121510733455517) (lf 141304224751841)) (node (lf 18143619768329) (lf 140200686117039) (lf 13134550210374361710628) (lf 3342663)) (node (lf 53330676293657) (lf 57729259970569) (lf 8389501005) (lf 3441021)) (node (lf 15637717129) (lf 1531274456545656852) (lf 7986798679) (lf 138552827412566))) (node (node (lf 14027202705) (lf 104465887019174) (lf 69825498701915) (lf 3449251)) (node (lf 720660063086346376) (lf 35738356228145) (lf 108203214782563847118798918) (lf 3473749)) (node (lf 123708011454617) (lf 1794253) (lf 7449927727) (lf 138548666662936)) (node (lf 1053937981860438178) (lf 122610110881943) (lf 8389615723) (lf 1053937981860438178))))) (node (node (node (node (lf 1204357) (lf 130303739076749) (lf 999917878962077846) (lf 8523833403)) (node (lf 14161191059) (lf 66524816023607) (lf 123710025195735) (lf 3178765)) (node (lf 10404368998033204142098) (lf 11806208975238511067168) (lf 128108608413863) (lf 3473751)) (node (lf 2885984291) (lf 5436448837) (lf 140203773452463) (lf 109961632350236))) (node (node (lf 7231862348606289805445) (lf 11745452199) (lf 136904298930377) (lf 141304224653533)) (node (lf 954846693886673028) (lf 8389140539) (lf 1585320401323032608) (lf 3227943)) (node (lf 990879889489084556) (lf 11953940561512800755716) (lf 8121032777) (lf 3506533)) (node (lf 15369281699) (lf 53331750363153) (lf 1657385142991847472) (lf 1753174))) (node (node (lf 9887797121271134789636) (lf 864788446912544912) (lf 68725718605909) (lf 1153061709118554334)) (node (lf 118208171532435) (lf 69823350956063) (lf 15772459235) (lf 3440961)) (node (lf 12819095703) (lf 1630279) (lf 15906726059) (lf 3391859)) (node (lf 127005875298467) (lf 14698602707) (lf 1859795) (lf 125357748158536))) (node (node (lf 5435957257) (lf 34638441930775) (lf 123709890863261) (lf 1157564759124213952)) (node (lf 31337759285257) (lf 140200551866543) (lf 130307497435301) (lf 3490121)) (node (lf 106113677910169) (lf 12101532530700077006856) (lf 139104127639725) (lf 3383707)) (node (lf 127555161342088) (lf 972894631594852500) (lf 66528373178424) (lf 138553901154406)))) (node (node (node (lf 1089541) (lf 1062946280693907596) (lf 119311441764505) (lf 16980598971)) (node (lf 7748434236364146507923) (lf 1531963) (lf 140202833862815) (lf 3326223)) (node (lf 120407060603027) (lf 140750441922720) (lf 1071984270166769830) (lf 3342687)) (node (lf 12013838499) (lf 14832771277) (lf 7449976913) (lf 139648446742556))) (node (node (lf 1188989885118226436) (lf 16040452263) (lf 9150593986187843240136) (lf 139105000063196)) (node (lf 30238650343447) (lf 4362444829) (lf 141302345441441) (lf 3473719)) (node (lf 4228128799) (lf 125908377215173) (lf 136904835915977) (lf 3457383)) (node (lf 15369281669) (lf 123159329734856) (lf 974931) (lf 2031736))) (node (node (lf 112711552868493) (lf 3691405331) (lf 68725987057741) (lf 1148555359906676926)) (node (lf 963857191877664914) (lf 106115691405495) (lf 15772442787) (lf 3547567)) (node (lf 53328528793625) (lf 127008023060679) (lf 9224444023324234498218) (lf 3252619)) (node (lf 11208532105) (lf 1744981) (lf 8523817079) (lf 126458065109076))) (node (node (lf 11879456909) (lf 93696104703966975552176150) (lf 139103053717661) (lf 3227907)) (node (lf 10330428900450345582600) (lf 7084410014100092207262) (lf 1062975421309026468) (lf 3244363)) (node (lf 106113677893785) (lf 8560262142083443769540) (lf 139104127393965) (lf 3506559)) (node (lf 96218878664867) (lf 12618104422856248672326) (lf 140754200363224) (lf 96218878664867)))) (node (node (node (lf 9463472261) (lf 4228259887) (lf 119311441666201) (lf 16846250171)) (node (lf 46730922074117) (lf 855786745484361882) (lf 1008928926708973726) (lf 3408153)) (node (lf 981871590655615122) (lf 1613893) (lf 66527500755045) (lf 3473761)) (node (lf 12013887651) (lf 13758931085) (lf 7449747505) (lf 116559775957036))) (node (node (lf 10268778629) (lf 4362477613) (lf 14832853203) (lf 14093884496544902529086)) (node (lf 10256777044239291965458) (lf 1423205655862673436) (lf 9445746397715736690848) (lf 3391803)) (node (lf 86441664369572614550798358) (lf 117111747289221) (lf 16712016101) (lf 3285391)) (node (lf 56628540137507) (lf 5839167571) (lf 1007667) (lf 116560447045686))) (node (node (lf 918828892453707908) (lf 12282388643) (lf 139103322218715) (lf 141304358969569)) (node (lf 18143619768341) (lf 106115691372719) (lf 57731139018789) (lf 3162439)) (node (lf 53328528777233) (lf 1646665) (lf 8389501029) (lf 3375485)) (node (lf 15637733513) (lf 1531274456545771588) (lf 8523800679) (lf 125358687682646))) (node (node (lf 14026940553) (lf 105015642841239) (lf 9298154428528259072156) (lf 3326211)) (node (lf 119307817394327) (lf 4362592313) (lf 57731273252903) (lf 3375445)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 7449960551) (lf 116558433779736)) (node (lf 102816082649251) (lf 122610110882003) (lf 140754200363224) (lf 102816082649251)))) (node (node (node (lf 13221601413) (lf 11879702699) (lf 123709622493337) (lf 8389615709)) (node (lf 86321931657349) (lf 1126002723126591642) (lf 1585320401457348688) (lf 3195163)) (node (lf 88521223397525) (lf 46734143692805) (lf 66527500755017) (lf 3375461)) (node (lf 55528357404707) (lf 8707854109071898083468) (lf 1657385143260479568) (lf 1523770))) (node (node (lf 110511187435657) (lf 12953460909) (lf 9224371956933029675162) (lf 141304358985951)) (node (lf 100615985504407) (lf 35738356211759) (lf 7181475939) (lf 3326269)) (node (lf 14966595743) (lf 954875284611965060) (lf 1925227) (lf 3441009)) (node (lf 15503515811) (lf 5839151123) (lf 13651140118577370775602) (lf 109963645616186))) (node (node (lf 1433759) (lf 837769598262853778) (lf 139103053766813) (lf 141304224751809)) (node (lf 31338296188951) (lf 140200686117023) (lf 13134568224772871192612) (lf 3375433)) (node (lf 53330676293649) (lf 12101532530700077023300) (lf 8389500973) (lf 3473789)) (node (lf 96768164659336) (lf 121510599237843) (lf 7986798647) (lf 139652339056726))) (node (node (lf 7674638256168252833928) (lf 104465887019158) (lf 69825498701911) (lf 3514795)) (node (lf 972865490711134356) (lf 4362543153) (lf 108203214782563847118798886) (lf 3490133)) (node (lf 123708011454609) (lf 1925325) (lf 8523735087) (lf 139648178307096)) (node (lf 1417261) (lf 119311441649815) (lf 8389615707) (lf 1417261))))) (node (node (node (node (lf 1335429) (lf 792728653582860428) (lf 123709622509781) (lf 17114833147)) (node (lf 10403111059) (lf 66524279136281) (lf 140202833862875) (lf 3162383)) (node (lf 87421711769747) (lf 141300197744817) (lf 1071984270166999238) (lf 3490135)) (node (lf 6644097059) (lf 6241787981) (lf 131407344877742) (lf 117658213859356))) (node (node (lf 1122313) (lf 12819226795) (lf 123709622395033) (lf 1153060609606910172)) (node (lf 954848892909928580) (lf 3959791645) (lf 123710025212121) (lf 3260715)) (node (lf 990878240020267148) (lf 117111747322053) (lf 136904835916005) (lf 3359079)) (node (lf 125905692565667) (lf 6510223377) (lf 1657384043480219696) (lf 1835104))) (node (node (lf 86321394720901) (lf 1466419) (lf 53332555767885) (lf 1153061709118554302)) (node (lf 118209782145171) (lf 69823216705591) (lf 15369789603) (lf 3473729)) (node (lf 14966579351) (lf 56630687899719) (lf 16040943843) (lf 3424627)) (node (lf 127005875364007) (lf 14430134419) (lf 1859763) (lf 136352864600136))) (node (node (lf 82209907429036952849055752) (lf 93694038668630720082395158) (lf 139103322218653) (lf 1157564758855778496)) (node (lf 31338296188937) (lf 140200551866527) (lf 1062977070778040516) (lf 3539273)) (node (lf 123705863954585) (lf 119310502125705) (lf 139104127590605) (lf 3408255)) (node (lf 127555161325704) (lf 990909030104334484) (lf 8121139256) (lf 139653412798566)))) (node (node (node (lf 2483101701) (lf 1062944631225090188) (lf 136904298930391) (lf 17114816747)) (node (lf 1220629) (lf 94905178124557991190806554) (lf 140202699612375) (lf 3522833)) (node (lf 120409073885339) (lf 1153027620231053472) (lf 1071983720075411622) (lf 3375457)) (node (lf 15235063971) (lf 15906513101) (lf 7449976881) (lf 1409068))) (node (node (lf 84122371432581) (lf 16040583343) (lf 8265118743802991411352) (lf 140754468831452)) (node (lf 47830836387863) (lf 8389140525) (lf 9445746397716005191888) (lf 3506487)) (node (lf 2080595991) (lf 117111478853765) (lf 16712016103) (lf 3506535)) (node (lf 125905692565637) (lf 114912656949392) (lf 974899) (lf 2064508))) (node (node (lf 95118293049477) (lf 3959840803) (lf 68725987057693) (lf 141304359002361)) (node (lf 963870386419859607) (lf 106115691405487) (lf 1053968771944571042) (lf 3178821)) (node (lf 53330676293663) (lf 14362935495) (lf 1941613) (lf 3449251)) (node (lf 15637733541) (lf 51132995624981) (lf 8121147495) (lf 136353669906516))) (node (node (lf 14026940557) (lf 93696104730989123407757334) (lf 139103053652125) (lf 3252619)) (node (lf 88520954929301) (lf 9371810785588751483038) (lf 1062977070777794724) (lf 3260747)) (node (lf 123705863938201) (lf 7969930299079227113608) (lf 1135037413930598604) (lf 3539327)) (node (lf 102816082665643) (lf 12618104422856248672278) (lf 17181909224) (lf 102816082665643)))) (node (node (node (lf 10000343173) (lf 7449485359) (lf 136903762043033) (lf 16846119099)) (node (lf 86321931657363) (lf 1126004372998078634) (lf 1144037465621479582) (lf 3424537)) (node (lf 981886983952629915) (lf 46734412161093) (lf 57731273498697) (lf 3490145)) (node (lf 15235113123) (lf 15906611405) (lf 7315726417) (lf 123156845821996))) (node (node (lf 110511187370117) (lf 4362477585) (lf 16846135515) (lf 14093884496544902398014)) (node (lf 87421443301523) (lf 1564735) (lf 9445746396616225063072) (lf 3506491)) (node (lf 10805829787) (lf 125907840311429) (lf 15638241481) (lf 3309935)) (node (lf 56628540203047) (lf 6107603027) (lf 811091) (lf 123157516910646))) (node (node (lf 148437157003280) (lf 12282388627) (lf 123709890977949) (lf 141304358969537)) (node (lf 13745439023113) (lf 106115691372703) (lf 13134568226422340206660) (lf 3211591)) (node (lf 53330676293661) (lf 44535120453701) (lf 7315693645) (lf 3391869)) (node (lf 11879620745) (lf 1531274456545771540) (lf 8523800663) (lf 126458199326806))) (node (node (lf 11879587985) (lf 105015642742935) (lf 1826911) (lf 3350935)) (node (lf 88520954912905) (lf 4362592305) (lf 65428391780423) (lf 3391829)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 8523735147) (lf 117657945423896)) (node (lf 129205167055019) (lf 119311441748167) (lf 2056315) (lf 129205167055019)))) (node (node (node (lf 11074183301) (lf 11879702695) (lf 136903762026697) (lf 8389501021)) (node (lf 117108525703317) (lf 9224227823600260169882) (lf 1585320401457348640) (lf 3522847)) (node (lf 720662262378037388) (lf 55530236715013) (lf 8121032805) (lf 3391845)) (node (lf 1315075282931302404) (lf 1712209) (lf 1657385143260479536) (lf 1572928))) (node (node (lf 13490069641) (lf 11879686289) (lf 1810525) (lf 141304358887647)) (node (lf 118208171548823) (lf 35738356211743) (lf 6778806307) (lf 3350935)) (node (lf 10671579287) (lf 1026932878649892996) (lf 7449960547) (lf 3457393)) (node (lf 12282355879) (lf 14430150867) (lf 2056419) (lf 109964048269376))) (node (node (lf 11678236816) (lf 1499191) (lf 139103322218709) (lf 141304224555201)) (node (lf 31337759301641) (lf 105015911309487) (lf 13134568226422339960868) (lf 3408201)) (node (lf 88521357631641) (lf 12101424440460528091144) (lf 68726792429645) (lf 3506557)) (node (lf 127555161342116) (lf 119311307530437) (lf 7986667575) (lf 126459138850916))) (node (node (lf 10134659219) (lf 100617260679318) (lf 53332690001951) (lf 3547567)) (node (lf 972861642219094152) (lf 4362543137) (lf 108203214755541699262988326) (lf 3359063)) (node (lf 8265006124671624773776) (lf 1925339) (lf 13503584176538450182190) (lf 94568469331996)) (node (lf 3288703013) (lf 999917878962176198) (lf 8389615675) (lf 3288703013))))) (node (node (node (node (lf 1335443) (lf 1062946280693907620) (lf 119311441764553) (lf 16980599019)) (node (lf 12013723795) (lf 66524816023577) (lf 123710025195679) (lf 3211535)) (node (lf 102815008792731) (lf 106115624206496) (lf 1071984270166999206) (lf 3539287)) (node (lf 11208532131) (lf 7315529805) (lf 139654017663150) (lf 126454307012636))) (node (node (lf 40133852209157) (lf 16040452267) (lf 136904298930329) (lf 140754468946156)) (node (lf 1237015) (lf 8389091373) (lf 141302345474265) (lf 3359031)) (node (lf 990879889489035404) (lf 125907840344261) (lf 128108608659657) (lf 3408231)) (node (lf 11611185285) (lf 123709085556881) (lf 1007735) (lf 1867876))) (node (node (lf 95117487743109) (lf 3959873587) (lf 68725987057749) (lf 1153061709118423230)) (node (lf 118209782210711) (lf 69823216672815) (lf 15772475619) (lf 3506497)) (node (lf 14966841503) (lf 179227241021511) (lf 16846282987) (lf 3506547)) (node (lf 1035927981531652258) (lf 14698569875) (lf 1728691) (lf 117661971955796))) (node (node (lf 9731940489) (lf 93696104730989123407855654) (lf 139103053717709) (lf 3187075)) (node (lf 10330428900450345598996) (lf 140200551833775) (lf 1062977070778040484) (lf 3162443)) (node (lf 123708011454623) (lf 119311039013061) (lf 139104127590573) (lf 3441023)) (node (lf 58826892337187) (lf 990910679573102740) (lf 8121024568) (lf 138555109113976)))) (node (node (node (lf 4630585349) (lf 1062946280693858444) (lf 123709622509721) (lf 17114816731)) (node (lf 46730922074131) (lf 105015911211163) (lf 140202699612319) (lf 3326231)) (node (lf 102815008776339) (lf 1153027620231053472) (lf 1908841) (lf 3408225)) (node (lf 11476983971) (lf 14832738501) (lf 7449944145) (lf 102266124582956))) (node (node (lf 9731907717) (lf 1450033) (lf 6241869907) (lf 2089087)) (node (lf 47832447000599) (lf 8389140509) (lf 9445746397716005191840) (lf 3522871)) (node (lf 6375596059) (lf 125907571875973) (lf 15638257865) (lf 3359083)) (node (lf 1026915284114751620) (lf 123159329734800) (lf 1007715) (lf 2080894))) (node (node (lf 112711552966797) (lf 3959840787) (lf 68725718556749) (lf 141304359002337)) (node (lf 963870386419851410) (lf 106115691405471) (lf 1876069) (lf 3195205)) (node (lf 35736342732825) (lf 15436677319) (lf 7315742821) (lf 3187075)) (node (lf 11879637129) (lf 46734814781461) (lf 8121147479) (lf 138552693194836))) (node (node (lf 10805715081) (lf 93696104730988573316399126) (lf 9298167940976811344076) (lf 3285391)) (node (lf 119307280507029) (lf 9371810785588483047582) (lf 1892455) (lf 3293515)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 1067481769849749676) (lf 1245208)) (node (lf 102815948431523) (lf 12618104419007622332438) (lf 17181909208) (lf 102815948431523)))) (node (node (node (lf 11074084997) (lf 7449468967) (lf 123709622493385) (lf 2072701)) (node (lf 117108257235091) (lf 1126004372998078618) (lf 1843297) (lf 3473689)) (node (lf 981886983952621714) (lf 55530505183301) (lf 8121032807) (lf 3514795)) (node (lf 8338730055520019054755) (lf 14832738445) (lf 7315529777) (lf 138550008840236))) (node (node (lf 13490004101) (lf 11879702701) (lf 14832853147) (lf 14093884496544365527102)) (node (lf 100615582834835) (lf 35738356244535) (lf 1859683) (lf 3195197)) (node (lf 10805829783) (lf 125908377182341) (lf 16712016073) (lf 3375473)) (node (lf 1324114368627269666) (lf 5704933395) (lf 811059) (lf 125356540198966))) (node (node (lf 1302673) (lf 12550824099) (lf 139103053766869) (lf 141304358772929)) (node (lf 31337759301653) (lf 140200686117047) (lf 13134568226422340206628) (lf 3227975)) (node (lf 53328528744465) (lf 57729259987013) (lf 7315693613) (lf 3416479)) (node (lf 15637815461) (lf 1531270608053633044) (lf 8523800631) (lf 136353804124246))) (node (node (lf 14027071633) (lf 855784546461073558) (lf 53332690034775) (lf 3416479)) (node (lf 119307817394313) (lf 4362592289) (lf 61029808136231) (lf 3424597)) (node (lf 123705863905425) (lf 181426532859980) (lf 8523735143) (lf 123155503644696)) (node (lf 129205167022243) (lf 119311441748119) (lf 8523849851) (lf 129205167022243)))) (node (node (node (lf 13221666949) (lf 12819243183) (lf 119311307448473) (lf 1711436586065690716)) (node (lf 117108257235077) (lf 4362559533) (lf 12986944728738600452128) (lf 3227941)) (node (lf 8117288054694580748428) (lf 55531042086981) (lf 7047258185) (lf 3424613)) (node (lf 1315106069726666756) (lf 6510223437) (lf 13577299093589848621104) (lf 1638472))) (node (node (lf 13490135177) (lf 106114751766673) (lf 53332555817045) (lf 141304358887615)) (node (lf 118209782161559) (lf 69823350956087) (lf 7181492323) (lf 3375425)) (node (lf 12819095707) (lf 1026937276696404100) (lf 109412288176133265261609002) (lf 3482023)) (node (lf 15503581351) (lf 14698586323) (lf 2056403) (lf 116561118134336))) (node (node (lf 1187857) (lf 34638441930803) (lf 123709890928797) (lf 141303956119745)) (node (lf 18143619751945) (lf 105015911309471) (lf 130307497681093) (lf 3424585)) (node (lf 106113677910173) (lf 12101532526851584983048) (lf 139104127639781) (lf 3539325)) (node (lf 1044931881714614408) (lf 990910679573217476) (lf 2039929) (lf 138553766936676))) (node (node (lf 10403094675) (lf 104465886920854) (lf 69825498701855) (lf 3383707)) (node (lf 972865490711134344) (lf 4362477601) (lf 108203214782563847118569510) (lf 3408215)) (node (lf 8265006124671624741008) (lf 15705260236) (lf 140203773485287) (lf 1277980)) (node (lf 130304007577771) (lf 999917878962176150) (lf 8523833451) (lf 130304007577771))))))
set_option maxRecDepth 524288 in
private def p2383237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x269e189839d06860dba4d2c0490239268e0d381e486830d041ba43cf8b6a0f3c26c49a181720ffa4cfc1a9113d26761d983d4933709ec13c80bb115126660de8278932f15041bf4995803a02924c9c5710c65264628b85e087170e3c1c5836a931f023401f8100931b0b54169805c9317090443f49898c92191c2e0854704f207042c2498785ce0ba402e4985817e03fa4c1c03900f511ce1bd8472930316c41e9497f848201724bec3b307dd25ee1d085a4920700dc48149798356139a4bbc1a103de08124bac1ef032d25ce01e81e292e31d6430f496f8bee18d24b6c5cf12d714742f04969807e078a4b3c4290a6e00fc1ba49658a320d141ad83eb0dfa1b6a380c49d0cf319e438049638802100c1e1849492c308ec18440f580de005407a804092bf20143a946f18de20dda4aec41d1155256e23583e092b30e8c1b0488184fa09ec114888092af184c484495587660c641eb888b09a9254e214853712a300fc1b8494f888e0f524a6c5b107a902a605580a90cd924be18c892e929710342f74949882222aa4a3c0af0bba09a24a2c53309d1250e1a284fc928306e442347218e421352449c15109451c8644987208d2b1d3434a46998a5a17aa33ec67d0d311a1e3438054927f0d143fbc4b909f119fe33f85dd015e1fda49ec1c104f124ee32d85ec9273029c15a827a926f20f425149358742128a499c3430a1121b6062827c8dd71bac1bb481590da248237ac8150de924c61d983d2925f12e426a492d8c0a1eba495c6070c0a16f448dc50512361422494c4290be1137618c851f09b9249e0ac80e6822f021408b4925863221da491c44912430c641ec491f882a17ba48ec4270bdd246e1158586923302fc13d4917856a08bc18340f181e2076a48ac56b0c591bb60dc82788cdf0ddc33786ec9227013c1074117827a045a488c32f09d1200e401869491df130429488ee921f23e40d581e109ce13a41c88019067520460b28810921b02fc13e490b89820d2c293850891fb115c47e46fd8ec61bf2484c25105960a5a483c43702252416299890383560782480c13b11ff01d402e48fd877e0f9247dc4c10656149c27448f983560cdc27448f78b96179247ac48307860ff2479c0bb00b923c61df83de91df068c27348ed8a8e1722475c1c10a1123a604f83e291cf13240dd85088dcf01d4110805c8ccf199c373837691cb15dc23d863691c708d41d285a491c30d44297834c91bf15042c3822d044e0a520a0c1410872125231cc3b307d918de31c85a70c6d23762d685b30c69236e115822103c523663ac86f78e9a1bda46bc5d7058a09a2105c54d04152356465805d11a7041c16f8296919707b446548d184720c1c11481e2919f0cac27248cd8aee166a420c65110811ba6374837691970b7414a48c98916191a463c64d0c51231617182e500b9230e24486469183095413d468f83de0a6a33ac68f06ee19d437842a5854a1e6a167c2cd059d22fe23d8634917b08dc02e48bb85c209ea13bc1bd05ba09da453c537114d22e62e183e0916f181c304837e916b173c2f248b38ba21792458c2d905b60172457c1e3030e0792425c44709451c964258724915b0b2c13d48ab8a6e17c2454c1bd00b9229e21485f2914b068c0f048a389821392450c56709cd227e26084e8913b0ba413d489b87220e3c31248998382078244bc6050c4922561a5840091271cfc3ad4891865613a2447c1b904a609f2446c2d70c890b3e167805c91171c8439f86f8911306f4169827e910f06e41298276910b17342f04883843e220609c805c90ff08e402e487d8e721c763ab871c8cef1c7433b87390b4921ee1b9837107120d0233cc6790e2121e62e184c510ba0f8a43bc3b307ad21d6150879a90e706a40ef45e38a3a178a438c34b0a1121be20f80fe8d371d4434d486d894620e641c86f490d7159c31348698a6217c2433c1a90a6a077a432c41f012e03f2431c53503c121860d4878c90bf19642f9485d812e0022399c3c101151c7e3a6871e8d4b1ccc352485b8cf21bdc1ec48598f3a1eb432d87aa90af14cc2f948558a6617b2429c63110a31d84386484f8b8a13a2426c4090bdd212e3b18736909301541bb86870ea21ba2423c27904fa050c065484588be0f82421c46b0c5121063028626907f14942f6483d8d8e1c5638b8714907710842f847558eaa20e63ab870e906f0ef4200483590161ce2419c7610e6d1ca63a687288d5f19f435748318a66139a417c44902aa12723b0c7630ec120b6394874d0ecd20ae30585c8905313042948506904f04f404280c8904b1d9c354c74d0d51208e1f688218ece207e3a68700903b0efc2e4481b827e10ea40cc54d0c4d205e1de83fc902b1d5c3494813812e0f041f0481182ee0172407c05500561a143a78680901b012410746d98db21a2e02a86750d151bee0c781c68cf719ec37d480b8eae1d52404c4210bdd201e1e385c8900b1d8c39246a78ec61a9a401c74d0d8519b600080550cd21d44343466b800219b433548018e7e1c82364c67d0d911ffe3ab86f48ffb015c02c82ea88e70df423947fb83ca061c0e34673800219d433947f9821a0a6a3ddc7bb05461ef23fbc6a704d11fd6147820a8fe705c40b0805c816302c423e82bd0fe30fb42dc82688fdf0cac1ef47dd8a3a145c3ee47ed85061eaa3f5c2810edd) (ReplayFast.packedGroup 6 0x2b2e1608231060528ae36b854f14552b2605380fe958f0ef41ef4ac5874212e42aa8317119a21f426a4ac38c02212236cc47b13de1b6418b835a8d6f1a1c35b82b295831d943b587690e3a1b8c39584d906c6168c0cc8abf804a08bc0ed4abd898e172255dc09f07c6006407e4ab988ae0f8255bc537069d0cb619688e893c30e944f04ab5815e251c2dc83ec89b716d426d4ab387da16c445f4ab180420cea557c5370bd9127e0aa849e952315345484aad8a5a17b2555caa70b4520f6321864508ea0ad4250883d06052aa62ab859c93ab115c31446f58dea249a3c7c9d50f1d2a9e39284f8954b0b642c24aa389f21cb439487050ece0fac550c5b114bd2a46316862708b611b45484a9f8742292e04881510892205243fca9d149626340af887f06112a760b78a9b84820c4254cc58d09ad2a5e1d983d507d62a563ff86fe9527135444583d29523181c1bf4a8f883217ba503c449074205545034a0b87da282c0734a8d8cb2296a545c1910be207740f0841d00e20102544c7050e592a1e3268644950b15043134a078946281c2d24a838c9a17ba0d2c1a5035a0022540c4c10a1129fe20f83e294fb0a8c3cd4a7b8e561b1253cc409102d26fe12b89be94ef0964084829690ef0c6425c85d9068a255443b86f30df2201437084f90b160d6a456c25111591aae37786aa94eb0f84539c01f0679021e04380ce8ec71c5c1c7876294e316cc31948f3931a09e413d81c511e529be1298a6d84aa0022125c249049619a2535c32b09d229a62e183e294cf1c043744a658c62298e419859a94c31a543884a5f8baa11ec3184a5d87b2287c18a884894b710342f549d793fe275c2744a599066168a429c8530935295e223861f0ea61d643ae86fd0dee1c5406987ae94ab03141e2889490b7111c42d861e94a70e940ab884a81a7111c1d985d508f6253c1f680d3093929461628247140220944a34a4f8caa17b2526c4470742187c1b186df0eb1292e4c6830a8a571e7c29587a890b7216c3ac4a4981aa09aa11fc23f10191bae12684bd0d11093e12783b70d1119ae37584bd0cd528be3698a35145e2122523c4c90386141a522c2a30f39290e1da83d294830b5c13d4a3f805203aa51ec4c5001128ee23a86349473173c31c4a378ba21e6251ac2c9058e1a1a519c43f09390e161c2838307b128c61cf8445093528be2bd8632945b15c42834a2b8aaa1baa514c2b913f927d621189f4944f14c420885f0944b15dc2e98630944712842c986369443153c25d84d6943f0ed421f83d4943b0c9c29384e4943720cc2ce4a198c0e157c3154a099412100250bc2c1058619c250ac71d0db9284e2b2855f06fd284630182b9117d283e2a08584941b09e413e814300fa032a505c6fd0d212826063849507f9281e38a8740940b024422483d4940702242e44a018c0622fa4ffc4c10a4a139a4fec60313e527ee318882107d527e618c84d893ef10fc22286f0917f175445f49f58a5617c24f9c5d30aee18ca4f8c6710dae0d1a4f7c47908fe21224f6c3b707a927ae2b589e98ac60dfa4f1c55709b918f620184010c7a278a4f3c4110bd52796370869693c7170c28249e1873e21224efc34b0a0a27762e183fc86db0d2c1b649d58c5218b430386090ad60dfa36cc6d906911e0611985a48efb27543be829f0f01276e29284c113b313a427389d787220cea4eac2a105561e3a4e9c5d704cd27462bf8504939304f404280ce937b012410247638b7e0f823abc2310aa221223a8c251034206e413e827901760b7402e8039047a076a05ac097016e02d407c82770e9f00e402e474d84760c1a3a5c337004215b4107474983de26f41bf47478c2a10ea3a2c4c30b911c2612c870883a7074c13c4743872a0e441f2473f820e0b7c149473d84a20b8430882948e6700bc03d410f84b21cca05ac259078202d4087808a8e630b3c02e81070525044621b861502221cbe12b829a8e2f16fc1f141118c2a002408882590535044608880088e13095c00446e98bba272235ec22d13a11aee35e86ba86ef1c241bb40018e120002351c74b0d451a7e3a5869e8daf1d2c36b46d38ea21ba2334c7510cd11b3e3a886ce8d6f1d4435b40558e9e0152365c74f0da504ce365813280cb1b2c032468d8e9a1a3236fc74d0dbd1a263ab86888d0b1d5c34246b38eae1aca382c7170e091b8e38b86e28e571cfc39e46ef8e7e1caa370c73f0dc114fe3b1853e8b771d1c2dd469d8e9216ea346c7450b751a263a185ba8a7f1cbc29f46858e6214fa1bbc6ef06ed04ce34e813280cb1a3403240558d0a0152338c68900a90006338800093a318fc2a0858692cb17644b248d584a22352058c5dd0161273e29185e6938f094413d48cb84a2232a13bc25104ed235e12388d68df70b844e3422384461bea4e6c577097213ea4e5c34b0a0927261d980af07d925461a58950938f1844325489f8a52227a4e2c4c109cd19a63348000938700bc0ed49c18ae213ea441c075110522f611e88bc937f07bc14a49bd8c260a524ddc23d00b926e61478204936f00cc07f49b5848226324d9c47507f926c6063827a935f17043234435886a10c432349899312191c0de85c104f126b6128861303e20a524c8c5cd132126ae11d83109353148c2f043cf879e0f4a1aac49b06aa0faa14cc1a909d90a4e14c85c10525)) (q (ReplayFast.packedGroup 6 0x15dc5ad88e48ee3175423d86fd0ec218e413188be818714dc06185ec8b2717dc23d85928187030c4a487751156107421187730eee1dc432a865b0ef61de42cbc5f708f6111c2c9c59714be164c2c687548b2f1d943b5880b0e2a187c2cb849a8ee3030c3b84b658ace13b244ac5530bee22525b0c5d313991dc617d8770913b1ffc4ce40c38a6e030c1178b5303ba079444e85f10846257401b81b116be06e40de81c100ba002409480c104aa09ec15a82df12921e6c3d186030baa1e843d2879d0f5211ec45f8301046a08c42bb876b0ed22c5c34587150dde27dc25084bf0b3213ea5aec5f116c217b2412c4230be1030e44e80c316ad09be2ea80af058a09bc41288be96af14dc49d87ac818714dc06185ec8f6f09545ab40c38cbe18bc4ae8537045e07940ee8b530bee1edc06185c50be225241b484e912bf1e843d287a30f4e1ee62a98a568f6f17dc317895d036206e40dd87b70f4617543d087a50f52111c52b847b0aee2d723dbc5f712ba289c3db85d70f421e943d487a7088e257a3dbc5f70f661ed43dc87b7088e174c4afc5770aa62d644af861e818700dc00485f70cbe18bc4ae8b630f421e943cc84470bae030c3d1847b14ae16345aec59710a5030e3cc85d70bee06c42088a2701861e9c0df85530f522d7430f48958c3e174c5ae40c3878a071c02e80c311292d8e0de8b57931a2d5a44ecaaf113a1eba5b0c4230cc5227629b822f03ca00dc0ee8b530caa2d7c0de889d00b92d7e3f5879c913b06e453681b9113a03040044b5796ae01725aec5770ea620145ac4aa188f615dc5ac872d0e521c143b38aa107d909be12382c504dd2d6e4168b598972144427d4b57818209ea3f5c7eb0f312d5601f81e496a714dc01e81e496a304f40654b4f84a6070c13e4aef84a600220d7c1dd00e20782009c1c10a5a177c55685f1002606bc4768aef04f209fc2e2825304a21424004879b069a2d0c214895d13ea07840f188db0196069c02b824305e2195448287a50f5e1e343d387a110b21dbc3d186030aae295a577c52d0be223b455681c1045a2d34284834d168610a40f081e315de211a5a6caad03822d32476c1c10a5a2bc4283834d0b8a10a442341af802614b42f881c10006001c12a827d04f2050c4768af10a0e2d0c26081e103c606bc10f89ba91db07040448aac90db0abc3d6408984aa09e4116863f04fa02245a688ed0b0d004e0e0801307f7095443640138a5a17c45a58aad0382004c0f081e311b607045a6850907f609f413f8aef84a60944182800915de069c02b8242969b171426382790c7e161a5a5c1c10a5a2bc428383fb0b8a09f25a4c1ab168f068c00440138a5a17c455681c1168a0fec13e827f0b8a094c28380090d7a18fc1168017005e004c0ee898d0b0e090c2a4820c968b07042968af10a121714264827d04f200240a1822d005e01725a1c365069920e641c849a95470d142ea847b154616bc2da89fa91ff0a0c47b4135826a23fa51dc3b10b6228ec21d4b418c2a0dfa114c2250452065a59fc94d0c3d2cf61eb85b509a92cee1d0849a8cd712ec3354b39848208e44c6805d166f02ec13f4b35817e102c41b4b33820204dc07e4b31842a084427d4b2f82de057c02e46e7911a0b5c185830902761b9a552c431086a2a94321406180c601842504b2d8aea1682595c4090be12ca611781e2964f0ef420483e0964b194c2f54b23848208e432a88b10616240432386490c1a2ab42c24b2183c6077400b894900812c7e2888a1a8eaf1024426895d0be21954296834f16291aae11a85590ead16e62ed80af068a2c7c1f785b90b6a09ac35584fc963f176c38387030d5e1bbc13585b709f9100e24483fd080616fc1e280c90286191a31ec34b0c792c760ac8b1b888e127258cc5b907dd2c5e31a885109392c561de840914f220dc56f814507c22c4e21884949623176c057834512f92c3e04780930cd1286e4f9857714352c3637e897c942b135450a835a96171ffc1e94b098a4a17c2575c57715d52c1e32a8808960b19542f74ae795ce126a581c47d08ee21224d7c6ef0df104ee09b813b135d2c061fc827a95ff0f040044afd8af615d44244afb802a00740f04af98a6606a40ee4af7874214644664af581322bce050800895e314b42854aef8c7e297611682ec949b0e8422385f70c3e1d643ad875d0dee1cac38a859b14a6128c2bd857501c2052c52e485b8aa60c6428f885b01c6293211fc533047606a40f2823f09da00640204aed8aa60e84497884b0e2a1c8a575c9f3105a13fa555c42715b115e628c83450af22aaa475c4c111d52ba628c834506c10d5638a835507a51d5630f875509352b9e33c83ea8fef14442e985770fed273628889cc927f17542bb893e95cb14cc2f849af935e09ea19dc33b0aca0e3c571c62b0b7a139a570c4c509d2139c2b2833a95bf10041fe814500fa032256ec59313c217fc3194adb8dfa207c386876714452ace35686a90e0a1d9c559496388ea12820a3c4030802258c2e381471361208e13c827d056a029c4118636956327fc55884e495b314b42f84ad7874212822c8c70d0e321d8436486370b220c0a566c567159929ee1818a7b0b412966160857b0462296431b4ad5888a0c54518883990720f4a561c5ff15852b4e1d983ea95a30d6c27c8acf900a1b6a566c1a913fd) (ReplayFast.packedGroup 6 0x194c3d280750f3e030c299864d0f5a1e9c29687a906ca1e84392879301422d7c3ce8a7d055a18441708251052e1e344d681d3021a23540d3804906fe0ccc01147938f3a1cfe157877e8e4b195432987a500ea1e7c06185330c9a1eb43d3852d0f520d943d08b5f0bd21cfc12a83c10ef201f4392827a8ef30f8c1f0838f06791cfe32686550f5a2d7c00481d50e4b0b84522879a8df71ef414087b0848707740d782428ddb06f4173827886cb144457681590f39030e06183648a8b2a241f743f783ba005c0f143658caa1e7214ec61105c2094437d827904f606f41fb85850a8a1722061c5f10caa194c3d28b5f0c9a01d40ac879f0f5a0e8406184090f42111c425870d0e1e2014405829d0b4e16bc2fe879b05c2094413c827b036207041fc87a90df614644e040c38caa19343d68b5f01860d9226fc25312810da611e802f13450d9632687ad0caa2d7c53e82af0c22094414b877f04f604245a841d584a61bb203fc5c307c901d629b807500fe17b432687ae80ff01d429b87ad0f5e072403f87a48393108c592407f80fe2da206dc7250b3901fe3b7807f12ba1e8422380750f5e14dc1f48a4f0f3a030c0e4829d0b4e075423a80da853b187c2a6855b0aa629f4157878d0f4e18443bf88d5035208f440641d58bea17f432581d50f35072603f876f01861d7438a8b1d00fe11d41f481c90c9629f40eac25104f209ec0e081bd12be16142a4829c8393184453e40c385c229f203fc0750a6e1de45af40758a6e030c2fb87ad00ea24ec5af40758ede14dc06185f70f5a217c3d289490f4611ec301879b0b6217d42d3862f04a2257449d85f10f421e740ac8793087a11243bf862b11be072402c803d03aa01e403a806b024e048c03f80a311da007c55041d58c5614dc2f6895d0f42094442f87a512921e8c1b288af0f52165c3d385671432284c0fc87f8839314dc2f6895d0f4224ec128885f0f4a25243d1847b11aa07241b287a90b2e15dc3d38823143206f40dc81f90e7e01720e4c243043e26620c3c25104f6257c14b40c38ede030c5af8b7312921e8c0c3895d0f41061e56d8b5681872da43b78b7301861e740ac8aaf12ba1e840c3853707d2175423d83b315b61eb42f887c90f4e1e5c3d483510aee297c3b587050e2a18e424e84a1014e10f41ce81c9039e07541b4884f104507263e5836f14de0c9c13e88b7037a06e40e4800914322b8c1bf84df100d1f2e01b832f06dd1f26557876f16e6257406187a10a6e17c41d9847b0baa1e740ac81870f2610f4224877f0f921ea42bb85970972091452f47c987d214dc0e089330ae223b412a827904fa220c4af807d02411e5e0e084c1145a24ca0c3c7970f36061c4a487a3076611ec2ea82510a6e1e743d681590c160d943d485770b2e297c41187a70ed606f40dc8b6b0e2a002424e843d08922dbc3bf47978a6e061c4a485f10f4617543ce87ad14221da41b286ef0f520a7c2bb878d0f2e06a40d381a10f4e002412a85968f2f07740f281b106d22d645b287a6830f2b6c5b440c396e61dbc29b893b01861e5c3e48b57030e1f3c0d4895d12921f2a3e7ca6f0a6e07745a981b916c600220c3c18716ad1f2629b803703ca069c39447978a6e24ec11d87298f5a061e153878c81871e6c12882cb04f22abc29b893b12ba2dcc0618729144e26c44bf81870f9e1e5c5b887c892ff06f44bf4187830e09443d38b7116ef0944165895784f21f8e0e087a8830f09441658279037a070429b893b0fc601740c3824116a51ca65b98251059609ec4af8279037206f40e081b112ba1dbc061829312ae07e411d8307026e2d5c5bc872916ee01725bccadb0faa2dc402e87d316ef06a45a9495f810a2d423e5c4970c5e257a394c7c70f921ca43e54b7584f2078c01e898c96e720943d247df84a20b2c13d8279037a06e43ef823b04820174398813d12ae07e2412c53710492dc62e985770aa6144458f859d056a1cdc13c880513f706c45ac49338baa208c4fd85c5126509163b282450d1120d62a984470b3a20d430f44df8ace137c121807906dd2dbe084862b14320a6c5b6c56703f12dae01b8b5d835607925a2c38d075d217e211885e963f17dc2a98b1e8b17111c23d85f70eb21c443b3861f0936162c52f4adb8baa11ec06d4aa186a20dba3b9c43d0c51036e1d98aa101c2036c3b9894e9543111c3c94a9580c6203a3c9c49d0e1a1c3c37e87ff0c72035c4ce45978766176423d87290aee06c441145938f7e08cc3c940c38b2e2abc2c980c28fbf2cbc183479792ba0d943e547298aee17545ac8aa10e52029c3b3827b056a23921b2c5370be207040f183650a1602245a241878aee174c0cc827904f606c40c38a95001206ac0d387df0f2e2d642ab87270e3a1dd254ac0a7018a02143ec847b0c72207c3b38a5f0bea180c484879a8ee72a5431c459392ba1e842ef85930f5a2164326865905f20c0411989490f5e1e943c687a30352069c0d0847b0baa0ecc3d3800915b60fb412a80a704fa06c40e087730f51164e2c987af0caa0bec3ce45938c2e14dc317859305e22d722c9c95d0f421e7432f87a5088e164c5b4c9490f452d9e43887a88b2f2abc5af86550f5e197c3d287eb0bbe2164455841d08221e842cb87a296b702643bf477b8eca202c30f4779949e1eba3bbc5530eeb12e428884d68ee7))) (q (q (ReplayFast.packedGroup 6 0x112c2208afd14c9038e2e280e2835f0b2c305842e81cb1304282891b06f6150455840e3931a26c402e4041835e01040f0401986360d4c07080d10512006428785190a3e2cac3d487a70382130433c8855121e02245a487b0803300643d380e30972174c2bb80e509f606c406880e106360a241d08353092e18bc10987a10f920c645258ac50f5a1fe43bf826f0f3a0564514879b04a2182c16e827901ba0ad402e89f30c6e017c2ff89ef0462168c39c85590e3a153449740e581c615dc00c87a701a2038418d828907420d4c24b862f0e5a201437187150e6e23342d185530a9e15543d682130f420c6452583630efe00a4072826f15ae1e7411889ee85bb09440de82dd04f1038e00c87a701a2038418d828907d20e842ef87a90a5a19e459585710f421f2407187110e761d9c2f685a30b36216411882f9046a0c042a7855513de288a144c3530f460d343df87a90a5a0704556850b0a1202242e2884680330c6c1a980e10a6600643d1834d0f7e23ac3d4401981c22154299831b07420d4c2ef8b2b0f420a242fa85f70c0621643d6879b02b210ec42087a90aee15642d1822f04661e340d484ed067600640f245598e821c54251843d0c5510ee0ac83a10a9a188c509856707861e341198a070b4a1dfc3a0810d0e2a258c21d42898a662cac3d0885506360e842ef828910b21eb40ac86b10ab2188c3108a130ace0f0c3c68233140e16943bf87410e2a128423a843b021a0a7c3cd455982b20c6c1d0835301c221043d488cd0ab21cdc2518761087a28a43cd884f8c1618aa420cae510aa14cc42046b181c221542998ae506360d4c2a686b10f5221060e08b4b098223bc487808900111ac62a688550bbe14cc59587a1051221640ac87ad06360e842bb8559094610f4358878d0466168c39b876105e627ca358c1a915c515662bb870d0e261d8439589f305f2168a144c0e110aa0c6c1d085df04ba125c3178617088e198c52682f10aa2156442782890f521ac42e985770da611e442948158e461c5456b47578992002229fc47b15ad10be128890912be09ea1dbc5c707f90c6e06880750f3d09be32d887e84272cac1de84090a6614b41a78a7914120de42188b2714e60f7a070c0d103ce01d4070879e83cf1eac142879881c30d4c0688b5f092e205449d87ad0bee1e6442080e10f421d5c3d1834d03ce1e9c2a985f703ce1e9c28f847b0bae0e8453285710aea15ec2828af1096e170c0c8821309aa0c4c3aa843d089a09bc1f28af30efd09be21e844d16b60f92109c0af08f6175c2fb871b0e461bf43b0871507da22fc24d84a1085e0b2422581571091079e31784c111f2142448d8505036206ec004854704de0f042e482590f3503862eb85f707421f2422387a70982213c30f87530eb21d6c3ae87610dee1cac38a849b0946294c23c847f01c20f641ea831306360c542da83b709d228bc57e81a9165a14fc319878d0426079c336484f8a9a156c43089fe908303445af881512761eb41a987a90a321efc3d18b2b0f421f2452687a70a9a156c3c6823b03522be427384ed03ca064400c804100b2071a40ac52d0f521efc3d185770ba614cc28785df074203443f58b5f092e1e9c3ab87a10f920c6452588590efe2a743e782b5059e1e6c4fe87f989721da456086ef13f51f3e184830b04722cba3e4c5f710b51f063d187bf8a3215dc55147bd800a005457d801f03ca13a410e84c1038d1eee048892281c70c641d0851f0dbe1bdc38f836306b6038c1a48b3d143e28aa3dac88b09b91ece26481bb0a0d1ec626089d689bf001c26f4725855a1e3237dc515097227e233ccb4b0be10a7633c83f08503145425c894281bb09f40a182788187030c42a87a70f62037406185ef0bda143c556876f00ea1ecc206840905020a743dd86fb14fa1f0237dc79b0bfa216c53e87be853b0a74170825116010a062a986fb0e4a0a04223885b063216bc2d88a928f671ec45af80dd0f62030c2f787b30832154c2f6850f155a01d43cf87a90f4a1e8c25c85d9068a0e842388571148a1e6c30882e10c891ece03a879f0ede030c06e87a10f46154c2f6850f155a1ecc3d447b181ba030c3d847b3925e176443b83450e36035c5864797953a22c43cb47b18f622c8c3bf831106120b6459747b185521e6c168879796460c221b2c8550f4d0a9e153879a81bb030c42a87a706ca1eb406e8b5e85031ed414087c08e4b1ecc14087be894b18143238643045a1c9206ec0c3155a1dbc03a80dd0c0a17bc2f6850f0f3e1ea43d184b9081a10243d287a107420c64252836301c603943cb854d125e1c8c33d877312411e5e1d086050c4a10f440a44a586320e8436e86df0ffe1c7438884d50a9a189421e892101c2128a06ec0dd01862ab430286470c860b9c39240dd80ea1dbc06183e90f3e2ab43d483450bb212e430285ef0bda143c23a84a50f4a0e843cb81b109fa1cb4371870515d203741f847978c0a1e5c3d844a588ea0d142ec8419094a1e8431283b30a9a0fac3c9892e8f6310b44ea84928f2f0ba40a2827e8f271c14391436581860d943d64725950a1612254c255019511c6553859a86cb181455685ef16462104314831106120e54254813911622a741b28aa506fd0d961ca837d0a8211c4321884d0925030e061876e821f042408741d388d211641bf40c38caa) (ReplayFast.packedGroup 6 0x148c28e87c292670f142e44405880a2b1c198c33106fd0cce23483329233115c1bf48bb84a222ea481c1c3108d11ce239805c912f24b442147e5887a225a3edc7e50bb21f6a44bc54d112d207622e881c91bf10f41f34817877a205c20040df81be0d722b4c56911bd0cce050833307cd237e0d6833509d923664d6837e90bf00541f340418a5201021efc3df003e0f8240ec3df07c2226c539480190021352020c4c116921b6402047e78982286448d407380e601e40f147958786248a035c06b024d1e463e6878908d61f9a3a5c67d0d9209f413c80a7056a03a4181802516511cc6128827c8e5f14b441d46a188f62aca33bc8ed10fa166a2c9c6591295162632c85ee8adf0d143e4454b84a224620cec00d101d000600086a103390fae1a283ea8997091c13344338632154c1e988d90c3d0f2605b827c85df182c31341f782b61a2a0c7c1a70599063612389a0831300a41b140a38f5a028c3ce865b07e9028e3d6818905de18bc178860b04ae028c315846d031e132c0fb854b031a0a52051c60b0146065632c84650c510636116858881470bc4051818f0abe095c30584cb0b920df42a681ef0791028e0f7860b04ae0de44d7846d0cb218ac2a6856507320e441c683c90b9206440c68195052a0a6c08380a307be17a4210874a81470bc42198005000e14dc4b380a3024e05fc44189328793001c2b7895d12920f222b7c243077a10ce3d382f10f5214442bb84330466164c3c888ed0e3e1cec3ca83a1119910ce288859d0e721c743d088ed0f3d0fce28f83a10ced090e3d481f389661e920c7c1ef0c16095c1bf810d08b60a6c315818f03e6090c2b742ef8f5a182c12b8005000e07bc21983f30fc213140d185330b92139c2b2855f06fe207417789031252028a1f9c60b04ae001c32689b1027e189c314845b07e60dfa219c4cf0f5a182c12b80070f5e19344d8813f0c4e18a42b7845b07e7132c2a085c90c860f241f985ee8487068c299824287eb2a7416787ce85df0de40868433135506260c484c9037614b4284850704ae001c3d6860b0be2172455689c107ea193442388df05dd1a3e06e82dd00b916b6211840d069916061d0859a831313240dd852d0a12141c12b8a4f0be227040c483f50b92184c4f2874900b22c820c4c4c9037614242838257069a2d0c4bf88af11b60624120873085df132412b85bf0c5610cc236837f03ee1cbc2a58581052a041c177426d8262039a132c26d0b5a0992101c5d50f4507be101897703de080c347825713a6041c149829b1106217c4d9c39502451fde40287610fee28941a189b293cb184c30885868e9308842c3436d88220db2347c1ef040606841064203800a1a3c02782030e91275e0dd893a937b07bc002868f137a1d24149804f020e274e45e8976827f182c4214071827e220c10f805d00e204024dec203137a220c10f89d3027e26ea4eac5f7117d08a6114830293a707bc002868f02461cbc234837e93a315844e8422982b21dba101c1ef000a1a3c12b804f00920dfc16788c509961cbc309813f11aa0bbc114822d0406152a4dec1ef000a1a3c12b81a112ee26f4027837f09961cbc114813f00b927462b4837e938727cc3d449c1882a10a41a649b18c9a18144d7c627072a18a24d5c121024a01a402849a1858a274a347c10d0c2a1c243474999811e27b24bfc1bb0a5e065c0ee8507047215242c34975821a048a4b5c44707b10b36026820e843318d410c863083eb0b340fa829492c71ffc4058b3e8e5f184c397494383da08124a0c615021a0a5a49fc3c5134124ee12b84c9034225d240bc3bd102e2b7c0a2877900060322499c06f03bd24be0d88a2c924704343a3447380b211ca3a5c0050e951b7619986dc86c300a41b048238baa208a487c51915d91d2e0c68a8a8dbb006c3a545ab8bb21b7219fc5ab14750cee19d833e8fe317743f8490b8bba2ad22bcc5d90af11ac60d586b09207001457048778a3221da3a4c2570e911b6636c890e85d3144449f413b85d204ea071c23d01c523b628a892e8f9714d43e548eb8a6a2daa458c0d116bd222e2608a1c90ff0a8c3d64871898e274242fc61316811a764a386af0d3913f625c83b3068a0c6427e885b935e0f5a36ec345076612e428a831909b21c6c39186fd0dc619ec1f7835f07ae029c012808d01f90876019890503ca08740e343a396161b721b0c3a302ae0d84420c9e501d1200e59980ce8ff307c414d47c9874214641ad47c19006039a3dbc0570072033c07f44b38f821e7a256c389075911ce2c2834f075212cc256817108e51ac629a832f0f962d14276462183820c0226fc24113850b2e165825104f110be531863681c7069c4e140e18a5e07041a586210a12090411c80e28033006407087ab050e1e7421784de8c43070429786b110e1137e3cf87ab0c5e034431087a709be1ec64c887a88db314d448144df8a6a0704260890b0a0e137c36c82410472161c3db85411692139a36cc53516d629b45ba43f787ee29ba358c5c5038214bc5ba46798c421e9a311c96d0f4d18862e5896a81330264004455993561e3227dc47f15f910ee4c887aa885f00643d5831b8a46172c2f043018a522a0217cc6070abe189a144c51f074217dc2a9861f0eaa1d643ad875d08fe1b7c39587150b36128c2ba857b02ae1b62109c5f70aa6)) (q (ReplayFast.packedGroup 6 0x10f421f862b0a9a10bc2b885750a0a1bc425b814d102a135219dc33b09d9250e23f8a92842b0c0c251821515b924063ce88ff8f5623fc44c48df8c12284a1f9c55704660fcc4f148b9878a02e42f887db08010ce6572803301360134599810101fa008c0b480cf00ba252411b8a4d0671226601d87988feb08dc4a14469964e0f8c195834f14f210040a28b12866711ec59d4071937a027403883e107c610f4234845903a6187c30981f10a9a2004004804d00420832038c9bd013a171c2df83bf07820e8c0048333009a0dfc0f8829b00e21fd4102854d0042237c30f43a3937a171c2df83bf0782002414a833303e20dfa12bc4c904ae20aa1adc51f06320e8c1ad486595fa2b0c319482f8c6e18d43008afc90470964403480184b204243fc837e8f2311ec417475790f600841b844c780c6128a0fbc095098d05360a681f68037006c19e44c784b202e426346cd84b2131a358c10d150d1a3e23d844706aa27522a5c6f90b5e2002237c5710362142a21bc04d024e0474011843708dd131e1e28a6280d71de401083e280771ebc035803b15b21e9401d806b12fe22ac3c340dd803e21ea01dc7a50f3a1eac06e806b0076152c55d86b1013a1a3c05381c10f4611ec2f0850f0f5a17dc318876b0e0a0fb41f883b1068614241f084c703a51ac63d1847b0d62029c47b87a10f5a18e44108ac48d6307045168b4f04fa26ac536403b81ba2aec06e806b00751a3e04e80fd01f62b040198a6f110100ee3d487ad154e1e7c53e8725007e0b740f78af90d1e2a0405d803b00b91a3e4478af9150203f20a3c865013e002206ec79d01ba274c0a3413f8a522d2444c40dd80d6051c2a581c10c2e046406e8a070fae029c05b80bb0d1e1f343c8809d032204fc45c85c70a0e297413c468f88f607041d983ed103e1d9c508879b04a21a3c411803902d215c4080850701361d5a06ec1c10d62027423581911172171c28380dd04f208b402e80390d991ac63d187a108f60ecc31181c10db220a42b888228a970704270c0bf07f628b444789ab00110dd601f832b0a6a0dc20c8c09d12b5051e0a387ab0f5205f628985e0828f01ac0a38ab302fa0d443d38077807e14d4452837306e20cbc0048a6f016e03fc03b888082fb01ac57087a7007e02fc07f84e102fa220c1ba88eb10ca0642270c03f017e03fc13d827f0b8e29bc0de83ff120223aa1bac535007e02fc07f82510c16152c440888300ee23ac0f28375014a138404185c8828f01ac0a387a7007e2be429a88a500122bbc04d83510d612be605b809501f92bbe50e8ae0828f01ac1a781470f0f12cc3d447838f0e1efc3c14147817e051a576c79b14221e8a570c0bf028e2b8407e8aed069d064612880bf077a1cc4004819110552bb601a8a6e95c302fc07e80fb00de2202519c47914652b3e567835e80d701ac3d7485b834222f40ed470187660c6442d82e883e71e8c3cf87a10efe11ec380406b80d607cc3d447b185421e6a0bec13902fa0bb2150c2a10efd07ce3d88429082a07ca56fc033145608dc0d38adb837a076a358c32f008a1ac2562c2f312dd28ae019809b14552b0601c816901f12af62f085130f4d28ae07c815d82ba28aa55dc86d0efd1ec63d5806b0f612ade28785e0956b22a413f4ab38f561ea4558c79f154f146c2f04aa595de09f40dc80088e030d140aa84490e02240a551c6650c51269608489a500b92a863c68a9d85561dfa543c45b024101ae3ce87a500d6274e180877e92771c5449a430183820aac150878d0f3624ec12887310d1e02dc071800880d72a1c3d781c113a601ac20f879f069a0c04290c7a705fb14842f0406b93a61e8c23d81c10bbe10ac3d0803f0a5e22640f18a9d0e1a23dc2f082fd093a10f4035829f035229ce28e87a680d709443988a730d1e03bc0354a9d88f61bf43b08a391422029c398879a93a7070405f83fb145a1cc45a7829f13a60022318c47b038222fc31882b50ae209e42e2850693a7069c04d803313a6076a481c47b15a50f6e22b846707b6240c1bf47258e4a1eb214fc79b053e1e321e7c3190e3a1ffc1e789209527053424e4a8b94fa1eb2500c47b1402208431c4a878faa1eaa3a4c5090a16131c3a447d58382270429687d4950b0c64585435587661d943b587ff0e0a0d52072c52501c929ce0798a729503026c004413f8cca04fa539c1691101240e3038abc838713240e14007800e240a101c2030f5d298e084808a8db317140e086d914dd29362b5820e93cb07044f28a6f04f923a619b88e8948b070459c4a3b83822ce40f14a2f806600fc3bc446f871e11ba516c1c104fd22860ba816300b91d3e0d488a0817b03ec08080bd0e9d28ae0b4805c944f18145434a1d813602540044a0784fa09fc4fdc9ab14dd27e62c185068387070c28449ef930e266a452c1b9114901160d58045004505f602c817c805b00b4080403b80761b324f6c03b00b91b360b481008d970d1c36586cc93cb00cc0e0827f04fa0fdc57d89d3910603e236cc5290db126ae01989b701fa220c00e81da9343105456c497f817e051c470c5f10fb714b455b47d58a12142c2e28279045a2d32281c0bf16560ef459a8abb0a0629bc486450d8fb6174c2ea87d48a0f143447085068dcf194430286e687ef07041fb497795be0f8a4b3c529098223e453785c88f87) (q (ReplayFast.packedGroup 6 0x159c31782f1088e17dc01d876f02b2164458b847b08f211fc30b815505e218bc01d81410ede05642c689348b230ae43cd82bf0f32094415a827903821ea40d884470b2222543d345918c2e15ee31782f10cc621520a0c0190edd01ce31782f1079615ec03981408abb208446e414180761dbc00c87ad088e050415a82bf05721e643cd82510cc6215413c87a70362070444a87a882831eb422385f700761dbc0ac8b1708f211fc331858d094621543d381410ab916363d685f70e321c3c364880b04521aac30f457b807615ea2aec5f7162e11e41f985530ef613ea0a0c55d028225c22bdc76f0acf1eac14385e4842b250c10a446d88da1fea26bc7c10605131e26383398d8e1c540ac8338898f1b0c36386950e2a131c07543f3846a0e9449b8302801f003c57e831500550fb63018b1708f20e7c27d438788fe250c58b870f070b1ffc4a64339894628cc35f86c10ec21ffc4a6838509f50a66314860b0f1d062630185ff0c020acc35d86f082830e0c1c3833880e722e43d2882f0076062415a82bf05721e643cd82510c160a5413d82dd03aa0a5c09e80850282257c1f48155074201cc3bf8113120e292c1be884f16da1e9a039c3e902aa181c039878d07e61e9a0c4c7a5105e22e400c815903121dfc0488449043a1c3438c870f0ec21b243ff830315420f6411a831305321e9c5028a1f063e16c427d42998a66159c14c421d889205643c8893502a906263d2882f117200640ac821d087a111421f81890e1a1c6438787610d921c741818acb046608d4432878d09f611fc05185af0b2218dc54c87a683131e9441788b9043a10fc222843d023200640ac81890f3e0f3c3d383ed0f3618d43b686c9060625243d1847b14021284056859909ad0fb63d2801902b2185c145858d0d7e1bf43b089490f4611ec1d983ed117e128431b80ad0bfe15ec4f0458d82b20c0c2b58233046a1d9415986b70e3a1ae423f866f0942166451043cf8a6e1e9400c815901460b343c6823306061afc37e87610c6e15dc3d488390fcd06263d2882f1172087421f8445087a00640ac83a115ae11d423f847b0f460b343d3851f06320fcc3c683cf0f36180c26b86bf0d861d8436f818909f5135e1818acb0ad608d442487650e3a28821e7c60b109e1e5426d89e8859b1e9423d87a308ea01cc14f80a383521e12039c5330c2e028c3ca8072843b046400c81590c2e238438687190e1e1d84364871d060608bc11982350f1a08741a9863505161adc23f8637162e16442bb858d0b5e1ea426b8acd0f4d08763cf83cf043a159c0d482cc879f1e9c28f83ce91c3056424ec49d126a236623d81548d6f05641818acb04661ada039c60b142618ac236837f098601cc0048259126522e641788998f56210e14388f68ad70c0c11a856a8f2b116c3ca46358f3e1e6c5768603057227f42088633138618d429585710696272c23a89dc90730d0c1a589030f4520be01d876e902b14dc4f347fb8aca18aa3c2c5330ace2b8a3c1c4fb005617fc33386808f03182c31444fb8c6613ec31a471f80c203a20bfc10d0d620494024817e8d1f158c0f882068cef116c4ba46658a3e203a303c60b09b6094414b810d11b10e7e222839f094516fe57e8865105e08c424c8a7a8ad72b2c181886508fe288a0efc1c703bd136e236856b0c55080608686b1024a0124100817f02720a4a10ac2150c6513660758abf060510de29884ed09ce0cbc51e403b80761eba19dc09f10f1053629688e6800b00140a6403b80761e9210ec5330ace06a419d414d8a660872039c4c30abe25e201dc03b0f3901c61df8ab8807701cc0a6803b11fe093c3d687990f4617dc15f89d50eca202c3d68421055e29f439280710efd093e331884c80e7053401d824f08421cbc47081f700e61e1a217c7830f09093e127814c875f115c509424f849e1dfc43a82ab0c161e34551845708ce0dfc2b1866505dd093e332846b013a210c31685bf0c12181c3a1837e80e7108401f853712a60dcc192807283ef23841de894914f220dc5728145092a0de422b8a75158d05363d0879d029a1eb4157814d12021eb422385f70076093c44c82bf03ee1e8c23d83b30d1e275458b876502921ffc3cf898f129d07de480814d03ee198c45341f780760534480824f0efe1c943d68a7d15ca1eb40fb81ef0f3e1e9c00480330136069c21b814915b2243c3d443398e3e1bdc26d83d2849f10a420a8799057e1eb43d1868f0f3d07ce2f287aa829b1e840a6879c80e70ebc02c80790ff601ca0c0c51f0aae0e843c041558f4625243cf414d91320afc480814d02aa11240c08ad90f5207cc3d188e510a21e420f9c94915ca1e7c3d3893506321c3438787610ffe26044e141818892046420a8429138207cc3d1879f0f520ecc3c880e50e1e2a143d3414d91320afc480803b029a2b643d4877f03020d443d1878708f6239401f853712a61dac1b9870507120ebc31c8169159106062bb8949117217c4572879f0a1e1e9c1d08677063212e42ab854f0aaa1e3421783390f3600243018247145206043b2876b0e3a093c34486e309b20ed41b186f1001a19ca217c8b903de002419cc1a70671053615f8415085227043d1879f029a17d445f876b0e0a240c1a287a90a5a24aa0a6c7a3076611ec3cf8787074214b407287a715aa0c6428f883914b2) (ReplayFast.packedGroup 6 0x215429985f1094e12ac068835309de21fc3cd82510f5a1c942fb82af00aa1dfc0d88a0d020904f6044800d027a1dba044c7a70112067c0068075042a034432c862f0f5214b405185eb151a1e642d687a3057e02bc1d9814f0f36180c0c1414f833606743bf8233029e024426b419f8112087c006865912960034412879f001a19642f6850f0f460d141d98319033e0ba438080d50a89087e044800d0cb224743b7408981122a2a10ac76f15561ea2044c7a701121eb2000c31909ba0d8c26a8b3d004e12f404780008113154c10a80d100ea0034317821f055e1c943d4877f13ea2ab456c80890f3e103425584a70f320c6428f87a3020a0afc1d9808d07ae255437985b70cfd087e2a985f700ea13bc28884b9043a2c7c4e182ff0eda1d943b486c90cfa1c7440586ef0eee135430f89cd03320f440d884d8843b0afc17a879904a22dc210ac7ad001a080615787250ede1dfc21381ef02da28740808105006603ac00441fd93e620b4174418d8efa07f445b8629031a189a0fec461122907a60cd8a9d0339067e3d182e9068a2b3a0cec78d0516182c1778299135e06362b1818c833711943c0418d88a60dfa091c1090245060e12388d70d3a1aa425b8767132614120bfc7f3024504a658480c10b5a0392082c1ef024e04840268109001103ae22a846301af2004309837e8183108c434407781820414045407580ee07f403b80d1001a01d43cf80eb0f5a19644a58aad10aa1e8c3d487a7068a21dc17480d702fe1cb2075c2f100ee0344458800d0c5e028c03b82f1116203ac1288a7c81d70bc403b87a90bee034403a879f1162003407587a715ca10343d1834500aa06c413c827d056a029c4e1882112f901563cf83450a32015449c8aea80ef01dc0c1800d00ee04a455587ea825301dc09481838fda1e620bfc70512f901de006862f07961dbc0c180770382066c3cf84250a5e00fc0f1819d016e02ec09f817f017e06320bfc03f084a05fa0ceca2d110603fa0cdc1c1033613841a9834d0c4214820cdc353001a103c1a686210f8617820c4c233155101de0c1876f001a06243cf8425007e01dc05f80ff02ca05dc4088ab5110206f44fd4077801a10941a880770fba17820c4c183154e1ea20c1c76f0312060a0bfc8db0b0e05fc02e837b15f60ea41a0418d807e070429781e30a0e291c2e2800904f22bec10f817e8313003455587aa83071eac094c76f001a109c2c487ad0f5200343b7813d05e604a43d3417f884a204407d8101017627b209ec42715c904a628885530bee0bec50d410387660faa075c2fb16e1028e5568089838214b456c840d0b5a2bc43a4808907ee211a039c51509f901862a988ec80ab1ea42bb879f068a25f454484fe80570e44011400d801a1e92007c6a70ec206344978632801b18bc178803b0ede2264178862f007605043b781590ace1eb40398199027a003c02a86bf0d861b1c3b086950e2a28cc1cf849d087a040c05180eb001a00ac01488d900c100ae27d85bf0bfe11fc3338ad70d0200aa081c54d0aae18ac3d385bd1061028e178862f00761dbc049808f02b205042b380730f5a04f400780550d8e1c5424e843d0d8a1cac119819f0efe028c1d285a1094215d416689f70f4e066c33940a385e218bc01d876f0126023c0ac81410ace01cc3d6813d001e015435f86c70e2a127421e839f14661d840cf877f09f616fc2ff847f13ee2b5c339879f03360f3c3d3400f8c5e0bc401d85670f5a1dbc039813d028205643c6810302521e6c301800f087a10fc22280a30f4e05fc35f86c30ec21a5431a8a3f09f505fe301815906062b2c11a84fb0eda1dac3b4867d0e2a1cac07380eb001a05fc23f80ad15ae05520bfc84915fa203c332854f0b01003e0ac8387001d04a6081862f05e21e34039803b0ede05042b387ad027a067c3bf81590516182c26d8129087a10fc222884f014615342b187a706fe04340bf86bf0d821b0c36287610ffe1a54395833f01d60f5c006831909a6238c3c1417f82b20c0c56582b3031208d435c84fb0d4a19bc3b2857509761a140c181e8825305641c3819d07e61ada081c62f05e21e34039803b0ede05042b387ad027a067c0ac808d011e024c094879b0c06040c21e843f088a0f3405187a700021bac360870f0eca15aa081c15907e6040c35f86c70ec21c541f641038c06056458b847908fe0fcc0478acb0d0e1a6c5878103049a060c14686b50d661c543b28214825318bc178807300761dbc0a085670f5a04f40cf877f0c16136c094843d109e158c100837e8253159c31782f10f5a01cc01d876f028204f40cf877f0c16136c0ac819907e604a43638715093904a6145877f02821dbc0ac87ad05e20c0c35b822f02521a3c1bf845b02fd067e0ac8091089208741c3870f070a003a09ec2bf0f320ae43cd8251056a09e40e087a90aee09ec0ea82dd0c160b0c160876f02b20a5c14a813d12be01741f4805f02aa285c34583a10a321a7c0cf81fb046607e42d1853b0e8227dc49d419f87420754128827b0c160a5c042800900161e340cf860714961dfa0fec2870f5506760ac84c680ab05640fe8302801f05641f98339159601543408b1708f2067438687190e1e1d8433e87ff0c6603ac00783d8833b05641f98339159624d41cf856b0eda19f40ce80ea8acf0bc4317803b0ede))))) (q (q (q (ReplayFast.packedGroup 6 0x249c50f89630166154433a412b8e4a1e6c15a8251052e041c465805d009204244df8009021a26b41bf8131025603a40468025005722f40d3802b12250726021806580ca1eaa0d6c0590dda12a455a412b825609b20d2c5370391005602182b50029061614380c30f55005630b82af14fa1c9439e877f0c22094446588d5135a07bc0248a7712821fcc1bf800908c60e9c082801f002a0e6c0ff807a818322d4032c5e71322147429187a90f4e1e7c127862080870bc40688b5f0086018e45987988087010c15b879880870bc40688b5f0c2e0ad4180879b0c22018c3d5879905760af417a82f7055e0ab439289bf0efe1e9453b84470012002c0c285b30b4e16c42fc85fb0c322784251870d0e321c3c38986a70ffe258c39583d30b4216942b8864b08ea299c3d1848d00860e0456a831f06fe1e7c3d38561034a0302021c8490cce0ddc3418735008615f403284f11491061630b8725055e1dfc30889bf14ee0024026800b0f4a111c3cc82f101a22d7c10581850c3e15342a987a7035a10dc10689ff0f3e07c40f687a9069e24d42c2870d0c961bf458887a3091a12441bf80c90ad20cd42f484eb0b8610020c2c44706021d4c3ac875d0d4e1bdc38a89991636128c1cf8a53126a11d41ce868b0d0e192c38586d10cd2092c2b882b9076602bc2ee81850d190ae63cf87a3090210441008313064620d42878511049e0daa105c4470c22191c3228475163a1c3c405861f0a9a154c3d381ad041e08344ff822103e21612031c79b0c220bc40688b5f0c2e0ad403185b105ea0bdc15787250c32186c3bf87ab0f3226fc53b82250ca60aec15e80090f46191c322800b015e11d42b886e90e0e1bfc381867d0ffe1cac07483d30b3a16841ac8a9480c71e6c30882f101a22d7c30b82b505ea0bdc15787250f561dfc3cc89bf044a194c53b82bb057a00243d186470c8a002c02683b3015e177423a848b0ae218e450587070dfe1c0c33e86af0e5603a4135868700be018c02e85a1044e0884105426b961e092c0c2868884cf1034201425792be22ea0c2c5a9030a09aa112c6531185060e30987f882ff185408681ef0b86171c0c1894105360134112817e849f1ea41a587a2848707ec39242018886290a054c26704d206d40d980a881471eac006c00d1292028a0a0c0af08f60502006c0a312ba00320fbc32506fd028e05187aa82831a844a3855d1215028e051862f067205042c981f682830ce412780a304020ae40a0879f0f4a0564576885104ad05061a682430f3e0d0429681410f461e940ac847b15ae1c3417d87988683182c12881c1155a2b6449e83db15e21af4315414181a205043d242b986720e1405142578f4614fc3d2424f81460804068862f056a0ae415f879b06f614cc1c38339151a0ef41278b15069e130412b88f910560964004424f877a10243058251105613041a7834108ba093a1bdc60b0c5e0f3419c8409077a0dec0fb43cd857e0ad41c3c00d0f32094449e87870f4a0e1632c8a8e801b18bc006437b8cb22072051c0a30f550876027817e81471eb4051821d0af50d061de8251069e11a441b8a79141201f4218861507be28f42e443318c2a0cc219fc4bf09f1093e1de88f50e8a101210ec33914fa0abc10e872483fb02bc0fe421d81421dfa007c5d7001d07f635386fd03f900363d082030019026604c83e081471eb405187a683fb2c644a340a38672080431782f105460abc3cd80a30e4a1dfc050824e81470abc068862f0f46080c392877f01461e643f582bf015e02843d2847b13aa1a84410890a814307bc20c845f067e0f041d180090142069c0268105024a220c4dc40a381a21e8c31782030bee094405187a502b2050425987a9038214b4318874b0ed9028e3d1879f0bee18bc05187a9043a07f219fc45f108a02661ef80988677102440b42fb815e1a9c17d846f04c9080610087aa8413006c19e839104110a06195853511220cec535402180420022100c3390ede0bc43178281007608043d6865910110a0631785d30bae080c3d482810f31080630b820114f90ce618087a0865b1054213820300750c0e22c80d6860304bc42187ab05ff00342e985d70f32004e00987a88003147c00042fb8bae1a9c3b08a71128d01d609780d10c5e0bc403a85d30bae172c3d587990f522ab40518662825f18bc03a85d30b9604bc3b742cd8faa2b62097c7ab0f522684101412d8ec21a9c097812d11ba09a20cfc19f0f190676294819c833f143c28b851d033d053e298814e818314c4060415b82b60fca002c1ab00090a36297828c83ef10240fb42c38bb22a9a160c52913c90ace0d587bc85331754481400784a6001a022c02f00890a3620989508503105428140738bb201ca03bc25500ed040e2ec810284fb0944469424d883e0cb211ac5d90501087e294899e80370e4c00d421586021ea20cfc7a70f520676260874e8337284c31540c7818e0172094c24b04d1022629489c480eb022403a85e4811300343d54055907e1ea2006c055011204a400641838c2a0024384880682530f2c31781290f510156044800d00aa196442a414f93a203062768437064e035a02ac00d01120154060879e80ab02240068055081a2b9209ec9d109cd015609e80550f46053c27787ad0f3217dc58888211385053e15f879880ab022409e87a3001a) (ReplayFast.packedGroup 6 0x102c05f888f028e03f205cc3c501721002084c311061205d416741058c0a231a075c2810a6a23e45a340e98f5a0aa43bf40d78b9e1e8a06ac2b502510336014815701d103263098330818b1c8430f400b81a2030c00540c1898223ec3f788f903462bfa058c47b07e102a62b9833e814314c44944099882a2b92034c421150501960dc885a809f10844ae87788077200c07e402f837e27e2012c177114200ea005c02f0f56002c027862f0c9a225c3d8864d0c0a0bbc4d886290ac62462011c52d038224f42e28508802b013401186dd03e20812005c7ab009e00bc00a800b004a2a2a015c5c10c950096068802a801700941f48409077a21345958ae50fb629e441b84750c76190406281d50f5a05543d287a700120e842a983df055e10f43bf8755001617f43cd4015951601a404687ab009e00bc06887ad00ca1cfc30881ef00160b9446280cd047a012400a8205034e043c004401583e20a3c0e9801480cb1eb40688065013101a602787ad00d229f415a87ab005e034417182e50f32017402f80650f4602a43d280a10e7d02a605785dd02b2135c07386910d261a5c35386fd03fa202c39589470fe202c413285b3049211dc10886710d561a8c30f81b7093213cc27b859a80cb0b9420483bd00ca19041ff80c900fa2c9c1f1838f06061cfa034ca7d009e00bc308873f001707bc53b80690152002c0048105034e01343fa8125052204d410240998c2210241de82af137e1dfc04c80a983de29dc0e9800903e2069c0268293040a1fd408389ba80d307bc53b8af280cb102440a86990bd60d3c299833a80571844015404f80021e82021c31d004e0722017caa100021c943d5864d0c5e225c3d040258ca62a3a000c3010f5e010c01280c1000100ae12882e104ae0a5a012c0630001005609280690241000600087ab0c9a0f2c0688015005600942f6818d026100963268aaf0c9a0092015c301125a193431389b100561df42b18aad06fe1234252402b8c9a2054012c301125a07a43d2879f0efe0aac3c6886b153e1e9a00ac0010f56193455780010f560c04496864d0c52116c31389eb00020c0449687ab0c9a18a422d81950f4a04343cf878d02b20e84119883c801707bc53b829512820a5c00481ed03e20dfc083804d00ba08f40c7838d07221ccc08d802e80031eb4545861110da1c943d5877f03de000412882e111aa09f44d68a7712820a5c1bf802b001100063cc801500021e8c05785dd00160d4c0d287a502b2111c0ad8a67044e11f404980250d4e082c13281290daa1a1c0da8346804b056406886910d7e03a4133822880171774057886d0efe1c94545801501a21e7c00587a502b2111c49a815b14ce089c386871908fa024c35386c902520894114400b83de1844329800b004a013c00481a7009a1fd4032823d00ba23144644065834e01343fa87f3040a083c0f8856d071a118c39984b109160172027c611021203ac53b80d705c60872012c1ef0a6606a409e84c306fe118c02785690fea00243f981228017121422a817f124500063cc886d0efe2a2c30887250796034409587a500021e7c208800b047a08dc02e88c50922041c14b82930c960edc0f8834b0b09002e2088537102a07bc0058827004a019400480c9034e01340c78137040a150c4d9856c80cb184453b81850151009620881ef035200941e1848d0e8e0ff41a58065009a00dc3fa81c710cd019638481111282088c03288c48017104429b881503de184431e800b004a02a400481a7009a00dc3fa81de815309640c140258352053a005c3c3091a0ffa000c015088e056c0ac886d0efe1c940fd8a8b01a20e8449a870d0e321c3c38886a70d9219f43ff871d0dbe08a411782310016099407481b1004a02a43d38553000102a629988728017202c1d0844707d207bc05380ab0ce21a2c34386d700160d240548009031e15344b1861f01aa17e42fd835d062a1bc2054c7ff088e1b34136808d035224843d3400b888e07bc2ed890f0f4e06a413680090016092c054426d8c2229dc36688c5011a20342a6896284cf08c440741858c8218fc4ef418383de04241e28183030900be01781a70045089e37a899c80870a1c021422584621a1a037c88300de078a106c05d130e160c322420b8bba07f20ffc13905d5040e23a8102839321041af412b8c2208943298a5b081a122413382e505c6190c280847280cb00f44334015802a0c043d7403191361594451402b8062046c015404380861eaa00ac2f300ca0c0400a892d056a04ac45a87aa830f14243d44065830e1e6415a8015060224b40958064830f0ad400a8301125a061c095c64d0255061e45987aa830b13342e44015802a1eb2098ca830a6e10b2086c64d13620432095c6450c5210d44d7810d932e189a059c549044e1612025c3b507a9005618087af0c2e00543088a8a808703440614015854600541f48043056a03440c3879a8063012c45e818f071a1cca00ac0d1030a0a8c00a87a303921e9422381590086185c15a879b04a20abc3928297135a232c4df877f021a041c084837f00ba00240598b1b094624d423a839d0f3e192c194803106da1612059c2af0efe1e6c15a8251052e041c30b87251196017408689ad06fe0e0408489bf0012056412e87190e1e19f409580b3011a00ae024802f005502ce22387ff1332)) (q (ReplayFast.packedGroup 6 0x1e9a01dc99100761e7c2e889a8807722cc141828500761dbc3ce847b06a600fc0ef808b0c0217fc07b86fd0ec228e414c8637014e0d0c1a3857103821b540df86d31142111451880f90e1e023444e40f791661744141828500761dbc07b87ad0f3a022c301879b0bfe18042fa81df007e0d4c23d825d0e1a28c42f0896d0da6067c3d386d503f608f41a38ad3103e1d9c31b858f0936128421e84490292066c3bf86b10cee0acc50e8051048222ba045c8b303be0a143b7803f06a61744141803b0f3a0ecc23d862f117e1dc43b2876b0de61c3438285e114720a64053826106860d1c34486d5011610fc22284490da61dfc29d816b11a203e42c3833f143903de1d9847b0bee25bc22387710ed60d54379870d0e0a1e7c1e9849b053200fc0ef89a681170ecc1aa86cb00230f541e9849b09a20e0c008403b8ba222cc142825d0f421dbc045843107d200fc20f803b013e002410580eb0c45022e45982310f5a0a143b7809705061e742e8847b01ee022c218803f083e040207bc0970782000c235816b0322046c1f28121083e0e4c08583270679022e04b83c1000605244508163047206fc045811507c20f94315841f01ee1d0c19e81f103c5045621e846708ae2c5c1bf86030f3609640fa408b812e0f042e086090c1622dc08a876301e6022a118c8b3050a1dbc2e8847b0bee25bc3b2876b10161c542f0809707820d6c30f843d07c2107c118435b8c3a165424d40c18f4e1e843b780c10463148c3cf4207846215e2036c3b3068a0d6a033c06d00ce0dba0e4c23b0a6606a410381dd039208ca22ec535112111664c58241020e0b3a22ac02500b9114e05b8095158201dc02e4389879e2b921b9c3d10c490dc61b9838906e108362208848838b083402e85c1038a09e209fc2b7016e04fa0b8c17100b90fb61f6862488a3233441989fc861314dc1c885f282cf0c2418581671315110e1bc837d0ad910de14288f687df059c0bd805c87770efc20187ee864f003450c846d06fd06361de818c804f0d141d086e30e0a2ba41f783f1004e0eec23e866c801b185c49683270bbe00342174327864e22da21ac3230fc60fec1a644338fc60bda193c7ab125a172c55b88df125a172c2de84e5064e10c64d4879e885f216442a87aa8447173c17e41d383a606b4467418d844606321f5c20b03762d9a19ac655066905062ee8140825b175c09642e78bb20faa08dc16b023502c62ea80b082b30b9c0ac438182720e0205cc41301710d260ba8348804b0164012442d892e198a215c4970cc1109e24b842a884b125c21643ab892e0eaa211c4970929106e24b8492883312c43d24417895e1e92207c4b50f4905de0bb87a482f705ec3d2416182c21e920b2c1650f49059e0b387a4881b120c3d2440588a61e92201c4510f4905e60bc87a48803103c3d243ff884a1e921d4c3a90f490ff624587a487ef121c3d243f3890a1e921f6c4610f490f6e22f87a482db05b43d2417182e21e921ecc4650f490f5e20d87a487a311743d243cf884e1e921e6c64f0f490f2632f87a48787195c3d243b7881a1e921dac4190f4905ce0b987a4874f194c3d2439f8cba1e921cec4170f4908f62b2823c8183077c060439b835202221c8c4230f4909b60db826d0a82099a007c2c5001d0e3e195841f10f10e3607289c104ad0e1e32a82d7061d03c645081bd01e222221c2c53310750e0609b89c686f702dc45d437784aa0f22087c1bb021d0dd629a891086db077c01f82b886d710a4455435f835a172205cc22301710b4e2e388a102ea0b4c4cd40eb883e03aa1acc10d031e2cd2060c41f01810b3e167829686a30c1459b898a869f0d142ec897d0f2623b21a5c02912b10d2612089828683262c183433f8376070219ac5e904d9063620383fc818b111c28f83190aa606342d885b5018902ce27780b2818303043d4402f805e1ea2044c0890f51043e08787a8866313bc507420d841a1ea2011c0230f5100c601887a8801f003c3d443298f661ea2166c2cd0f510c9656c87a8864718843d4419d833a1ea218ec89f0f5105360a687a8860713bc217400589de001209fc13f0f51039607287a885f729143d44007800e1ea217bc8290f510bd636c87a885e70fdc3d442c189de143215eca2d0f510aee4b387a8843f087c3d441c383861ea2146c28d0f510ae651d87a8856f0b043d442918a0e1ea2147c72f0f51010602087a881c303843d4428193ae1ea213ec9db0f5109b648d87a884cf228c3d44265955a1ea212bcb090f51092e47987a8849329543d4423d91161ea2119c9ff0f5108a643887a8844f23bc3d4422591f61ea20e2c1c50f5106fe0df87a8837706ec3d4422386961ea210ec5830f5108462bf87a8841713243d441fd8a4a1ea20f8c5290f5107a629687a883bf14bc3d441d38a4e1ea20e4c4ef0445071e27785848383142c3d441b78a0a1ea20d6c4c10f5106962778350832b13bc29c418f89de0d3a0c6c319088e10cc2a583d2830b0b443088644830708ec186417f82ae1c7a0adc109061609041674147807e02fc0a388891141056602d81ac82ab22840798888829f107c1ba41478826261209ec03316b904d63da87ba82630a14459412b8892224a094c311136a0c2a091c6550c8d046e04e81268223154c28f84d480230044191410f807e14bc0f0410d807e) (q (ReplayFast.packedGroup 6 0x3bc3d680230e7d02863d0807905fe1ebc00180b70012094c4f78039014214cc45240a1800602dc00480790f420bfc3d7825313de00e402f80bf014e07541f487a7004a1e7c21488a70a6e21ec31f81a5065101e600180bf0f56188c022c0bb016e02fc1f4802f007e14d409f88a5034a00240d5807911520782017c5cf07d20d343cf8aa7064500961d080bf07660c64166834f097225942a78555040e2c0a011c0030f4202dc0ea80090066008c079816902ba266c0de85c5004a0bfc48288ab0bde1ebc3d3879f0c9a03143d64025800602dc05f81d5001200cc3d585cf005e04fc07b8ab080471e8400180bb017e0fa40198101004a011402e80230f56109c01781ab10c500be05f85cf07d20ce43d387af0dda17140be802e80ef069c3c64023806602fc0638905138210a419687a700461e7c18c8515018a0e842ec84b9068a01663d68ad10ae2289a022c033017e1e8400180a701c61e340228905138210a43d380230f3e155c1a74045817e0fa43d5842704f2171407b8622804b00cc08080bf0f42000c05d80a707d206c40de87e300ba06942ec80250f56109c03c8abc804b02fc2ec84290f3e0d144be87030dc21bbc11a87a7008a0c4c3e440038006221c13f81bd004a1dfc0ae8a1d00ed009601280b5011a016408c80bf00060af42ec83e9034a09fc0d8888704f6171412a810d0012265401989b701ba028407b8abd0f5503763d083e9084e1e7c4a280730f4d00960018024816b000c0128077910e03e4019807680b3000c443805900ef23040044059817e000c15e85d90066027c07e841f08421e7c55387aa804b02fc15e85d910ea22ec1c080251569000e02c81bd0372037403b811910ea2a8445d80b5000604e203bc77f028e28ac57a805d00120f0403b40dd80b206e40de80bf07d2031c06e877f028e057450e898701f603e4196803f084d037643a88bb02a502862148953014214dc06e80fc82731ebc05180bf00b21f8c2ec81b9037a002409c8033013e0b7c22a80f8827302fc06382ed02720b0c3cf803f10dd016602c8377154902d605f83e905421dfc3cd821511761d4416f82c10012017401280b502a50166019805902aa069c0768a2b00ba0a8416f879a82ab0a7c55082771455016602c80e314562a82078c03902ee03fa05fc7a3017e031c3ce40bf817e223c0aa828b05420a7c0788adf001105563cd80bf11761cc43f1835902a70ce43d741478efe2874560412981c60194004410b879e0e9c2f7407991d601e43e540f184aa24341e281bd08a503b611b8ada81d300cc4d140c78216005e00b87ab018e1e7a06dc65b0bdd031e06d80c7007e051c29b895d014210a40d28756802f005c05f88890252228407f84150f55005e3d580f1016e036c5a480f10176005c0aa80c713160e1c16083cf0842029c06d81990f4606440a9834512fa1e4c37d401781e20d4c06d8199018e005c074817905a603b43d58ae50bde01ac32a865b03361f1c3e980c50fb1066e0c885ab02a506463df87e0802f036c00b8039131a29bc4cd40e981b6040400e80f10176262c05b8353018e03a40048191115d03a606d81010be20734165879b01d209bc50e81a10e5103a63cd80db003a03c405b80a51012196c07441918012068c0ca40f19112228409480ff0f5604a421080f1079d04a606d81cb0072263413f40f19112228407c80db1112228409480c701e21f1c0a9c7bf0fa104a632a838703ae17b2078c88f0f5e031c1a98a1d01e21124160808d0f460d1423d8a9681e30c0c3c540db81b604a404580f0829f0904183411b8a36221206dc0db029e06f4450815301fe00e40e7811a82a7053c0de88a1017609d41a0414f86a203c40ed80390237263418340db8236036c4c68305007207942f487aa81b7055406d80bb0681036e06d827a8237055406385cd02360c1c4c68039156e079208dc0db04820c144cd4115813e2172085c991018d036e08580db03b603c4138830681b7031c59c81d101b6293c21d410d803e29ba06dc98b02c6042c05d80f9167207442e28a6f003e13a43d78b39036208ec11780c70f4e1e342bb851116c2155c06d410b8216073c59c410b807226340788306818f1f8c17d80c703b600cc01c8a6f0495031e17d80c700720764179824a818f1f8c063890d12ae0b5c10182b903d2143c2f087aa818f094c12a80c702ea042c13980f9003a0022085c0c702ea0bec18340c785f61f8c125898d0b8a171c12a8253057a008405d80bf00ba0a440178571060e02fc15c81e90a1e2ddc1b6817902d603b40aa83e3040617843f487890f8a1e6c3e687d70c0611ec22483a110a50306191813f08660adc17a8957069a00e411680c6812b00fc086814f034a04fa01dc611012a29dc46282e305ca05a44d24011802200ec15f879d058a1e6c15a862f11660a143b785df08560424185808b84722282008c5d10bc222cc23d803b056a0afc1628991086e1744131808b0e1a042c379825f058e0b2451a868b0a46147436789f10f3e02c440f87050ece03041d98a31158616ec52f853d13ee0042060c7a7035a143c3d080c1075e233a045c47b0dfa28e41f883430a461474045410b8216148c28e83a5094205243ce879b0f3e1e9c3bf83070c1606b407b870908b1042e0a983a5094103de0d5837481171e843b7879f029e) (ReplayFast.packedGroup 6 0x1e84005865500462c4437f88550e3a01843d3402380161954132401b80361e7c0058655155d006e005865506ca002c32a82650a3e01cc11784b900da1e8420487a3068a176400d86ad0e5a13e459885710f46002c32a80d10186008c3cc80af005e052418782b505a209a4123879a805f147c05783610086009c23a847d0c9203543434027853a2b5a011c655070e04ec011401b8f46002c32a80d10186009c3cc8159005e0e1c09d80230036106a013c3450dc60d2c2ec85b9015e06cc0da802680db002c32a80e30e4619ec3dd806d0efd01ce00583a106a61954068885504ca030c3d38511097202a406e87ad0c0a01cc40c87a1084a167c18c88ed0ae2285438d80db0c8a061427b84f50d4e1e6415a84cb0f3502a6005865510aa1e9c13284b90a220e8439b87390e761bf4402871d0dbe038c3d0884d0f462ba41a285d9046a00a43e480a909f2085c18b8b030159038e06288ed0f5a181440c4073881201ca06ec55312f501ce32a86051032167c2b8807308ae041206dc655111a00bc2e083f9148102ee0d681fd036d002e2ef800a816f102420a809d8f4200043b7400b80161e72027c4cf0bbe013c3ce80a30f5e01e4005876e80f30f3c00a404f81ba1eb402783cf076e0ed43b787a30f4201e41ec877f0122027203cc04f076a1e841db87a3079e1dbc06e87ad00f2027643b826480f30234048877f02e6049c314862d073222da027c4cf005b17bc00bc5df005a1e9c05a80dd0aa600543b780c50f42005c3ce8655016d005e06e86170bbe0bc4005842c802b005400b80030f39005e00a85df002d00562ef85ef002a00b61e483a700f100562f780dd0c2e00b405d86550f3a036c23a863b15161e9c19284b9016a03143d083a10aa6147c30b835301c61c3c39c897b030208bc3c680ef0efe02741d1804f145e01ac00a40ef889a127a071c0c50f421c7408883130c2e0abc39289bf0efe0e8c50e83e281b717bc05d86550f3a02d43d380dd018a1e841d085530a3e00b43cc85f1064a1f6c25c85db14f21e8c1a28471055e28542b8877f0626192c04e8716817702d43d385ef0176037205bc7af0bee02da03cc0db0f3900b601687ad00f22a0c3d740798bbe028c03c40dd8f5a177c326885901b7028c3d7402d8f4e02d4016879d0bde19541e480bb8f5e17dc2a980c50f4202de19280b506a62bdc2598737077a1fda016c5df01461ebc30b8a7d055e1c9417188c50efe07bc01d815d143a00b400440b591561e7a007c019001d01b632a8796804b0d1428884b90632009403640b38dce1eba056c34505ce0fc41dc80ad10910286001876e813f10fc1e9409582c205c2045c1e70edd01e606d879c80231e6400887a280e7190c32282db083501be084808b02b501a60df896880bf052c164805e80cb0e741dd405f815604b423f813280b300341af40138fc6077c00940578fc60bd413c404781660a52022c1df07d500ce262845c805f0b5c09186490b8218340e3822b04f100ae22b88f0804b1f9450a400787d21efc003402385ae2234324860f0835006e1be81c680270b544c6898b12e5000e05f800300261e9c00d87a1005600bc01c8177004a01140788101004600cc04681b10fc60c24039879e808b000c00980bf0f4e0f3c1ff87ab04461e7a019c03900ae019445e8177016e008c00487e306d2011c02c807a804b02fc00180130f4e006c19c87af004a0f3c5418724805f00ac009801b06721ebc3d3800313de261c2e0825504a61914323810b001215c41fe87ab006601740e281bd044214740ed8199034e01143c6402b8026006c19c87af0f4e000c05f83a7004b25b43d5401b8036027c04b809d0012009401780bb005501661d48194808b155c3ba887d031100be012801b013e025c004809d00060f5c07f81650055009600d809f012e002412980130f4e02fc1f4803f00721e7c4f782030f5e0bf4051401b80060f5c01280390036017405d816501f5006e0128033007e000c1eb801300362a840178009078228ba017c05b117a06f412981a103d6065c1048a68803700cc01f83d702da0f6c07d83e700360cf408f82dd06f2045a012c00307ae03f45998101016e05b4012800900570194550402580060f5c080816d004a069c550402580060f5c599810102ee01740b680ed1541004e0098003071201143d54013802614cc3d58535005e02fa009c013006604fc0d5800303c206f4012805d01e20f3c21d4025802600cc0d581e1037a04fc001805702ca03e404f801f0f4213b418083310f5e0ff401240138026028c05f83e901a204bc02c87a080271ebc00981b90012095405b837b13de21d40a3401380060e243d58377001201144474003817e0fa400180130f5600ac02cc095069a1e7c08d832280571e9c00987ab12da02fa012c987005627ba011c0bb016e00e40944013800602fc2ef828f08420e1441d895d014617643d3850f0f3e1ebc25c8345074201a410387ad0aa62854157847106260c5c3bf8573013a0f9c1f1843d0b8e0ec457389ef00be2c0a001c003014e1e8403c82ff0f5e028401980230f4e004c13a898700be00943cf84290a6e2bec03781008027008c3d0807905fe1ebc00987a7017e1e842ec836b0f3e0d1418c84b90a2203141d080588047028401987a100f20bfc3d78003120a215457282750c9a)))) (q (q (ReplayFast.packedGroup 6 0x100420b402980b6058c05e40238816008a012c1ed0f19008e1de881307be002200cc2050f19005e07f807d020100562e1824d071d004e0098056801f0ef41e08aff069a2d240194003800a1eac00a85d100061e643d080010141000e007850f000600143d588f70f5e00542e685cf0ba2035c3cc80170f3e06341278407091a08a40e1824906fe07dc004838b10be0dc200bc0050a461eaa00ac003000a07ca007c003000a179c3d54003800a1eac143876f000a1eac14180030f31002e29a81a916a9001e040825a800b177c00287af01461e7400383c904ca001c00580050f5e003c3b780150f4e013c01683b7076a1e8c3d082e9005e1c9a00ac007000a1ebc2ef80a30f3a0f2442a400f800a1ebc2ef80a30f3a001c1e48079079e215a003c00b06a600143d780070ede003c25984150029003e0078005000e1dbc00583530032005c21087a1071a03143d34019801e001c3b7800b00aa20243d380c50f41003e2ef80050f5e028c003876f00160d4c42c891f0095001e00287af00160e842ef80a30f3a008c3bf8019000e1eb442c82650f9e146415a8a9108a1001e00287af0032180c011877f000e1e84068800b06a6177c051879d088e03143d380250c3e202c00387a1088e00143d780190c06177c051879d00160d4c06880230efe03143d380250c3e1d4c299873915ee06b40078799004f10d43f18040804b15342ad823f0f1900663cd85df000a1ebc051879d00461dfc1fa88590fbe002c00387a1018a1e9c22380050f5e17dc2ef80a30f3a00641d083530f3200942eb803b0c3e1d5405587530eb21d6c3ae84790ec21b7c395871515ee294c42580e5029203641a1804306b9008e00387a1000a1ebc00c800b0742177c051879d089202440958a4b00461c3c3d380a7085e0aa44b182b10f3615343c688ad0391001e00287af00160d4c01484b3004e1e640038264804f00a43d180050f5e00640578a51004e1e6a003c0050f5e177c05188590bee00a43d1847b00160d4c2598203069a03441d0879d000e005c2f4806100be1e9c28f855314ca15c43f181c080bf0f742f481ad066e0cd40db8a6f0a8e1d1200bc257002d00a620480291099009e01380050f5e002c1a9804b89660992013c0050f5e002c2ef80a310b217dc01386db0dca1b7c3b0805f0cfa1c44066804b0f46050452f8333058e15d4225820c80971024014cae5002d009e00287af0bee002c06885d704ba00a4025832508121e8c0a0847b01620b2401386fd103e055c38687670666297c225844115f9012e0058353000a1ebc259818f0f920c4c025402981a209740058353000a1ebc1a1802909661024572833a805300143d783430bae002c192814d03d210243d1814108f60b24039806107ba00a43d381ad11f2032438485c880530e8428f828906c600a410940618016001403687a70a3e0182039c34300160014189835700c21e9c036c1ad04d9018600287af0bee002c1d085530512299421e844d0ae21dfc0db8af500fd012e20483bd12ed00ee1d084470bee0f2c2eb825d06a6009430f87550ea61d7c3ac875b0eba11fc23c87610cfa1b7c37b872b0e2a033457b893501ca05241a1803b00870c5457e8633122e168201dc0df12d500962a6855b03921e32011c151012204ac53080e68037111c30f400b8f3e002c3d38531016a10743d084110f460ecc1c880050f5e11ec021876f0bbe028c2f688590b1617dc22386f7103e295c1e980d30a9a0c4c38682670ec22892005c0b50f3e104402185df000a1ebc051879d00161eb400d86030f36008c0d787988047177c00287af0146002c3d6801b10b202d43cf841d0f420e442fa87730bfe180420887a3076611ec021876f015e1ba438386ff0dfa19f43ff870d07a60c7c3698019028205fc51a401b816a1e7c20e87a108221e8c1d98391000a1ebc23d820300861dbc00d8799015e1ba438386ff0dfa207c33e86af0ffe1c343b38019028228c452f817f04320b2451a85750d1621244fb809f00960c84135401b8bbe00143d780a30016216405a879f083a1e8420887a307660e4423d82030bda14ac25c8597048a2892005c0b50f3e10443d1841d0f42010c3b78391000a1ebc2fb87b8800b002c3b780050f42108400acae500290016011864d00361e7401280050e490096011864d0f5a0e9c005876f008603143d383b301321e8a002c00b0ede010c0128313004619343d683a7018a1e9c00d879d00c2000c29981a9000a13a426282af00121dfc01d8a7c80c3008c32687ad074e002c3b78043018a087c3d34025804619343d683a700161dbc02180c50f4e111c1e583a106a60f4c37c86e10e56026429981a90f460d342b780bb046609f42b8854d027a08bc2d0402384ca002c3b7802310aa0052011c00b0ede010c00d879d016e10841e787a30742008c42a87a1004a1e9a021c79f085202d2011c00b0ede008c40487a080471eb406283648037195442a800b0ede2c1c3d086550f4e005403c8429082a1e7c3d180c507421eb401282648017006c582800a8037002c32a88550016008c3cc82d700360edc3d183910f3e0ed43d086550f4e013c01786ff04ca040c4c4402380360e443cf800b0caa21543d38023009d00be18c83b30ffe1c7449283d304020444049808f089e19aa011c01b076e1e8c1c8879f076a) (ReplayFast.packedGroup 6 0x84158809b0152007445080070f42007c37f80b1007e2284010855b0f46111c51b80230dee1d6400d82a70bea02fc384814f01d5008e498899d0626023407c80a7139225f407d80ff06860e5c033803a803f00fc010855b0f46111c3ff880b12c624c400d808d06260a9c2fa80f9017e27240478307009e007c14b401580c6022c51b83e90029008602080bb009a00e40f2401f8a86064c019401d8186011200ac9a9003d0046008800f00320c6c3cf400f811623da003c09f001e000c0138007004202e400a83d702f2007405140158042008c01380b9008e0034003809b002a02a4034807b069a00c40c3804b036e0eac115834901ae032402e837f01aa037a011c021000e102c1de806f004e02e4023800d002a02a403d80310756012c1a480c9005e016c1bf4021804e001c01083d107ae01941cf81790146103c016802b012212b2010c0270152001c008840b0042018403684570056008c02a83290376039c11081dc8043001c20580a901360224049804f0042045449f802900e1011e0288026808b06fc04e401d815a100c20b4007800a001c007c027001a003a003c09f004e011c04380b7008a01b41df88fd00b200740c58709000d019605b8065015e01841bf40478116011a00cc07f0031028e0518018817b030400c400f801e006200ac015003102ee43080188017002c00c405180a2006202cc059003102de0e98018816b0be400c400d801a0062032c065003102ce09f8018816303dc00c40af847a0062054c1f10031027617b80188113022400c409b835a0062049c227003100c60188018810f089400c4085863a006203bc9d9003101be474801880db284c00c406991f20062030c55f0031017e0d1801880af159400c405589c60062027c4e5003101161958018804f1eb4013879d055a1e74151804e804f0114009c0190026009a022c0450ede000c00c80150f3e027c29180c6809f1e6c00c81ad03e223e402b80550012021c0364045808a027a023c9cf0f3d01160988798808702fc049401f8f46007c3cf4019803219e404f401f851a104c022801f00d100be05a80c501bd00660278019013e026c002805f000629cc2f381e7005e00de154879a805f02f402080af115a09445bb8909060e04dc0238439010a040a00cc7a70006017c027809b000a034430b8041013a079c05e80ed00de013407880ef00ba2ad40de80dd07f600240218077003200bc0308543088600dc07a856d022e0e5407e409d81d2027a04dc003013e29cc063876e80df02f40ea404f8f5a013c04f80030166177c51b808b01c9013e02f8003017215640278175019101ae054862880d300fc0ef80690201017e02f80d3020a017c05b85df0176000c04e87a7017224b42ab806f0ede022c05e87e312ae075404d80b104fe171c12a8009028a017406584df07f203840cc801d00d61e7c09a87a0820b02dc53985e680df02e403782a480bf02dc08285df000629cc2f380c7011603b402f879a818f031c51b85e0820b02dc00185df00f602cc045806280d32ccc4c58068816f02ec00187ab016e099205dc7a70176027a076c0bf015e0422069c2b10f5901ee07680b90616034c03d40e98a3a179a06ec279095209fa058c0c301b9024e06c80b101d2024a04ec00301b202740b340cf8082024a058c0d9015e037a04ec00301b20414064409380f20c3202dc0b101ae0372029c0d9017e014a001c0030f39012604e879c804b024c067802500b6017402483a9130503ce07986288213094416e80eb01de053a083c0f30f0103ae16780eb00b904160bd8a9a81a7090406440cf815e033c0824025815e034c012410581d60a5a074c0db13150096012829480ff01fc022406980d22282072c5e30f4d00e601c80c9819a032402e40bb8a26221204dc0bd01bd01ee0768310808f02ec02380af01760392038c07101d100d601a809b020100f601e83a9009201ea054c0a906fd029608c80a48097046402541038232044a07fc11d0efd03f6092877e81f704843bf40f387b21dfa078c15f0efd0126024877e8087010c3bf409b81361dfa077c16f0efd03b60b5877e81d7041c3bf40e98c5e108a073c62f0b0d039632587ae81c7190c3d740df8c8e1eba06ec6450f5d036e1fe87ae81b30f0c3d740d784221eba06ac48f0f5d034e17187ae819f0b943d740cd85b61eba064c2d90f5d031624687ae818708743d740bf85a21eba05ec2d70f5d02ee17087ae817319443d740b78caa1eba05ac60f0f5d02c630687ae815f18443d740a3801a028a043c615104501f606780871405005600a807c812b02543bf40ad87e61eba055c3cd0f5d02a622d877e8147284c1b9402d881a00b2050c3f7103500ce10d8032813f00143d5401980b601dc00c409984861e7204bc7a106021e72049c16d0efd024601c80170f6d023e4e4829b0526050c043407f865e0a3203ec32b01d6025c1e08a7e804f0c8c1a683e9017e009a007c32303e206b415d88f9001d01e60b9877e801701040054045808a02e4004400b80161e32039c0e90f1901b64e8878c80c303b43c6405f83f61ca202dc8bd0f19015e1cd878c80ab0a043c6405383061e32028c19d0f19013e4b0878c809b1d343c6404980921e32025c1fb00a5010e026878c808308ec3c6403b83f60142019c1fb03f100be107878c805b)) (q (ReplayFast.packedGroup 3 0xc00e83ef0562014c01b400b80021eb415880a9000e0abc3ce809b008202ec00588f7001e022a005c799001604c43b7400f80e601da000c001146e10c2000c003001e004400387a101361e7404c87ad00021dbc151879b004a02c438440118006003c00e80950f5a010c15380d90082033c01e80c8801f003c00387a100ea1e72007c003001e01e41ff803f002e00d4004805f021d000e04f80030022005405c8a370036018c0458431003a2284003809b0162006401f801f01f20294040808300b1007e05c800d00fa03340a280de803700344d7800d016a01aa00ac0150022018c04587ad146e10c4054801d1142) (q (ReplayFast.packedGroup 2 0x7400b801105d61ff40ff80db01c6035c1bf84050142106420b83c7075a02c41b3800900be021200bc0ab020e0144155879c802b003402b83ec802302ac00680df00b602b41bf400f800e025c005c0030002014400582a5073e0bbc3c0840500d9002e1cf800d01e5000600587ad0002003c157879c801f) (ReplayFast.packedGroup 1 0x9f132200140008003017a00fc0594003800e01240098001813e000c000800f001602ac00a800d0136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2383237 : (runProg 6 (evenMask 217) (s2383237,get4 s2383237 0) p2383237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h58 h64 h84 h90 h92 h120 h122 h123 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u56 := (R (R (R Z4030 u26 26) u90 90) u120 120)
  have good : Claims4 f s2383237 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1112,(R Z2220 u123 123),(R u57 Z3117 57)⟩,⟨(R u65 Z421 65),Z1400,(R Z2408 u39 39),Z3351⟩,⟨(R Z598 u92 92),Z1623,Z2626,Z3719⟩,⟨Z811,Z1905,Z2845,Z3964⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1165 71),Z2265,Z3186⟩,⟨Z484,(R u30 Z1503 30),(R (R Z2460 u44 44) u64 64),Z3495⟩,⟨(R Z701 u94 94),Z1732,Z2661,Z3780⟩,⟨(R u84 Z891 84),(R u56 Z2028 56),(R (R u56 Z2883 56) u64 64),(R (R Z4025 u26 26) u90 90)⟩⟩,⟨⟨(R Z189 u67 67),(R u84 Z1225 84),Z2332,Z3247⟩,⟨Z531,Z1562,(R u121 Z2516 121),Z3615⟩,⟨(R u71 Z746 71),(R Z1763 u97 97),(R u101 Z2729 101),Z3831⟩,⟨(R u84 Z952 84),(R u121 Z2100 121),(R u121 Z2941 121),Z4072⟩⟩,⟨⟨(R u7 Z339 7),Z1344,Z2369,(R Z3311 u120 120)⟩,⟨Z558,Z1592,Z2577,Z3656⟩,⟨Z788,(R Z1843 u44 44),Z2786,Z3880⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2166 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z4157⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1125,Z2252,(R u121 Z3137 121)⟩,⟨(R u65 Z428 65),(R (R Z1416 u20 20) u26 26),Z2414,Z3385⟩,⟨Z631,(R (R Z1654 u92 92) u94 94),(R Z2644 u123 123),Z3756⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),(R (R Z2857 u103 103) u120 120),Z3977⟩⟩,⟨⟨Z159,(R u71 Z1172 71),Z2269,(R (R Z3207 u94 94) u122 122)⟩,⟨Z496,(R u30 Z1510 30),Z2474,Z3575⟩,⟨Z705,Z1751,(R u84 Z2677 84),Z3787⟩,⟨(R u84 Z903 84),Z2055,(R u57 Z2920 57),(R (R Z4029 u26 26) u90 90)⟩⟩,⟨⟨Z287,(R u57 Z1250 57),Z2342,(R Z3262 u123 123)⟩,⟨(R Z540 u67 67),Z1572,(R u121 Z2529 121),Z3619⟩,⟨Z758,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2742 101),Z3841⟩,⟨(R u84 Z997 84),(R Z2112 u97 97),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4134⟩⟩,⟨⟨(R u71 Z362 71),Z1364,Z2373,Z3319⟩,⟨(R Z571 u44 44),Z1598,(R Z2591 u122 122),Z3663⟩,⟨Z795,Z1859,Z2798,Z3884⟩,⟨(R Z1044 u5 5),Z2170,Z3095,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1135 7),Z2257,(R u121 Z3144 121)⟩,⟨Z453,Z1490,Z2427,Z3432⟩,⟨Z644,(R (R Z1658 u92 92) u94 94),(R u56 Z2648 56),Z3760⟩,⟨(R u65 Z853 65),(R u101 Z1937 101),(R u56 Z2866 56),Z4005⟩⟩,⟨⟨Z180,(R u56 Z1191 56),(R u101 Z2304 101),(R Z3232 u64 64)⟩,⟨Z512,(R u30 Z1520 30),Z2485,Z3582⟩,⟨(R u7 Z722 7),Z1755,Z2687,Z3803⟩,⟨Z917,Z2064,(R u57 Z2924 57),Z4038⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1274 121),Z2356,Z3294⟩,⟨Z546,Z1583,Z2544,Z3641⟩,⟨Z771,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u56 Z2755 56),Z3868⟩,⟨(R u84 Z1003 84),Z2135,(R u57 Z3003 57),Z4139⟩⟩,⟨⟨(R u71 Z366 71),Z1378,Z2377,Z3325⟩,⟨Z577,Z1606,Z2601,Z3670⟩,⟨Z799,Z1868,Z2806,Z3945⟩,⟨Z1058,(R Z2195 u44 44),(R (R (R Z3102 u92 92) u122 122) u123 123),Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1149 7),Z2261,(R u30 Z3167 30)⟩,⟨Z473,(R Z1497 u94 94),Z2437,Z3439⟩,⟨Z652,Z1726,(R u56 Z2653 56),Z3764⟩,⟨Z864,(R u101 Z1941 101),(R u56 Z2878 56),(R (R Z4017 u26 26) u90 90)⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1213 84),(R u101 Z2317 101),(R Z3236 u64 64)⟩,⟨Z523,Z1557,(R u57 Z2490 57),Z3602⟩,⟨(R u71 Z739 71),(R Z1759 u97 97),(R Z2694 u120 120),Z3827⟩,⟨(R u84 Z945 84),(R u57 Z2076 57),(R u57 Z2928 57),Z4045⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1280 121),Z2362,Z3302⟩,⟨Z551,Z1588,(R Z2565 u58 58),Z3651⟩,⟨Z777,Z1834,(R u56 Z2767 56),Z3876⟩,⟨(R u84 Z1012 84),(R (R Z2143 u44 44) u58 58),(R u57 Z3013 57),Z4145⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1389 u92 92) u123 123),Z2385,Z3333⟩,⟨(R Z593 u92 92),Z1611,Z2615,Z3712⟩,⟨Z803,(R u101 Z1891 101),(R u56 Z2813 56),Z3958⟩,⟨(R Z1072 u69 69),Z2203,(R u57 Z3110 57),(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1121,(R Z2221 u123 123),(R u57 Z3118 57)⟩,⟨(R u65 Z422 65),Z1401,Z2409,Z3372⟩,⟨(R Z621 u5 5),(R Z1631 u64 64),Z2630,Z3721⟩,⟨(R u1 Z817 1),(R u37 Z1906 37),Z2850,Z3968⟩⟩,⟨⟨Z87,(R u71 Z1167 71),Z2266,Z3198⟩,⟨(R Z490 u90 90),(R u30 Z1504 30),(R (R Z2461 u44 44) u64 64),Z3501⟩,⟨(R Z702 u94 94),(R Z1735 u33 33),(R u56 Z2664 56),Z3782⟩,⟨(R u84 Z894 84),Z2029,(R (R u56 Z2884 56) u64 64),(R (R Z4026 u26 26) u90 90)⟩⟩,⟨⟨(R Z272 u5 5),(R Z1232 u120 120),Z2335,(R Z3258 u123 123)⟩,⟨Z532,Z1563,(R u121 Z2519 121),Z3616⟩,⟨(R u71 Z748 71),Z1765,(R u101 Z2736 101),Z3835⟩,⟨Z958,(R u121 Z2102 121),(R u121 Z2942 121),Z4108⟩⟩,⟨⟨(R u7 Z341 7),Z1347,Z2370,(R Z3314 u120 120)⟩,⟨Z560,Z1594,Z2586,Z3658⟩,⟨Z790,(R Z1844 u44 44),Z2788,Z3881⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2167 u122 122),(R (R (R Z3074 u58 58) u64 64) u188 188),Z4160⟩⟩⟩,⟨⟨⟨Z35,(R Z1126 u94 94),Z2253,(R u121 Z3138 121)⟩,⟨Z436,Z1447,Z2418,Z3390⟩,⟨Z632,(R (R Z1655 u92 92) u94 94),(R Z2645 u123 123),Z3757⟩,⟨(R u65 Z845 65),(R u101 Z1933 101),(R u56 Z2862 56),Z3979⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u71 Z1174 71),Z2270,(R (R Z3209 u94 94) u122 122)⟩,⟨Z499,(R u30 Z1514 30),Z2480,Z3577⟩,⟨(R u7 Z713 7),Z1752,Z2681,Z3789⟩,⟨(R u84 Z906 84),(R (R Z2058 u103 103) u120 120),(R u57 Z2921 57),(R (R Z4031 u26 26) u90 90)⟩⟩,⟨⟨Z289,(R u57 Z1251 57),Z2343,(R Z3263 u123 123)⟩,⟨(R Z541 u67 67),Z1580,(R u121 Z2532 121),Z3620⟩,⟨Z765,Z1799,Z2748,Z3854⟩,⟨(R u84 Z999 84),Z2117,(R u57 Z3000 57),Z4135⟩⟩,⟨⟨(R u71 Z363 71),Z1365,Z2374,Z3321⟩,⟨(R Z572 u44 44),Z1600,(R Z2592 u122 122),Z3665⟩,⟨Z796,Z1865,Z2799,Z3885⟩,⟨Z1050,(R Z2191 u44 44),(R (R Z3099 u122 122) u123 123),Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1137 7),Z2258,(R u121 Z3149 121)⟩,⟨Z455,(R Z1494 u94 94),(R Z2430 u103 103),Z3433⟩,⟨(R Z647 u69 69),Z1712,Z2649,Z3761⟩,⟨(R u65 Z854 65),(R u101 Z1938 101),(R u56 Z2869 56),Z4008⟩⟩,⟨⟨(R u84 Z181 84),(R u56 Z1197 56),(R u101 Z2307 101),(R Z3233 u64 64)⟩,⟨(R Z519 u3 3),(R u30 (R Z1525 u26 26) 30),Z2486,Z3591⟩,⟨Z728,Z1756,(R u84 Z2688 84),Z3823⟩,⟨Z932,(R u57 Z2067 57),(R u57 Z2925 57),Z4041⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1276 121),Z2358,Z3296⟩,⟨Z547,Z1584,Z2557,Z3642⟩,⟨Z773,Z1818,(R u56 Z2764 56),Z3873⟩,⟨(R u84 Z1006 84),(R (R Z2138 u44 44) u58 58),(R u57 Z3010 57),Z4141⟩⟩,⟨⟨(R u71 Z367 71),Z1379,Z2380,Z3327⟩,⟨Z579,(R u30 Z1607 30),Z2604,Z3707⟩,⟨Z800,Z1869,(R u56 Z2807 56),Z3951⟩,⟨Z1060,Z2197,(R (R Z3104 u92 92) u122 122),Z1060⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1158 71),Z2262,(R u30 Z3168 30)⟩,⟨Z477,(R Z1498 u94 94),(R (R Z2456 u44 44) u64 64),Z3443⟩,⟨Z679,Z1727,Z2655,Z3775⟩,⟨Z871,Z1957,(R (R u56 Z2880 56) u64 64),(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨Z185,(R u84 Z1219 84),Z2325,Z3240⟩,⟨Z525,Z1558,(R u57 Z2493 57),Z3604⟩,⟨(R u71 Z740 71),(R Z1760 u97 97),Z2700,Z3828⟩,⟨(R u84 Z947 84),(R u57 Z2080 57),(R (R u57 Z2929 57) u58 58),Z4053⟩⟩,⟨⟨(R u71 Z330 71),(R Z1282 u90 90),Z2365,Z3303⟩,⟨Z552,Z1589,(R Z2566 u58 58),Z3652⟩,⟨Z778,(R Z1839 u44 44),(R u56 Z2768 56),Z3877⟩,⟨(R (R u84 Z1017 84) u92 92),Z2144,(R u57 Z3014 57),Z4146⟩⟩,⟨⟨Z386,(R (R Z1390 u92 92) u123 123),Z2388,Z3337⟩,⟨(R Z595 u92 92),(R u30 Z1617 30),Z2616,Z3713⟩,⟨Z804,(R u101 Z1892 101),(R u56 Z2815 56),Z3959⟩,⟨Z1076,Z2205,(R u57 Z3111 57),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1123 u94 94),Z2250,(R u121 Z3132 121)⟩,⟨(R u65 Z424 65),Z1404,Z2411,Z3382⟩,⟨Z626,Z1641,(R Z2641 u123 123),Z3722⟩,⟨(R u1 Z827 1),(R u37 Z1907 37),(R (R Z2855 u103 103) u120 120),Z3972⟩⟩,⟨⟨Z141,(R u71 Z1169 71),Z2267,(R Z3205 u122 122)⟩,⟨(R Z491 u90 90),(R u30 Z1508 30),Z2462,Z3522⟩,⟨(R Z703 u94 94),Z1749,Z2675,Z3784⟩,⟨Z897,(R u56 Z2031 56),(R (R u56 Z2885 56) u64 64),(R (R Z4027 u26 26) u90 90)⟩⟩,⟨⟨Z284,Z1235,Z2340,(R Z3259 u123 123)⟩,⟨Z535,Z1566,(R u121 Z2523 121),Z3617⟩,⟨(R u71 Z749 71),Z1773,(R u101 Z2738 101),Z3837⟩,⟨Z961,(R u121 Z2106 121),(R u121 Z2943 121),Z4111⟩⟩,⟨⟨Z360,Z1362,Z2371,(R Z3315 u120 120)⟩,⟨Z563,Z1595,(R Z2588 u122 122),Z3660⟩,⟨Z791,Z1853,Z2796,Z3882⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2168 u122 122),(R (R (R (R Z3075 u44 44) u58 58) u64 64) u188 188),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1127 u94 94),Z2255,(R u121 Z3142 121)⟩,⟨Z440,Z1473,Z2420,Z3399⟩,⟨Z635,(R Z1656 u94 94),(R Z2646 u123 123),Z3758⟩,⟨(R u65 Z847 65),(R u101 Z1934 101),(R u56 Z2863 56),(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨Z178,(R u71 Z1175 71),Z2271,(R (R Z3210 u94 94) u122 122)⟩,⟨Z500,(R u30 Z1515 30),Z2482,Z3578⟩,⟨(R u7 Z716 7),Z1753,(R u84 Z2682 84),Z3791⟩,⟨Z909,(R (R Z2060 u103 103) u120 120),(R u57 Z2922 57),(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨Z290,(R u57 Z1253 57),Z2345,Z3291⟩,⟨(R Z544 u67 67),Z1581,(R Z2537 u97 97),Z3632⟩,⟨Z768,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2753,Z3861⟩,⟨(R u84 Z1000 84),Z2124,(R u57 Z3001 57),Z4137⟩⟩,⟨⟨(R u71 Z364 71),Z1366,Z2375,Z3322⟩,⟨Z573,Z1603,(R Z2593 u122 122),Z3666⟩,⟨Z797,Z1866,(R Z2800 u120 120),Z3886⟩,⟨Z1051,(R Z2193 u44 44),(R (R (R Z3100 u92 92) u122 122) u123 123),Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1139 7),Z2259,(R u121 Z3150 121)⟩,⟨Z467,(R Z1495 u94 94),(R Z2432 u103 103),Z3434⟩,⟨(R Z649 u69 69),Z1723,Z2650,Z3762⟩,⟨(R u65 Z856 65),(R u101 Z1939 101),(R u56 Z2871 56),Z4010⟩⟩,⟨⟨Z182,(R u56 Z1202 56),(R u101 Z2310 101),(R Z3234 u64 64)⟩,⟨Z520,Z1553,Z2487,Z3595⟩,⟨(R u71 Z733 71),Z1757,(R u84 Z2689 84),Z3824⟩,⟨Z935,(R u57 Z2070 57),(R u57 Z2926 57),Z4043⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1277 121),Z2359,Z3297⟩,⟨Z548,Z1585,(R Z2562 u58 58),Z3644⟩,⟨Z774,Z1819,(R u56 Z2765 56),Z3874⟩,⟨(R u84 Z1008 84),(R (R Z2140 u44 44) u58 58),(R u57 Z3011 57),Z4142⟩⟩,⟨⟨(R u71 Z368 71),Z1384,Z2382,Z3328⟩,⟨Z583,(R u30 Z1608 30),Z2611,Z3708⟩,⟨Z801,Z1870,(R u56 Z2808 56),Z3952⟩,⟨Z1064,Z2198,Z3105,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1161 71),Z2263,(R u30 Z3178 30)⟩,⟨Z479,Z1499,(R (R Z2458 u44 44) u64 64),Z3467⟩,⟨(R Z699 u94 94),Z1728,(R u56 Z2658 56),Z3776⟩,⟨(R (R Z885 u20 20) u26 26),Z2011,(R (R u56 Z2881 56) u64 64),(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1220 84),Z2329,Z3245⟩,⟨Z526,Z1559,(R u57 Z2497 57),Z3613⟩,⟨(R u71 Z742 71),(R Z1761 u97 97),(R u37 Z2712 37),Z3829⟩,⟨(R u84 Z948 84),(R u121 Z2093 121),(R u121 Z2939 121),Z4067⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1341,Z2367,Z3306⟩,⟨Z554,Z1590,(R Z2567 u58 58),Z3653⟩,⟨Z785,(R Z1840 u44 44),Z2770,Z3878⟩,⟨(R (R u84 Z1018 84) u92 92),Z2145,(R u57 Z3015 57),Z4153⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1391 u92 92) u123 123),Z2389,Z3339⟩,⟨(R Z596 u92 92),(R u30 Z1618 30),Z2618,Z3716⟩,⟨Z808,(R u101 Z1901 101),(R Z2832 u39 39),Z3961⟩,⟨(R u30 Z1087 30),(R Z2217 u123 123),(R u57 Z3112 57),(R u30 Z1087 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1124 u94 94),Z2251,(R u121 Z3136 121)⟩,⟨(R u65 Z427 65),Z1413,Z2412,Z3384⟩,⟨Z628,(R (R Z1653 u92 92) u94 94),(R Z2642 u123 123),Z3724⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),(R (R Z2856 u103 103) u120 120),Z3975⟩⟩,⟨⟨Z156,(R u71 Z1171 71),Z2268,(R (R Z3206 u94 94) u122 122)⟩,⟨Z493,(R u30 Z1509 30),Z2473,Z3572⟩,⟨(R Z704 u94 94),Z1750,Z2676,Z3786⟩,⟨(R u84 Z902 84),Z2052,(R u57 Z2919 57),(R (R Z4028 u26 26) u90 90)⟩⟩,⟨⟨Z285,(R u57 Z1248 57),Z2341,(R Z3260 u123 123)⟩,⟨Z538,Z1571,(R u121 Z2525 121),Z3618⟩,⟨(R u71 Z751 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2740 101),Z3840⟩,⟨(R Z969 u67 67),(R u121 Z2109 121),(R u121 Z2944 121),Z4132⟩⟩,⟨⟨(R u71 Z361 71),Z1363,Z2372,Z3318⟩,⟨(R Z569 u44 44),Z1597,(R Z2589 u122 122),Z3661⟩,⟨Z794,Z1855,Z2797,Z3883⟩,⟨Z1030,(R Z2169 u122 122),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1128 u94 94),Z2256,(R u121 Z3143 121)⟩,⟨Z444,Z1487,Z2424,Z3430⟩,⟨Z637,(R Z1657 u92 92),Z2647,Z3759⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),(R u56 Z2865 56),Z4001⟩⟩,⟨⟨(R u84 Z179 84),Z1182,(R u37 Z2281 37),Z3211⟩,⟨Z503,(R u30 Z1516 30),Z2484,Z3579⟩,⟨(R u7 Z720 7),Z1754,(R u84 Z2683 84),Z3801⟩,⟨(R Z915 u90 90),(R (R Z2061 u103 103) u120 120),(R u57 Z2923 57),(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨Z293,(R u57 Z1254 57),Z2346,Z3293⟩,⟨(R Z545 u67 67),Z1582,Z2541,Z3633⟩,⟨Z770,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2754 56),Z3866⟩,⟨(R u84 Z1002 84),Z2126,(R u57 Z3002 57),Z4138⟩⟩,⟨⟨(R u71 Z365 71),Z1367,Z2376,Z3324⟩,⟨Z576,Z1604,Z2594,Z3668⟩,⟨Z798,Z1867,(R Z2802 u120 120),(R (R Z3942 u26 26) u90 90)⟩,⟨Z1054,(R Z2194 u44 44),(R (R (R Z3101 u92 92) u122 122) u123 123),Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1148 7),Z2260,Z3158⟩,⟨Z470,(R Z1496 u94 94),Z2435,Z3436⟩,⟨(R Z651 u69 69),Z1724,(R u56 Z2652 56),Z3763⟩,⟨Z859,(R u101 Z1940 101),(R u56 Z2875 56),Z4015⟩⟩,⟨⟨(R u84 Z183 84),(R u84 Z1209 84),(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨Z522,Z1554,Z2488,Z3599⟩,⟨(R u71 Z736 71),Z1758,(R u84 Z2693 84),Z3826⟩,⟨(R (R Z940 u3 3) u20 20),(R u57 Z2074 57),(R u57 Z2927 57),Z4044⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1279 121),Z2361,Z3300⟩,⟨Z549,Z1586,(R Z2563 u58 58),Z3645⟩,⟨Z776,Z1821,(R u56 Z2766 56),Z3875⟩,⟨(R u84 Z1009 84),(R (R Z2141 u44 44) u58 58),(R u57 Z3012 57),Z4144⟩⟩,⟨⟨(R u71 Z369 71),(R Z1388 u92 92),Z2383,Z3331⟩,⟨Z590,(R u30 Z1609 30),Z2613,Z3710⟩,⟨Z802,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2811 56),Z3953⟩,⟨Z1067,Z2200,(R u57 Z3106 57),Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1163 71),Z2264,(R (R Z3179 u58 58) u64 64)⟩,⟨Z481,(R u30 Z1502 30),(R Z2459 u64 64),Z3491⟩,⟨Z700,Z1729,(R u56 Z2659 56),Z3778⟩,⟨(R (R Z890 u20 20) u26 26),(R u56 Z2025 56),(R u56 Z2882 56),(R (R Z4022 u26 26) u90 90)⟩⟩,⟨⟨(R u84 Z187 84),Z1222,Z2330,Z3246⟩,⟨Z529,Z1560,(R u57 Z2499 57),Z3614⟩,⟨(R u71 Z745 71),(R Z1762 u97 97),Z2722,Z3830⟩,⟨(R u84 Z950 84),(R u121 Z2096 121),(R u121 Z2940 121),Z4070⟩⟩,⟨⟨Z334,Z1342,Z2368,Z3309⟩,⟨Z557,Z1591,Z2573,Z3654⟩,⟨Z787,(R Z1842 u44 44),Z2784,Z3879⟩,⟨(R u84 Z1019 84),(R Z2164 u122 122),Z3052,Z4156⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1392 u92 92) u123 123),Z2392,Z3341⟩,⟨(R Z597 u92 92),(R u30 Z1620 30),Z2619,Z3718⟩,⟨Z809,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2843,(R (R Z3962 u26 26) u90 90)⟩,⟨Z1106,(R Z2219 u123 123),(R u57 Z3116 57),Z1106⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2383237 ok2383237)
